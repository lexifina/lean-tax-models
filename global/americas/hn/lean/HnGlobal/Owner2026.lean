import HnGlobal.Y2026.Model
import HnGlobal.MF

/-!
HN employer IHSS, national rule, 2026 evidence boundary.
Official Decreto 48-2024 art. 2 (La Gaceta 36,545, 28 May 2024) publishes the
IVM and EM monthly ceilings for 2024 and 2025, including L 11,903.13 in 2025:
"Para los años 2024 y 2025 los techos de cotización serán los siguientes".
For later years, "la Junta Directiva del Instituto Hondureño de Seguridad
Social (IHSS), con base a un estudio actuarial, deberá de fijar los techos de
cotización". Official URL:
https://www.tsc.gob.hn/web/leyes/Decreto-48-2024.pdf
Held SHA256: 5987d5fcf811c6289af360fba733c37cc1bbc7e20b631a0e90e3bc331fd6444a.
The 2026 board ceiling is unread. The generated year plan carries the 2025
ceiling based on a secondary report, so this local overlay leaves that 2026
family uncomputed with a scope note. It does not change the 2025 model.
-/
namespace HnGlobal.Owner2026
open TaxKernel TaxKernel.Global

def employerFamilyName : String := "2200 IHSS employer contributions"

/-! The 2025 employer charge applies only to wages of workers in compulsory IHSS coverage.
Reglamento de Aplicación de la Ley del Seguro Social arts. 4, 6, 8 and 28:
"quedan exentos del Seguro Social Obligatorio" (art. 6) and
"Los patronos ... aportarán una cotización equivalente al 5% de los salarios
de sus trabajadores afectos al régimen obligatorio" (art. 28).
Official TSC copy: https://www.tsc.gob.hn/web/leyes/Reglamento_de_Apliaci%C3%B3n_de_Ley_IHSS.pdf
SHA256 ee3073396c5341b0338d98bb45584756879a0a7afaa47d24d9af37bd6c09cf6b.
The explicit false membership flag declares an excluded worker. Company payroll has no
per-worker membership facts, so its general-coverage computation is retained. -/
def scopeEmployerCoverage (m : GlobalModel) : GlobalModel :=
  if m.year != "2025" then m else
    { m with
      families := m.families.map fun f =>
        if f.name == employerFamilyName then
          { f with run := fun args g prior =>
              if g.entity == .company then f.run args g prior
              else
                let h := g.household
                let covered := h.adults.zipIdx.map fun (a, i) =>
                  if (h.bool? (if i == 0 then "hnIHSSMember1" else "hnIHSSMember2")).getD true
                  then a else { a with wages := 0 }
                f.run args { g with household := { h with adults := covered } } prior }
        else f }

def removeUnreadEmployer (m : GlobalModel) : GlobalModel :=
  if m.year == "2026" then
    { m with
      families := m.families.filter (fun f => f.name != employerFamilyName),
      unsupported := fun args g =>
        m.unsupported args g ++
          (if g.household.adults.any (·.wages > 0) || g.entity == .company then
            ["2200 IHSS employer EM and IVM: statutory liability continues in 2026; amount unpriced because the board ceiling required by Decreto 48-2024 art. 2 is unread",
             "3000 INFOP employer contribution: 2026 not modelled; capital in operation is not an input and current amendments are unread"]
           else []) }
  else m

/-!
National production and importation charge, 2025 and 2026 evidence boundary.
Official Acuerdo 125-2025 art. 3 (La Gaceta 36,823, 26 Apr 2025):
"El Impuesto de Producción y Consumo a la Producción Nacional e Importación de Bebidas Gaseosas,
Bebidas Alcohólicas, Otras Bebidas Preparadas o Fermentadas". Art. 2 states
"cigarrillos vendidos o importados". Acuerdo 155-2026 arts. 2-3
(La Gaceta 37,122, 21 Apr 2026) repeat the same taxable events. The earlier
Acuerdo 218-2024 arts. 2-3 (La Gaceta 36,537, 18 May 2024) has the same scope.
Official URLs and held SHA256s are The generated F2
family instead reads household consumer purchases; neither production nor the
seller/importer's taxable transaction is present. Leave this heading uncomputed
on both keys until that fact and the product classification can be supplied.
-/
def exciseFamilyName : String := HnGlobal.F2Excise3.name

def removeUnreadExcise (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.filter (fun f => f.name != exciseFamilyName),
    unsupported := fun args g =>
      (m.unsupported args g).filter (fun line => !(line.startsWith "5121 ")) ++
        (if g.consumption.any (fun s =>
            s.good == .spirits || s.good == .wine || s.good == .beer ||
            s.good == .nonAlcoholic || s.good == .cigarettes) then
          ["5121 Impuesto de Producción y Consumo: not modelled; the input records purchases, not the taxable national production, sale or importation and product classification in Acuerdos 218-2024, 125-2025 and 155-2026"]
         else []) }

/-!
HN sales-tax classification boundary on both keys. Official SAR consolidation of
Decreto-Ley 24 through Decreto 59-2022, art. 15(a), exempts only "Listado de los
artículos esenciales de consumo popular descritos en el Anexo I"; art. 15(d)
exempts electricity except residential use "mayor de setecientos cincuenta
kilowatios/hora mensual (750kw/h)" and only "primas de seguros de personas y
los reaseguros en general". It explicitly taxes prepared food. Official URL:
https://www.sar.gob.hn/download/texto-consolidado-ley-del-impuesto-sobre-ventas-decreto-ley-numero-24-actualizado-hasta-el-decreto-legislativo-no-59-2022/?wpdmdl=15324
Held SHA256: 402e1e7941aa8bfd15f9fbf657e3707a7d89061925d65786590d3bd6f7aa6254.
The version through 2022 is held; later amendment history for 2025/2026 is
unread. Generic food, electricity and insurance labels do not establish these
conditional exemptions. Article 15(d) also names "transporte terrestre de
pasajeros" and "servicio de transporte de productos derivados del petróleo";
article 15(f) names "el arrendamiento de locales comerciales cuya renta no
exceda de Cinco Mil Lempiras (L.5,000.00) mensuales" and "el arrendamiento
de viviendas excepto en el caso de hoteles, moteles y hospedajes". That
L5,000 figure is evidenced in the 2022 consolidation; its 2025/2026 status
has not been read and is not applied numerically here. Generic transport and
rent labels lack the service, property-use and monthly-rent facts. Article
15(d) also limits water to "agua potable y alcantarillado" and the health
exemption to hospital, clinical, diagnostic and medical services,
"exceptuando los servicios de tratamiento de belleza estética como ser: spa,
liposucción con laser y similares". Generic water and health labels lack
potability/service and treatment-purpose facts. Article 15(c) names
"gas LPG" among exempt fuels, and article 15(d) exempts "servicios bancarios
y financieros; excepto el arrendamiento de bienes muebles con opción de
compra". Generic gas and financial labels do not distinguish those cases.
Their VAT share remains uncomputed on both keys; the later 2025/2026
amendment history is unread.
-/
def unclassifiedVatGood (good : Good) : Bool :=
  good == .food || good == .electricity || good == .insurance ||
    good == .rent || good == .transport || good == .water || good == .health ||
    good == .gas || good == .financial

def unclassifiedVatCompany (g : CanonGlobal) : Bool :=
  g.company.sales.any (fun s => unclassifiedVatGood s.good) ||
    g.company.inputs.any (fun s => unclassifiedVatGood s.good)

/-- Input credit and pro-rata cannot be determined if their class depends on an unclassified line. -/
def unresolvedVatCompanyNet (g : CanonGlobal) : Bool :=
  g.company.inputs.any (fun s => unclassifiedVatGood s.good) ||
    (g.company.sales.any (fun s => unclassifiedVatGood s.good) && !g.company.inputs.isEmpty)

def removeUnclassifiedVat (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map fun f =>
      if f.name != "Impuesto Sobre Ventas" then f else
        { f with run := fun args g prior =>
            let g' := { g with
              consumption := g.consumption.filter (fun s => !(unclassifiedVatGood s.good)),
              company := if unresolvedVatCompanyNet g then { g.company with sales := [] }
                else { g.company with sales := g.company.sales.filter (fun s => !(unclassifiedVatGood s.good)) } }
            f.run args g' prior },
    unsupported := fun args g =>
      m.unsupported args g ++
        (if g.consumption.any (fun s => unclassifiedVatGood s.good) || unclassifiedVatCompany g then
          ["5111 Impuesto Sobre Ventas: not modelled for generic food, electricity, insurance, rent, transport, water, health, gas or financial lines in 2025/2026; the statutory exemption depends on product or service class, monthly use, insurance type, property use, monthly rent, water potability, treatment purpose, fuel type or leasing terms. Classified sales without input credits remain computed"]
         else []) }

/-!
Resident individual income-tax exemption and age boundary, national rule.
Official Decreto 59-2020 art. 2 (La Gaceta 35,273, 4 June 2020), reforming
Decreto 194-2002 art. 14: "Las personas mayores de sesenta y cinco (65) años,
con una renta bruta hasta de TRESCIENTOS CINCUENTA MIL LEMPIRAS (L. 350,000.00),
quedan exentos del pago de este impuesto" from the tax year in which they turn
65. The provision excludes interest and capital gains taxed separately from
that gross-income test. The SAR 2026 withholding workbook v_12_02_2026 still
publishes the L 350,000 amount and age-65 boundary; its medical deduction is
L 80,000 from 65. URLs and held hashes are The 2025
SAR workbook confirms the age-65 L 80,000 medical allowance before the separate
conditional adult-law purchase credit. This model does not infer that credit
from age alone. The 2025 legacy calculation is in HnTax.out; this overlay
applies the separate 2026 PIT module. The threshold is per adult. Gross here includes wages, self-employment,
allocated rent and allocated dividends. SAR LISR art. 10(h), consolidated
through Acuerdo SAR 07-2025 (PDF created 5 Feb 2025), says pension receipts
“no forman parte de la Renta Bruta”; they are excluded from this threshold.
Held official PDF SHA256 168f06c14e9cbeb4c7c27149667b56f28a76cc1eb11cc65986e081478180db2d.
The 2026 SAR-01-2026 agreement of 23 Jan 2026 adjusts art. 22's scale
only; the full 2026 amendment chain remains unread. Interest and gains
subject to separate taxation are excluded. No sub-national rule applies.
-/
def olderGross (a : Adult) (rent dividends : Int) : Int :=
  pos a.wages + pos a.selfEmployment + pos rent + pos dividends

def olderTaxSaving (year : String) (c : Canon) : Int :=
  let n := c.adults.length
  sumInts (c.adults.zipIdx.map fun (a, i) =>
    let r := if n == 2 then (if i == 0 then half1 c.rentalIncome else half2 c.rentalIncome) else c.rentalIncome
    let d := if n == 2 then (if i == 0 then half1 c.dividends else half2 c.dividends) else c.dividends
    let pensionPaid := HnTax.pensionPaidInput c i (if year == "2025" then
      HnTax.employeePension2025 ((c.bool? (if i == 0 then "hnIHSSMember1" else "hnIHSSMember2")).getD true) a.wages
      else 0) -- LISR art. 10(h): use the same declared payment in the age overlay.
    let oldTax := if year == "2026" then
      (HnGlobal.Y2026.person26 a.wages a.selfEmployment r a.age pensionPaid).tax
      else (HnTax.person a.wages a.selfEmployment r a.age pensionPaid).tax
    let newTax := if a.age < 65 then oldTax
      else if olderGross a r d <= 350000 then 0
      else if a.age == 65 then
        if year == "2026" then (HnGlobal.Y2026.person26 a.wages a.selfEmployment r 66 pensionPaid).tax
        else (HnTax.person a.wages a.selfEmployment r 66 pensionPaid).tax
      else oldTax
    pos (oldTax - newTax))

def withOlderExemption (m : GlobalModel) : GlobalModel :=
  let newPit : List String → Canon → Lean.Json := fun args c =>
    let j := m.pit args c
    j.setObjVal! "incomeTax" (Lean.toJson (pos (jInt j "incomeTax" - olderTaxSaving m.year c)))
  { m with
    pit := newPit,
    families := m.families.map fun f =>
      if f.name == "1100 capital income and gains stacked on the 1.x model" then
        AmerCommon.stackFamily (fun args c => jsonIncomeTax (newPit args c))
          "Decreto 59-2020 art. 2, older-person gross-income exemption; 2026 SAR withholding workbook v_12_02_2026; additional rent retested against the per-person threshold"
      else f }

/-! The current official HN texts reviewed for 2025/2026 do not establish
non-levy of OECD 4200, 4300 or 5112. The older absent declarations use secondary
summaries or infer nationwide absence from particular tax provisions.
SAR LISR art. 10(d) excludes inherited/donated principal from that income tax;
art. 6 still taxes the income of an undivided estate. The separate transfer-tax
status, the current corporate asset-tax charging chain, and any separate 5112 charge remain unread.
SAR ISV consolidation through Decreto 59-2022, art. 1: "se aplicará en forma no
acumulativa en la etapa de importación y en cada etapa de venta" establishes
5111 VAT; it does not establish a separate 5112 non-levy for 2025.
https://www.sar.gob.hn/download/texto-consolidado-ley-del-impuesto-sobre-ventas-decreto-ley-numero-24-actualizado-hasta-el-decreto-legislativo-no-59-2022/?wpdmdl=15324
Held SHA256 402e1e7941aa8bfd15f9fbf657e3707a7d89061925d65786590d3bd6f7aa6254.
Classify these headings as unmodelled without changing any assessed charge.
Official SAR LISR copy and the versions
-/
def removeUnverifiedAbsent (m : GlobalModel) : GlobalModel :=
  { m with
    absent := m.absent.filter (fun a => a.oecd != .wealth && a.oecd != .estate && a.oecd != .salesTax),
    notes := m.notes ++
      ["4200 recurrent net-wealth classification: current charging/repeal chain unread; not modelled",
       "4300 estate, inheritance and gift transfer tax: current charging/repeal chain unread; not modelled. LISR art. 10(d) only excludes the principal from income tax"] ++
      (if m.year == "2025" then
        ["5112 separate general sales or turnover tax: current charging/repeal chain unread; not modelled. The held ISV act establishes the 5111 value-added tax"]
       else []) }

def dated (d : DatedModel) : DatedModel :=
  { d with
    base := removeUnverifiedAbsent (scopeEmployerCoverage (removeUnclassifiedVat (removeUnreadExcise d.base))),
    years := d.years.map (fun m => removeUnverifiedAbsent (withOlderExemption (scopeEmployerCoverage (removeUnclassifiedVat (removeUnreadExcise (removeUnreadEmployer m)))))) }

/- National Decreto 48-2024 arts. 1-2, La Gaceta 36545, 28 May 2024:
"Para los años subsiguientes ... deberá de fijar los techos de cotización".
Held official gazette:,
SHA256103f9ebb98456897d9e3fd636fd86324932e912557b43aa0f2f67be626113164.
The continuing 2026 charge has no priced ceiling in this model. A zero legacy
integer is not a computed exemption for a covered worker with positive wages. -/
def unpricedSocialOut (g : CanonGlobal) (w : LineWhen) (o : OutGlobal) : OutGlobal :=
  let coveredWages := !g.companyOnly && (g.household.adults.zipIdx.any fun (a, i) =>
    a.wages > 0 && (g.household.bool? (if i == 0 then "hnIHSSMember1" else "hnIHSSMember2")).getD true)
  if w.year == 2026 && coveredWages then
    { o with
      charges := o.charges.filter (fun ch => ch.oecd != .sscEmployee),
      covered := o.covered.filter (fun k => k != .sscEmployee),
      notes := o.notes ++ ["2100 IHSS employee contribution: statutory liability continues in 2026; amount unpriced pending the board ceiling under Decreto 48-2024 arts. 1-2. The PIT employeeSocial zero is an uncomputed placeholder.",
        "2200 IHSS employer contribution: statutory liability continues in 2026; amount unpriced pending the board ceiling under Decreto 48-2024 arts. 1-2."] }
  else o

/- Decreto 110-93 arts. 9-12: a missing savings/instrument rule is an unpriced
component, not an exemption. The original TSC text and current-version limit
are recorded in MF.interestAmount and owners/HN/FIXES.md. -/
def unpricedInterestOut (g : CanonGlobal) (o : OutGlobal) : OutGlobal :=
  if !g.companyOnly && HnGlobal.MF.interestAmount g > 0 then
    { o with
      pit := o.pit.setObjVal! "detail" ((o.pit.getObjValD "detail").setObjVal!
        "interestStatus" (Lean.Json.str "unpriced")),
      charges := o.charges.filter (fun ch => !(ch.oecd == .pit && ch.due == 0)),
      covered := o.covered.filter (fun k => k != .pit),
      notes := o.notes ++ ["1100 total is incomplete: household interest treatment is unpriced under Decreto 110-93 arts. 9-12 pending the current savings rule and instrument/balance facts. Priced ordinary income charges remain included."] }
  else o

def statusYearsLine (dm : DatedModel) (args : List String) (lawDate : Option String)
    (line : String) : String :=
  gLine (fun g =>
    let w := lineWhen lawDate g
    if w.year != 2026 && !(w.year == 2025 && !g.companyOnly && HnGlobal.MF.interestAmount g > 0)
      then yearsLine dm.base dm.forYear args lawDate line
    else
      let applied := w.apply g
      let o := if w.is2025 then dm.base.computeGlobal args g
        else datedOut dm.base dm.forYear args applied w
      let adjusted := unpricedInterestOut applied (unpricedSocialOut applied w o)
      Lean.Json.compress (if w.is2025 then adjusted.toJson else datedJson adjusted w dm.forYear)) line

-- This owner overlay is applied after the generated model for each rule year.
end HnGlobal.Owner2026
