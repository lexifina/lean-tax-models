import CnmoGlobal.Sub
import CnmoGlobal.Pit
import TaxKernel.Global2

/-!
# Macao SAR 2025: consumption taxes (P1, first pass)

First pass (R3, 2026-11-21): VAT/GST/sales tax (not levied) (grade B); Imposto de consumo (tobacco, alcohol above 30 %) (grade C). Statutes, what was tried and what would unlock each are in results/taxes/Consumption.json.
-/

namespace CnmoGlobal.Consumption
open TaxKernel TaxKernel.Global

/-! ## Imposto de consumo (5121; 2025 fix, builder 6, research K cn-mo 1, grade A)
Regulamento do Imposto de Consumo (Lei n.º 4/99/M), Tabela Grupo III as substituted by Lei n.º 9/2015 (BO 2015/28):
cigarettes (2402.20.00, 2402.90.00) MOP 1,50 per unit; Grupo II as amended by Lei n.º 8/2008 (BO 2008/34): drinks of
30 % vol or more 10 % (of the CIF value) plus MOP 20,00 per litre; Groups I (beer, wine) and IV (fuels): no taxable
product. The DSAJ annotated Lei n.º 4/99/M (fetched 22.11.2026, notes to Lei n.º 24/2024) lists no later change to Groups
II and III. Model: cigarettes per stick; drinks of 30 % vol or more MOP 20 per litre (the 10 % on the CIF value is not
computed: the input holds no CIF value); cigars (MOP 4 326/kg) and other tobacco (MOP 600/kg) listed, not computed. -/
def rules : List ExciseRule :=
  [{ good := .cigarettes, name := "Imposto de consumo (cigarros)", perUnitNum := 150, perUnitDen := 100,
     statute := "Lei n.º 4/99/M, Tabela Grupo III (Lei n.º 9/2015): 2402.20.00, 2402.90.00 MOP 1,50/unidade" },
   { good := .spirits, name := "Imposto de consumo (bebidas alcoólicas)", perUnitNum := 20, minAbvBp := 2999,
     statute := "Lei n.º 4/99/M, Tabela Grupo II (Lei n.º 8/2008): teor alcoólico igual ou superior a 30 % vol, MOP 20,00 por litro (10 % do valor CIF não calculado)" }]

/-- Official DSAJ Law4/99/M table as8/2008 and9/2015:
https://bo.dsaj.gov.mo/bo/i/99/50/lei04.asp
For imported non-rice spirit beverages, cifValue certifies the complete legal
CIF/Macao import value; quantity is millilitres. cigarsKg and manufacturedTobaccoKg
certify the table's tobacco class and quantity in thousandths of kilogram.
The Group II and III tables remain in force in 2026 (official annotated act read
26 November 2026); Law 15/2026 art. 7: "A presente lei entra em vigor no dia 1 de Setembro de 2027."
Table II: "Bebidas com teor alcoólico, em volume superior ou igual a 30% (a 20.º), excepto vinho de arroz";
"Imposto «ad-valorem» sobre o valor de importação CIF/MACAU": "10%";
"Imposto específico (Patacas/litro)": "20.00". Source hashes/year/conditions:
Y26D/sources/mo_cif2026_source.json. New2026calculation represents integral
assessed MOP only, before collection/refund rules; fractional settlement is unread. -/
def qualifiedExcise2025 (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s,x) =>
    if (g.year == 2025 || g.year == 2026) &&
       s.amount >= 0 && s.quantity >= 0 && x.imported &&
       ((s.good == .spirits && CnmoGlobal.CnmoSub.ofText x.sub == CnmoGlobal.CnmoSub.«cifValue» && s.abvBp >= 0 && s.abvBp <= 10000) ||
        (s.good == .tobaccoOther && (CnmoGlobal.CnmoSub.ofText x.sub == CnmoGlobal.CnmoSub.«cigarsKg» || CnmoGlobal.CnmoSub.ofText x.sub == CnmoGlobal.CnmoSub.«manufacturedTobaccoKg»))) then
      if g.year == 2026 && s.good == .spirits && s.abvBp >= 3000 &&
          (s.amount * 100 + s.quantity * 20) % 1000 != 0 then [] else
      let due := if s.good == .spirits then
          if s.abvBp < 3000 then 0 else divR .down (s.amount * 100 + s.quantity * 20) 1000
        else divR .down (s.quantity * (if CnmoGlobal.CnmoSub.ofText x.sub == CnmoGlobal.CnmoSub.«cigarsKg» then 4326 else 600)) 1000
      [charge .excise "Imposto de consumo" (max s.amount s.quantity) id (fun _ => due)
        (event := "import release") (bearer := .consumer)
        (statute := "Law4/99/MTableGroupsII/III as8/2008art2 and9/2015art1;non-ricealcohol>=30percent:10percentCIF+20MOP/L;cigars4326MOP/kg;othermanufacturedtobacco600MOP/kg;https://bo.dsaj.gov.mo/bo/i/99/50/lei04.asp")]
    else (rules.filter (fun e => e.appliesTo g.year s x)).map (fun e => e.toCharge g.year s x)

def families : List Family :=
  [{ exciseRuleFamily "imposto de consumo" rules with run := fun _ g _ => (qualifiedExcise2025 g).filter (0 < ·.base) }]

def absent : List Absent :=
  [{ oecd := .vat, why := "no VAT or general sales tax in Macao; the Regulamento do Imposto de Consumo taxes tobacco and alcohol only" }]

def notes : List String := ["CN-MO 5121: imposto de consumo on cigarettes and on drinks of 30 % vol or more (MOP 20 per litre; the 10 % on CIF not computed), Lei n.º 4/99/M Grupos II and III"]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if (consumptionX g).any (fun (s,x) => s.good == .tobaccoOther && !((g.year == 2025 || g.year == 2026) && x.imported && (CnmoGlobal.CnmoSub.ofText x.sub == CnmoGlobal.CnmoSub.«cigarsKg» || CnmoGlobal.CnmoSub.ofText x.sub == CnmoGlobal.CnmoSub.«manufacturedTobaccoKg»))) then ["imposto de consumo: cigars (MOP 4 326/kg) and other manufactured tobacco (MOP 600/kg) not computed (grade C)"] else [])
  ++ (if (consumptionX g).any (fun (s,x) => s.good == .spirits && !((g.year == 2025 || g.year == 2026) && x.imported && CnmoGlobal.CnmoSub.ofText x.sub == CnmoGlobal.CnmoSub.«cifValue»)) then ["imposto de consumo: the 10 % on the CIF value of drinks of 30 % vol or more not computed (no CIF value in the input); MOP 20 per litre charged"] else [])


/-- Only the consumption diagnostics needed by the separate2026plan. -/
def spirits2026Notes (g : CanonGlobal) : List String :=
  if g.year != 2026 then [] else
  let ss := (consumptionX g).filter fun (s,_) => s.good == .spirits
  if ss.isEmpty then [] else
  ["5121 Macao 2026 spirits: ordinary taxable import release; cifValue certifies non-rice Table II classification and complete CIF/Macao value. Transit, duty-free, temporary/traveller/reimport treatment, aircraft/diplomatic exemptions and valuation disputes are not modelled. Assessed liability is before collection/refund and payment procedures, including RIC article28."] ++
  (if ss.any (fun (s,x) => x.imported && CnmoGlobal.CnmoSub.ofText x.sub == CnmoGlobal.CnmoSub.«cifValue» &&
      s.amount >= 0 && s.quantity >= 0 && s.abvBp >= 3000 && s.abvBp <= 10000 &&
      (s.amount * 100 + s.quantity * 20) % 1000 != 0) then
    ["5121 Macao 2026 spirits uncomputed: the combined 10percent CIF plus20MOP/litre liability contains fractional MOP. The integer output cannot represent it and no settlement-rounding rule is verified. This is not a tax exemption."] else []) ++
  (if ss.any (fun (s,x) => !(x.imported && CnmoGlobal.CnmoSub.ofText x.sub == CnmoGlobal.CnmoSub.«cifValue» &&
      s.amount >= 0 && s.quantity >= 0 && s.abvBp >= 0 && s.abvBp <= 10000)) then
    ["5121 Macao 2026 spirits: complete import/CIF/classification facts are absent or invalid; the CIF component is uncomputed and only the existing volume component may be shown. A complete tax liability is not established."] else [])

/-- RIC arts. 2 and 4: production and release into consumption are distinct.
Article 4(2)(a): "A alienação, a qualquer título, dos produtos fabricados no
Território", excluding domestic exports and fiscal-storage/free-shop destinations.
Only the missing 2026 status is added; monetary rules and 2025 stay unchanged.
Official versions, hashes and conditions: Y26D/sources/mo_tobacco_20261127.json. -/
def tobacco2026Notes (g : CanonGlobal) : List String :=
  if g.year != 2026 then [] else
  if (consumptionX g).any (fun (s,x) => s.good == .tobaccoOther &&
      !(x.imported && (CnmoGlobal.CnmoSub.ofText x.sub == CnmoGlobal.CnmoSub.«cigarsKg» || CnmoGlobal.CnmoSub.ofText x.sub == CnmoGlobal.CnmoSub.«manufacturedTobaccoKg»))) then
    ["5121 Macao 2026 tobacco uncomputed: the present route requires a classified ordinary import. Local production requires the taxable disposal and destination facts under RIC article4(2)(a), together with taxpayer and nonincidence/exemption status under articles3,5,13,14. Missing origin or Table III class also leaves this route uncomputed. A missing charge is not an exemption or a zero liability."]
  else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard absent.length == 1
def d (y : Nat) (s : Spend) (x : SpendX) : List Int := (rules.filter (·.appliesTo y s x)).map (·.duty y s x)
-- 200 cigarettes x MOP 1,50 = 300; 10 l of drinks: 30 % vol MOP 200, 29,99 % vol nothing
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard d 2025 { good := .cigarettes, amount := 0, quantity := 200000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 9 1)) } == [300]
#guard d 2025 { good := .spirits, amount := 0, quantity := 10000, abvBp := 3000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 9 1)) } == [200]
#guard d 2025 { good := .spirits, amount := 0, quantity := 10000, abvBp := 2999 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 9 1)) } == []
#guard d 2025 { good := .beer, amount := 0, quantity := 10000, abvBp := 500 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 9 1)) } == []

/- Lei n.º 4/99/M Tabela II (DSAJ annotated text): «Bebidas com teor alcoólico, em volume superior ou igual a 30% ...
10% 20.00»; Tabela III «Charutos e cigarrilhas ... 4.326,00/kg», «Outros produtos de tabaco ... 2403 600,00/kg» (O9).
- spirits 30 % vol, CIF 123,450, 7.350 l: 10 % x 123,450 = 12,345 + 20 x 7.35 = 147 -> 12,492
- cigars 12.345 kg x 4,326 = 53,404.47 -> 53,404; other manufactured tobacco 12.345 kg x 600 = 7,407 -/
-- provenance: statute (Lei n.º 4/99/M Tabelas II and III, as amended by Lei n.º 8/2008 and Lei n.º 9/2015)
def o9g (good : Good) (amt q abv : Int) (sub : String) : CanonGlobal :=
  { id := "c", year := 2026, household := { id := "c", year := 2026 },
    consumption := [{ good := good, amount := amt, quantity := q, abvBp := abv }],
    raw := Lean.Json.mkObj [("consumption", Lean.Json.arr #[Lean.Json.mkObj [("sub", Lean.Json.str sub), ("imported", Lean.Json.bool true)]])] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (qualifiedExcise2025 (o9g .spirits 123450 7350 3000 "cifValue")).map (·.due) == [12492]
#guard (qualifiedExcise2025 (o9g .tobaccoOther 0 12345 0 "cigarsKg")).map (·.due) == [53404]
#guard (qualifiedExcise2025 (o9g .tobaccoOther 0 12345 0 "manufacturedTobaccoKg")).map (·.due) == [7407]

end CnmoGlobal.Consumption
