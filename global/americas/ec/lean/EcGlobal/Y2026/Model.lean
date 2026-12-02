import EcGlobal.Model
import TaxKernel.Global2
import EcGlobal.Y2026.Consumption
import EcGlobal.Y2026.PitLine
import EcGlobal.Y2026.Capital

/-!
# Ecuador: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| PIT | changed | copy |
-/

namespace EcGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5121 ICE (tarifas especificas: cigarrillos, alcohol, cerveza)" => .replace EcGlobal.Y2026.Consumption.families
  | "Impuesto al Valor Agregado" =>
    .same "art. 65 text unchanged (13 %, President may set 13-15 %; quoted in D.E. 465 recitals, R.O. 5S 341 of 5.8.2026)."
  | "1200 Impuesto a la renta (sociedades)" =>
    .same "SRI codification (última reforma 24.10.2025) text read; 2026 amendments screened: laws 19-44 of the Asamblea 2025-2029 (R.O. 11.2.2026-11.11.2026; none between 24.10.2025, the ...; 2026 amendments screened: laws 19-44 of the Asamblea 2025-2029 (R.O. 11.2.2026-11.11.2026; none between 24.10.2025, the SRI codification date, and 11.2.2026; no decree-laws) re ..."
  | "1100 impuesto a la renta único: utilidad en la enajenación de acciones (LRTI)" =>
    .same "SRI codification (última reforma 24.10.2025) text read; 2026 amendments screened: laws 19-44 of the Asamblea 2025-2029 (R.O. 11.2.2026-11.11.2026; none between 24.10.2025, the SRI codification date, and 11.2.2026; no decree-laws) read in the R.O."
  | "2200 IESS employer contribution" =>
    .same "Laws 19-44 of 2026: no amendment of the Ley de Seguridad Social rates (law 25 amends the ISSPOL/ISSFA laws only)."
  | "1100 capital income and gains stacked on the 1.x model" => .replace [EcGlobal.Y2026.Capital.capF26]
  | "4300 Impuesto a la renta sobre herencias, legados y donaciones (F2)" => .replace [EcGlobal.F2Gifts15.family26]
  | "2300 Aporte al IESS de afiliados voluntarios y autónomos (F3)" => .replace [EcGlobal.F3Wages7.family26]
  | "5200 Impuesto a la propiedad de vehiculos motorizados (X4)" => .same "unchanged in 2026: the same SRI table for the 2026 fiscal year; the legal base was last reformed on 14.7.2025, before it"
  | "5200 Impuesto a la compra de vehiculos usados (1 %) (K3)" => .same "unchanged in 2026: the same SRI page and law"
  | "1100 utilidad en la enajenación de bonos (LRTI art. 8 num. 3, tarifa del art. 36)" => .replace [EcGlobal.Capital.bondFOf EcGlobal.Y2026.Capital.pitOf26]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "LRTI art. 36 a) Tabla 2026 (Res. NAC-DGERCGC25-00000043, R.O. 2.º Supl. 194, 30.12.2025; pit), fracción básica column derived (B); 2026-only copy EcGlobal/Y2026/Pit, 4 guards + 3 copied",
    families := familyYear,
    absent := [{ oecd := .salesTax, why := "bulk-touches: repo ecuador-law constitucion: the only version in the window (2025-11-16, commit 9c8a33a3cdb6, 'CRE: 4 provisions, wording unchanged', referéndum) changes no file, so art. 301 reads ..." }],
    notes := ["Ecuador 2026: kernel 2.10.0 dated model; family statuses in EcGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    -- LRTI arts. 9 num. 24 and 51.1-51.4 stay applicable in 2026: SRI official consolidation (PDF metadata 2025-10-31; SHA-256 850ced1bc295596c2519dfdae69363f91a19c9e728b7d663e7ca631a064b4a32; https://www.sri.gob.ec/o/sri-portlet-biblioteca-alfresco-internet/descargar/67a341b5-cb7d-4de3-bd9b-b1f0a25b603d/Ley%20de%20R%c3%a9gimen%20Tributario%20Interno.pdf); no amendment in the 2026 screen above. Corporate carries the statutory conditions and rule-presence records.
    unsupported := fun args g => EcGlobal.Corporate.unsupported args g ++ EcGlobal.K3UsedVehicles13.notes26 g ++ EcGlobal.X4Vehicles13.notes26 g ++ EcGlobal.F3Wages7.notes26 g ++ EcGlobal.F2Gifts15.notes26 g ++ EcGlobal.Consumption.iceNotes g ++ EcGlobal.Y2026.Capital.unsupported26 args g }

/-- Impuesto de alcabala on a purchase of immovable property (2 Dec 2026). Código Orgánico de Organización
Territorial, Autonomía y Descentralización (COOTAD; consolidated copy of December 2015 on defensa.gob.ec, read
2 Dec 2026; later reforms of these articles were not searched): art. 527 a) «Los títulos traslaticios de dominio
onerosos de bienes raíces»; art. 531 «Son sujetos pasivos de la obligación tributaria, los contratantes que reciban
beneficio en el respectivo contrato ... Salvo estipulación específica, se presumirá que el beneficio es mutuo y
proporcional a la respectiva cuantía»; art. 532 «La base del impuesto será el valor contractual, si éste fuere
inferior al avalúo de la propiedad que conste en el catastro, regirá este último»; art. 535 «Sobre la base imponible
se aplicará el uno por ciento (1%)». Without a stipulation the benefit is mutual, so the buyer is booked half of the
1 %. Not applied: the additional taxes of art. 536 and the exemptions of art. 534. -/
def alcabala26 : Family :=
  { name := "4400 Impuesto de alcabala (mitad del comprador)", covers := [.transactions],
    run := fun _ g _ =>
      g.purchases.zipIdx.filterMap fun (p, i) =>
        if !p.kind.isRealEstate then none else
        let v := max p.price p.assessed
        let due := divR .down v 200
        if due ≤ 0 then none else
        some (flatCharge .transactions "Impuesto de alcabala (1 %, mitad del comprador)" due (event := s!"purchase {i + 1}") (level := .local) (base := v)
          (statute := "COOTAD arts. 527 a), 531, 532, 535: 1 % of the contract value or the cadastral value if higher; borne by both contracting parties, presumed mutual: half booked on the buyer")) }

#guard ((alcabala26.run [] { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 100000 }] } []).map (·.due)) == [500]

def model : GlobalModel :=
  { EcGlobal.model.forYear plan with
    families := (EcGlobal.model.forYear plan).families ++ [EcGlobal.Y2026.Capital.dividendFamily26, alcabala26] }

#guard EcGlobal.model.families.all (fun f => !plan.isUnknown f)
#guard model.year == "2026"

end EcGlobal.Y2026

namespace EcGlobal
open TaxKernel TaxKernel.Global

/-- Ecuador with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end EcGlobal
