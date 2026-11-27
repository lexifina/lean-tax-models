import PaGlobal.HouseholdConcepts

/-! Country owner: identify inputs whose Panama treatment is not computed.
The ordinary company education levy uses basic salaries; company payroll does not distinguish them.
Interest treatment depends on its source and exemption category. -/
namespace PaGlobal.OwnerNotes
open TaxKernel TaxKernel.Global

/-- Alcohol excise needs strength and volume; a stated zero differs from a missing fact. -/
def hasNumeric (j : Lean.Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok (.num _) => true | _ => false

def missingAlcoholFact (g : CanonGlobal) (k : String) : Bool :=
  let raw := (arrField g.raw "consumption").toList
  g.consumption.zipIdx.any fun (s, i) =>
    (s.good == .beer || s.good == .wine || s.good == .spirits) &&
      !(hasNumeric (raw.getD i Lean.Json.null) k)

def notes (g : CanonGlobal) : List String :=
  (if g.entity == .company && g.company.payroll > 0 then
    ["Seguro Educativo employer contribution on company payroll not computed; basic salaries are not distinguished"]
   else []) ++
  (if g.entity != .company && (g.household.interest != 0 ||
      g.incomes.any (fun i => i.kind == .interest && i.amount != 0)) then
    ["interest: source, exemptions and income-tax treatment not computed"]
   else []) ++
  (if missingAlcoholFact g "abvBp" then
    ["alcohol excise: alcohol strength (abvBp) not given; excise not computed"]
   else []) ++
  (if missingAlcoholFact g "quantity" then
    ["alcohol excise: beverage quantity not given; excise not computed"]
   else []) ++
  (if g.consumption.any (fun s => s.good == .transport) ||
      g.company.sales.any (fun s => s.good == .transport) ||
      g.company.inputs.any (fun s => s.good == .transport) then
    ["ITBMS transport: freight and passenger transport modes are not distinguished; exemption cannot be determined"]
   else []) ++
  (if g.entity != .company &&
      (g.household.adults.any (fun a => a.selfEmployment != 0) ||
       g.incomes.any (fun i => (i.kind == .selfEmployment || i.kind == .services) && i.amount != 0)) then
    ["independent work: 2026 mandatory CSS IVM is computed only for adults with paIndependentDomesticOrdinary and a nonnegative numeric paIndependentCotizable (Texto Unico Ley 51 arts. 1(21/23), 71, 76, 96(3)); missing status or declared base is unresolved; 2025 CSS, special regimes, voluntary health and Seguro Educativo not computed"]
   else []) ++
  (if g.year == 2026 &&
      ((g.entity == .company && g.company.payroll > 0) ||
       (g.entity != .company && g.household.adults.any (fun a => a.wages > 0))) then
    ["CSS: thirteenth-month employee and employer contributions and occupational risks not separately computed; annual wages do not distinguish components"]
   else []) ++
  (if g.year == 2026 && g.entity == .company then
    ["CAIR: alternative taxable-income calculation not computed; taxable gross income and waiver status are not established"]
   else [])

/-- Panama national CSS, 2026: Texto Unico Ley 51, G.O. 30284-B (22 May 2025),
arts. 1(21/23), 71, 76, 79 and 96(3). Official CSS copy:
https://www.css.gob.pa/wp-content/uploads/2025/05/TEXTO-UNICO-DE-LA-LEY-51-DE-2005-CSS-GACETA-OFICIAL-22-5-25.pdf
SHA256 cb27772bf99fcd56b1f19b5dbe8a266e8cf0f00351ea085ddc81cc05de47fe04.
"el 9.36 % del ingreso cotizable del trabajador independiente" (arts. 76, 96(3)).
The adult's paIndependentDomesticOrdinary flag supplies domestic service without an
employment relationship and outside occasional, seasonal and domestic-worker regimes
(arts. 1(21), 71); paIndependentCotizable supplies the legally declared annual CSS
contribution base (art. 1(23)), which is not inferred from gross fees. No compulsory
health charge is added (art. 71). 2025 commencement/base history remains unread. -/
def independentFamily : Family :=
  { name := "CSS independent IVM on declared contribution base (2026)",
    covers := [.sscSelf],
    run := fun _ g _ =>
      if g.year != 2026 || g.entity == .company then [] else
      ((arrField g.household.raw "adults").toList.zipIdx).flatMap fun (a, i) =>
        if boolField a "paIndependentDomesticOrdinary" &&
            hasNumeric a "paIndependentCotizable" && intField a "paIndependentCotizable" >= 0 then
          [charge .sscSelf "CSS independent IVM" (intField a "paIndependentCotizable") id
            (fun b => divR .halfUp (936 * b) BP)
            (event := s!"adult {i + 1}") (level := .social) (bearer := .entity)
            (statute := "Texto Unico Ley 51 arts. 1(21/23), 71, 76, 79, 96(3): mandatory independent IVM, 9.36 % of the declared contribution base; 2026")]
        else [] }

def withNotes (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families ++ (if m.year == "2026" then [independentFamily] else []),
    unsupported := fun args g => m.unsupported args g ++ notes g }

def dated (d : DatedModel) : DatedModel :=
  { d with base := withNotes d.base, years := d.years.map withNotes }

end PaGlobal.OwnerNotes
