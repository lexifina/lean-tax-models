import ChGlobal.Pit
import ChGlobal.Corporate
import TaxKernel.Global2

/-!
# Switzerland (Zurich): optional inputs read by the 2025 model and the 2026 key (absent by default)

| Key | Provision |
|---|---|
| company `patentBoxIncome` {amount, nexusBp}, `rdExpenses` | StHG arts. 24a-24b (patent box), 25a (R&D deduction), 25b (relief limit 70 %); StG ZH §§ 64a (90 % relief), 65a (50 % extra deduction), 65b (70 %): cantonal and municipal profit tax only |
| company `holdingStatusBefore2020` | no effect (NVG, 2026-11-25): StHG art. 28 Abs. 2-4 were repealed on 1 January 2020 (STAF) and art. 78g Abs. 1 taxes the hidden reserves of a former status company separately only "innert den nächsten fünf Jahren" (to the end of 2024), so nothing of the status reaches 2025 or 2026; the key is read and ignored |
| consumption[] `freeport` | ZG arts. 62-66 (open customs warehouses and free warehouses: goods not imported), MWSTG arts. 23 Abs. 3, 53 Abs. 1 (no import VAT while stored) |
| household `premiumSubsidy` {amount, incomeLimit} | KVG art. 65; EG KVG ZH §§ 17-18 (premium reduction paid when the determining income is at most the limit) |

A line without these keys gives the same output as before (compat evidence: cover/WA/compat/CH.txt). "As if" amounts
are the released model's own total on the line with the stated change, less its total on the line as given.
-/

namespace ChGlobal.Cover
open TaxKernel TaxKernel.Global Lean

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []
def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok .null => false | .ok _ => true | .error _ => false
def co (g : CanonGlobal) : Json := g.raw.getObjValD "company"
def bp (x r : Int) : Int := divR .down (x * r) BP
def adultsOf (g : CanonGlobal) : List Json := arr (g.household.raw.getObjValD "adults")
def flagged (g : CanonGlobal) (f : String) : Bool := (strList (co g) "flags").contains f

/-- The line with adult `i`'s `wages` / `selfEmployment` / `pension` set by `f` (the Canon, its raw line and the
household object of the global line). -/
def setAdult (g : CanonGlobal) (i : Nat) (k : String) (f : Int → Int) : CanonGlobal :=
  let upd (a : Adult) : Adult :=
    if k == "wages" then { a with wages := f a.wages } else if k == "selfEmployment" then { a with selfEmployment := f a.selfEmployment }
    else { a with pension := f a.pension }
  let rawAdults (j : Json) : Json := match j.getObjValD "adults" with
    | .arr xs => j.setObjVal! "adults" (Json.arr (xs.toList.zipIdx.map (fun (aj, n) =>
        if n == i then aj.setObjVal! k (toJson (f (intField aj k))) else aj)).toArray)
    | _ => j
  let c := g.household
  let c := { c with adults := c.adults.zipIdx.map (fun (a, n) => if n == i then upd a else a), raw := rawAdults c.raw }
  let r := match g.raw.getObjVal? "household" with
    | .ok h => g.raw.setObjVal! "household" (rawAdults h)
    | .error _ => g.raw
  { g with household := c, raw := r }

/-- The released model's total on `g'` less its total on `g`. -/
def asIf (m : GlobalModel) (args : List String) (g g' : CanonGlobal) : Int :=
  (m.computeGlobal args g').total - (m.computeGlobal args g).total

def withProfit (g : CanonGlobal) (p : Int) : CanonGlobal :=
  { g with company := { g.company with profit := p }, raw := match g.raw.getObjVal? "company" with
    | .ok c => g.raw.setObjVal! "company" (c.setObjVal! "profit" (toJson p)) | .error _ => g.raw }


def relief (g : CanonGlobal) : Int :=
  let c := co g
  let pb := c.getObjValD "patentBoxIncome"
  let box := if has c "patentBoxIncome" then bp (bp (pos (intField pb "amount")) (clamp 0 BP (intField pb "nexusBp" BP))) 9000 else 0
  let rd := bp (pos (intField c "rdExpenses")) 5000
  min (box + rd) (bp (pos g.company.profit) 7000)

def keyed (g : CanonGlobal) : Bool :=
  (g.entity == .company && (has (co g) "patentBoxIncome" || has (co g) "rdExpenses"))
  || (arr (g.raw.getObjValD "consumption")).any (fun s => boolField s "freeport") || has g.household.raw "premiumSubsidy"

def withoutFreeport (g : CanonGlobal) : CanonGlobal :=
  let js := arr (g.raw.getObjValD "consumption")
  if js.length != g.consumption.length then g else
  { g with consumption := ((g.consumption.zip js).filter fun (_, j) => !boolField j "freeport").map (·.1) }

def wrapFam (f : Family) : Family :=
  if f.covers.contains .cit then
    { f with run := fun a g p =>
        if !keyed g || g.entity != .company then f.run a g p else
        let cs := f.run a g p
        let cs2 := f.run a (withProfit g (g.company.profit - relief g)) p
        cs.filter (fun ch => ch.oecd != .cit || ch.level == .central) ++ cs2.filter (fun ch => ch.oecd == .cit && ch.level != .central) }
  else if f.covers.contains .vat || f.covers.contains .goodsOther then
    { f with run := fun a g p => if keyed g then f.run a (withoutFreeport g) p else f.run a g p }
  else f

def subsidy (c : Canon) : Int :=
  let s := c.raw.getObjValD "premiumSubsidy"
  if !has c.raw "premiumSubsidy" || c.gross > intField s "incomeLimit" 0 then 0 else pos (intField s "amount")


/-- Federal premium stamp duty on a domestic policyholder's policy with a foreign
insurer outside federal supervision. The input states the policy class and insurer status. -/
def insuranceLevies25 : List RecordLevy :=
  [{ list := .documents, oecd := .transactions, tax := "Versicherungsprämienabgabe",
     kinds := ["insurancePolicy"],
     conds := [.text "role" ["holder"], .text "counterparty" ["nonResident"],
               .flag "foreignInsurerUnsupervised" true, .text "class" ["general"]],
     base := .field "amount", rate := { bands := [{ rateNum := 5 }], rateDen := 100 },
     entity := some .household,
     statute := "Stempelabgabengesetz (SR 641.10) arts. 21(b), 23, 24(1), 25: 5% cash premium; art. 22 health, accident, periodic life, cargo and reinsurance exemptions" },
   { list := .documents, oecd := .transactions, tax := "Versicherungsprämienabgabe",
     kinds := ["insurancePolicy"],
     conds := [.text "role" ["holder"], .text "counterparty" ["nonResident"],
               .flag "foreignInsurerUnsupervised" true, .text "class" ["life_single_redeemable"]],
     base := .field "amount", rate := { bands := [{ rateNum := 25 }], rateDen := 1000 },
     entity := some .household,
     statute := "Stempelabgabengesetz (SR 641.10) arts. 21(b), 23, 24(1), 25: 2.5% life cash premium; art. 22 periodic and nonredeemable life exemptions" },
   { list := .documents, oecd := .transactions, tax := "Versicherungsprämienabgabe (exempt)",
     kinds := ["insurancePolicy"],
     conds := [.text "role" ["holder"], .text "counterparty" ["nonResident"],
               .flag "foreignInsurerUnsupervised" true,
               .text "class" ["health", "accident", "life_periodic", "life_nonredeemable", "reinsurance", "cargo", "hail", "unemployment", "livestock"]],
     base := .field "amount", rate := { bands := [{ rateNum := 0 }], rateDen := 100 },
     entity := some .household,
     statute := "Stempelabgabengesetz (SR 641.10) art. 22: named exempt premium categories" }]


/-- Premiums in the domestic portfolio of a Swiss supervised or public-law insurer;
`insurerTaxable` explicitly attests the Article 21(a) insurer status. -/
def insuranceIssuerLevies25 : List RecordLevy :=
  [{ list := .documents, oecd := .transactions, tax := "Versicherungsprämienabgabe",
     kinds := ["insurancePolicy"],
     conds := [.text "role" ["issuer"], .flag "domesticInsurancePortfolio" true,
               .flag "insurerTaxable" true, .text "class" ["general"]],
     base := .field "amount", rate := { bands := [{ rateNum := 5 }], rateDen := 100 },
     entity := some .company,
     statute := "Stempelabgabengesetz (SR 641.10) arts. 21(a), 23, 24(1), 25: taxable insurer, 5% cash premium; art. 22 exemptions" },
   { list := .documents, oecd := .transactions, tax := "Versicherungsprämienabgabe",
     kinds := ["insurancePolicy"],
     conds := [.text "role" ["issuer"], .flag "domesticInsurancePortfolio" true,
               .flag "insurerTaxable" true, .text "class" ["life_single_redeemable"]],
     base := .field "amount", rate := { bands := [{ rateNum := 25 }], rateDen := 1000 },
     entity := some .company,
     statute := "Stempelabgabengesetz (SR 641.10) arts. 21(a), 23, 24(1), 25: taxable insurer, 2.5% qualifying life cash premium; art. 22 exemptions" },
   { list := .documents, oecd := .transactions, tax := "Versicherungsprämienabgabe (exempt)",
     kinds := ["insurancePolicy"],
     conds := [.text "role" ["issuer"], .flag "domesticInsurancePortfolio" true,
               .flag "insurerTaxable" true,
               .text "class" ["health", "accident", "life_periodic", "life_nonredeemable", "reinsurance", "cargo", "hail", "unemployment", "livestock"]],
     base := .field "amount", rate := { bands := [{ rateNum := 0 }], rateDen := 100 },
     entity := some .company,
     statute := "Stempelabgabengesetz (SR 641.10) art. 22: named exempt premium categories" }]

def insuranceFamily25 : Family :=
  recordLevyFamily "4400 Versicherungsprämienabgabe" (insuranceLevies25 ++ insuranceIssuerLevies25)

def wrapModel (y : Nat) (m : GlobalModel) : GlobalModel :=
  { m with
    pit := fun args c =>
      let j := m.pit args c
      if !has c.raw "premiumSubsidy" then j else
      match j with
      | .obj _ => j.setObjVal! "benefits" (toJson (intField j "benefits" + subsidy c))
      | _ => j,
    families := m.families.map wrapFam ++ (if y == 2025 then [insuranceFamily25] else []),
    unsupported := fun a g => m.unsupported a g ++ (if y == 2025 && has g.raw "documents" then recordLevyNotes (insuranceLevies25 ++ insuranceIssuerLevies25) g else []) ++ (if keyed g then ["optional inputs: patent box and R&D relief on the cantonal and municipal profit tax only (Zurich), within the 70 % limit; premium subsidy paid as given when the household's gross income is within the limit"] else []) }

end ChGlobal.Cover
