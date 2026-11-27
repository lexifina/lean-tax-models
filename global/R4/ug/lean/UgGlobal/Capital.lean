import R4Common
import UgTax.Basic

/-! # UG 2025: Capital (P3-P7; generated from specs/pkgs/ug.json)

Withholding tax on dividends (resident) (ITA s. 128 (1); Third Schedule Part IX para 1 (15 %)): Third Schedule Part IX: "1. The withholding tax rate applicable for interest and dividend payments to a resident person under sections 127 and 128 excluding interest on government securities is 15%. 2. The withholding tax rate applicable for dividend payments from companies listed on the stock exchange to individuals under section 128 is 10%. 3. The withholding tax rate for interest payments on Government securities to a resident person ... (a) twenty percent ... not exceed ten years; (b) ten percent ... at least ten years." -/

namespace UgGlobal
open TaxKernel TaxKernel.Global

/-- National Uganda, ITA ss. 128(1), 139(c), Schedule 4 Part IX paras. 1-2.
Held Act version 2024-12-23 and SHA256 are cited in UgTax.Basic; both 2025/2026.
"The withholding tax rate ... for ... dividend payments ... is 15%";
"dividend payments from companies listed on the stock exchange to individuals ... is 10%".
URA Guide FY2025/26 (2025-12-09), cited in UgTax.Basic, confirms the listed-company 10% rate.
Only explicit payer listing metadata selects the exception. -/
def dividendCharges (amount : Int) (source : Lean.Json) (event : String) : List Charge :=
  let rate := if boolField source "listedCompany" then 1000 else 1500
  [charge .pit "Withholding tax on dividends (resident)" amount id (fun x => UgTax.pct rate (pos x))
    (event := event) (statute := "ITA ss. 128(1), 139(c), Schedule 4 Part IX paras. 1-2")]

def divWht : Family :=
  { name := "1100 Withholding tax on dividends (resident)", covers := [],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      (g.incomes.zipIdx.filter (fun (x, _) => x.kind == .dividend && !x.foreign)).flatMap fun (x, i) =>
        dividendCharges x.amount ((arrField g.raw "incomes").getD i Lean.Json.null) s!"income {i + 1} (dividend)" }

def divWhtT : CanonGlobal := { id := "h", household := { id := "h" }, incomes := [{ kind := .dividend, amount := 1000000 }] }
#guard ((divWht.run [] divWhtT []).map (·.due)) == [150000]

/-- ITA ss. 127(1)-(2), 139(a), 146(3)-(4), Sch. 4 Part IX, keys 2025/2026.
"15%" is a collection payment; ordinary interest remains assessed at the annual scale.
The equal negative credit prevents counting both the collection and the assessment.
S. 127(2)(a): "interest paid by a natural person" is not subject to withholding. -/
def interestCharges (amount : Int) (source : Lean.Json) (event : String) : List Charge :=
  let x := pos amount
  if x == 0 || !(UgTax.interestSupported source) || strField source "payer" == "individual" then [] else
  let rate := UgTax.interestRate source
  if rate == 0 then [] else -- maturity missing or exactly ten years: disclose instead of choosing an unresolved statutory rate.
  let w := UgTax.pct rate x
  let collection := flatCharge .pit "Withholding tax on interest (resident)" w
    (event := event) (base := x) (statute := "ITA s. 127(1), Schedule 4 Part IX")
  if UgTax.interestFinal source then [collection] else
    let credited := flatCharge .pit "Credit for resident interest withholding" (-w)
      (event := event) (base := x) (statute := "ITA s. 146(3)-(4): non-final withholding credited on assessment")
    [collection, { credited with gross := 0, credit := w }] -- s. 146(3): identify the credit, with due = gross - credit.

def intWht : Family :=
  { name := "1100 Withholding tax on interest (resident)", covers := [],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      (g.incomes.zipIdx.filter (fun (x, _) => x.kind == .interest && !x.foreign)).flatMap fun (x, i) =>
        interestCharges x.amount ((arrField g.raw "incomes").getD i Lean.Json.null) s!"income {i + 1} (interest)" }

def intWhtT : CanonGlobal := { id := "h", household := { id := "h" }, incomes := [{ kind := .interest, amount := 1000000 }] }
#guard ((intWht.run [] intWhtT []).map (·.due)) == [150000, -150000] -- s. 146(3): collection and credit; assessment is in PIT.

/-- No substitute rate when a Government-security payment has unresolved maturity. -/
def interestNotes (g : CanonGlobal) : List String :=
  let h := UgTax.interestMeta g.raw
  let unresolved := (g.household.interest != 0 && UgTax.interestFinal h && UgTax.interestRate h == 0) ||
    (arrField g.raw "incomes").any (fun j => strField j "kind" == "interest" &&
      intField j "amount" != 0 && UgTax.interestFinal j && UgTax.interestRate j == 0)
  let unsupported := (pos g.household.interest != 0 && !(UgTax.interestSupported h)) ||
    g.incomes.zipIdx.any (fun (x, i) => x.kind == .interest && pos x.amount != 0 &&
      (x.foreign || !(UgTax.interestSupported ((arrField g.raw "incomes").getD i Lean.Json.null))))
  (if unsupported then [UgTax.interestScopeMessage] else []) ++
    (if unresolved then ["1100 Government-security interest: maturityYears missing or exactly ten years; withholding amount not computed (Schedule 4 Part IX para 3 overlap)"] else [])

def capitalNotes (g : CanonGlobal) : List String :=
  interestNotes g ++
  (if !(g.incomes.isEmpty && g.disposals.isEmpty) then ["ITA Schedule 4 Part IX: dividend payments by listed companies use 10 % only with explicit listedCompany payer metadata; other resident company dividends use 15 % final under s. 139(c); ordinary interest is assessable with s. 146(3) withholding credit"] else []) ++ (if !(g.incomes.isEmpty && g.disposals.isEmpty) then ["Government-security interest needs payer bankOfUganda, instrument treasuryBill/governmentSecurity and maturityYears; exact ten-year overlap in Schedule 4 Part IX para 3 requires review; foreign interest and special recipient capacities require separate review"] else [])

end UgGlobal
