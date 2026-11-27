import R4Common
import UgTax.Basic

/-! # UG 2025: Capital (P3-P7; generated from specs/pkgs/ug.json)

Withholding tax on dividends (resident) (ITA s. 128 (1); Third Schedule Part IX para 1 (15 %)): Third Schedule Part IX: "1. The withholding tax rate applicable for interest and dividend payments to a resident person under sections 127 and 128 excluding interest on government securities is 15%. 2. The withholding tax rate applicable for dividend payments from companies listed on the stock exchange to individuals under section 128 is 10%. 3. The withholding tax rate for interest payments on Government securities to a resident person ... (a) twenty percent ... not exceed ten years; (b) ten percent ... at least ten years." -/

namespace UgGlobal
open TaxKernel TaxKernel.Global

def divWht : Family :=
  R4.finalWhtFamily .dividend "Withholding tax on dividends (resident)" 1500 "ITA s. 128 (1); Third Schedule Part IX para 1 (15 %)"

def divWhtT : CanonGlobal := { id := "h", household := { id := "h" }, incomes := [{ kind := .dividend, amount := 1000000 }] }
#guard ((divWht.run [] divWhtT []).map (·.due)) == [150000]

/-- ITA ss. 127(1)-(2), 139(a), 146(3)-(4), Sch. 4 Part IX, keys 2025/2026.
"15%" is a collection payment; ordinary interest remains assessed at the annual scale.
The equal negative credit prevents counting both the collection and the assessment.
S. 127(2)(a): "interest paid by a natural person" is not subject to withholding. -/
def interestCharges (amount : Int) (source : Lean.Json) (event : String) : List Charge :=
  let x := pos amount
  if x == 0 || strField source "payer" == "individual" || boolField source "exemptOrganisation" then [] else
  let w := UgTax.pct (UgTax.interestRate source) x
  let collection := flatCharge .pit "Withholding tax on interest (resident)" w
    (event := event) (base := x) (statute := "ITA s. 127(1), Schedule 4 Part IX")
  if UgTax.interestFinal source then [collection] else
    [collection, flatCharge .pit "Credit for resident interest withholding" (-w)
      (event := event) (base := x) (statute := "ITA s. 146(3)-(4): non-final withholding credited on assessment")]

def intWht : Family :=
  { name := "1100 Withholding tax on interest (resident)", covers := [],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      (g.incomes.zipIdx.filter (fun (x, _) => x.kind == .interest && !x.foreign)).flatMap fun (x, i) =>
        interestCharges x.amount ((arrField g.raw "incomes").getD i Lean.Json.null) s!"income {i + 1} (interest)" }

def intWhtT : CanonGlobal := { id := "h", household := { id := "h" }, incomes := [{ kind := .interest, amount := 1000000 }] }
#guard ((intWht.run [] intWhtT []).map (·.due)) == [150000, -150000] -- s. 146(3): collection and credit; assessment is in PIT.

def capitalNotes (g : CanonGlobal) : List String :=
  (if !(g.incomes.isEmpty && g.disposals.isEmpty) then ["ITA Third Schedule Part IX: 10 % for listed-company dividends to individuals not separable; dividends are final under s. 139(c); ordinary interest is assessable and its withholding is credited under s. 146(3)"] else []) ++ (if !(g.incomes.isEmpty && g.disposals.isEmpty) then ["Government-security interest needs payer bankOfUganda, instrument treasuryBill/governmentSecurity and maturityYears; exact ten-year overlap in Schedule 4 Part IX para 3 requires review; foreign interest and special recipient capacities require separate review"] else [])

end UgGlobal
