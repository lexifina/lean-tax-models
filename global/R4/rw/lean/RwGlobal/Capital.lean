import R4Common
import RwGlobal.CapitalPeriod

/-! # RW 2025: Capital (P3-P7; generated from specs/pkgs/rw.json)

Withholding tax on dividends (Law n° 027/2022 of 20/10/2022 on income tax, art. 60, Official Gazette
Special 28/10/2022 pp. 80-83; not amended by Laws 051/2023 and 014/2025):
- General rate: 15 % (« quinze pour cent (15%) ») on payments by resident persons to unregistered
  beneficiaries or registered beneficiaries without a recent income tax declaration, including
  dividends (1°) and financial interests (2°).
- Reduced rate (p. 83, reduced-rate para. 1°): 5 % (« cinq pourcent (5%) ») on dividends and
  interest on securities listed on capital market if the beneficiary is a resident taxpayer of
  Rwanda or of the East African Community. -/

namespace RwGlobal
open Lean TaxKernel TaxKernel.Global

/-- Evaluate the art. 60 dividend withholding rate (in basis points) from declared profile facts.
Official record: Law 027/2022 art. 60, Official Gazette Special 28/10/2022 pp. 80-83
(`https://apis.amategeko.gov.rw/v1/site/documents-files/4482`,
SHA256 `e125a5a89e70601ea4d633f1512fdb1660d29d968b1a63c7007e22ba27005848`).
Returns `some 1500` (15 %) for ordinary/unlisted or listed non-Rwanda/non-EAC beneficiaries,
`some 500` (5 %) for listed securities with Rwanda or EAC resident beneficiary, and `none` when an
explicit declaration is incomplete or outside art. 60's ordinary resident-payer withholding scope. -/
def dividendFactsRate (facts : Json) : Option Nat :=
  if (facts.getObjVal? "payerResidentRwanda").isOk &&
      jsonBool? facts "payerResidentRwanda" != some true then none else
  let statusGiven := (facts.getObjVal? "beneficiaryRegisteredWithRra").isOk ||
    (facts.getObjVal? "beneficiaryHasRecentIncomeTaxDeclaration").isOk
  let status := !statusGiven || jsonBool? facts "beneficiaryRegisteredWithRra" == some false ||
    jsonBool? facts "beneficiaryHasRecentIncomeTaxDeclaration" == some false
  if !status then none else
  if !(facts.getObjVal? "listedOnCapitalMarket").isOk then some 1500 else
  match jsonBool? facts "listedOnCapitalMarket" with
  | some false => some 1500
  | some true =>
    if jsonBool? facts "beneficiaryResidentRwanda" == some true ||
        jsonBool? facts "beneficiaryResidentEAC" == some true then some 500 else
    if jsonBool? facts "beneficiaryResidentRwanda" == some false &&
        jsonBool? facts "beneficiaryResidentEAC" == some false then some 1500 else none
  | none => none

private def dividendEventRate (g : CanonGlobal) (index : Nat) : Option Nat :=
  match (arrField g.raw "incomes")[index]? with
  | none => some 1500
  | some (.obj fields) => dividendFactsRate (Json.obj fields)
  | some _ => none

def whtDiv : Family :=
  CapitalPeriod.restrict .dividend
    { name := "1100 Withholding tax on dividends (15 %)", covers := [],
      run := fun _ g _ =>
        if g.entity == .company then [] else
        (g.incomes.zipIdx.filter (fun (x, _) => x.kind == .dividend && !x.foreign)).filterMap fun (x, i) =>
          match dividendEventRate g i with
          | some 1500 =>
            some (charge .pit "Withholding tax on dividends (15 %)" x.amount id
              (fun y => divR .down (1500 * pos y) BP) (event := s!"income {i + 1} (dividend)")
              (statute := "Law n° 027/2022 of 20/10/2022 on income tax, art. 60 1° (not amended by laws 051/2023 and 014/2025)"))
          | some 500 =>
            some (charge .pit "Withholding tax on listed dividends (5 %)" x.amount id
              (fun y => divR .down (500 * pos y) BP) (event := s!"income {i + 1} (dividend)")
              (statute := "Law 027/2022 art. 60, reduced-rate paragraph 1° (Official Gazette Special 28/10/2022 p. 83)"))
          | _ => none }

def dividendEventNotes (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  (g.incomes.zipIdx.filter (fun (x, _) => x.kind == .dividend && !x.foreign && x.amount > 0)).filterMap fun (_, i) =>
    if (dividendEventRate g i).isSome then none else
    some s!"income {i + 1} (dividend): dividend withholding not assessed; the declared payer, registration/return or listed-beneficiary profile is incomplete or outside Law 027/2022 art. 60's ordinary resident-payer withholding scope. Listed securities require known Rwanda/EAC residence for the 5% rate."

def whtDivT : CanonGlobal := { id := "h", household := { id := "h" }, incomes := [{ kind := .dividend, amount := 1000000 }] }
#guard ((whtDiv.run [] whtDivT []).map (·.due)) == [150000]

private def whtDivEventCase (attrs : List (String × Json)) : CanonGlobal :=
  let recObj := Json.mkObj ([("kind", toJson "dividend"), ("amount", toJson (1200000 : Int))] ++ attrs)
  { id := "h", household := { id := "h" }, incomes := [{ kind := .dividend, amount := 1200000 }],
    raw := Json.mkObj [("incomes", Json.arr #[recObj])] }

#guard ((whtDiv.run [] (whtDivEventCase [("payerResidentRwanda", toJson true), ("listedOnCapitalMarket", toJson true), ("beneficiaryResidentRwanda", toJson true)]) []).map (·.due)) == [60000]
#guard ((whtDiv.run [] (whtDivEventCase [("payerResidentRwanda", toJson true), ("listedOnCapitalMarket", toJson true), ("beneficiaryResidentEAC", toJson true)]) []).map (·.due)) == [60000]
#guard ((whtDiv.run [] (whtDivEventCase [("payerResidentRwanda", toJson true), ("listedOnCapitalMarket", toJson true), ("beneficiaryResidentRwanda", toJson false), ("beneficiaryResidentEAC", toJson false)]) []).map (·.due)) == [180000]
#guard ((whtDiv.run [] (whtDivEventCase [("payerResidentRwanda", toJson true), ("listedOnCapitalMarket", toJson false), ("beneficiaryResidentRwanda", toJson true)]) []).map (·.due)) == [180000]
#guard ((whtDiv.run [] (whtDivEventCase [("payerResidentRwanda", toJson true), ("listedOnCapitalMarket", toJson true)]) []).map (·.due)) == []
#guard !(dividendEventNotes (whtDivEventCase [("payerResidentRwanda", toJson true), ("listedOnCapitalMarket", toJson true)])).isEmpty

def whtInt : Family :=
  CapitalPeriod.restrict .interest (R4.finalWhtFamily .interest "Withholding tax on interest (15 %)" 1500 "Law n° 027/2022 art. 60 2° [text version: Law n° 027/2022 of 20/10/2022 as published, not amended on this point by Laws 051/2023 and 014/2025]")

def whtIntT : CanonGlobal := { id := "h", household := { id := "h" }, incomes := [{ kind := .interest, amount := 1000000 }] }
#guard ((whtInt.run [] whtIntT []).map (·.due)) == [150000]

def capitalNotes (g : CanonGlobal) : List String :=
  CapitalPeriod.notes g ++ dividendEventNotes g

end RwGlobal
