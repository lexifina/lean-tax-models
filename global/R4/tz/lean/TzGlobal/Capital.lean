import R4Common

/-! # TZ 2025: Capital (P3-P7; generated from specs/pkgs/tz.json)

Final withholding tax on dividends to resident individuals (10 %) (Income Tax Act Cap. 332 s. 54, 82, 86 (final withholding payments for resident individuals), First Schedule para 4 (held The_Income_Tax_Act.txt) [text version: ITA Cap. 332 R.E. 2023 (as amended to Act 7 of 2023); Finance Act 2024 s. 46 (b) and Finance Act 2025 s. 60 (e) (in force 1 July 2025) amend para 4 (b) (iii) (resident sports royalties) and para 4 (c) (i)-(ii), (v) (resident service fees and insurance premiums 5 -> 10 %, gaming commissions): para 4 (b) (i) (bb) and (ii) are unchanged in 2025, no split]): First Schedule: withholding on dividends '(aa) of a corporation listed on the Dar es Salaam Stock Exchange ... five percent; or (bb) of any other corporation - ten percent'; s. 86: such payments to resident individuals are final.

Final withholding tax on interest to resident individuals (10 %) (Income Tax Act Cap. 332 s. 82, 86, First Schedule para 4 [text version: ITA Cap. 332 R.E. 2023 (as amended to Act 7 of 2023); Finance Act 2024 s. 46 (b) and Finance Act 2025 s. 60 (e) (in force 1 July 2025) amend para 4 (b) (iii) (resident sports royalties) and para 4 (c) (i)-(ii), (v) (resident service fees and insurance premiums 5 -> 10 %, gaming commissions): para 4 (b) (i) (bb) and (ii) are unchanged in 2025, no split]): First Schedule: 'in the case of interest, rent or a commuted pension paid to a resident withholdee ... ten percent'. -/

namespace TzGlobal
open TaxKernel TaxKernel.Global

/-! Mainland resident individual dividends, 2025 and 2026.
ITA Cap.332 R.E.2023 First Schedule para.4(b)(i)(aa): "of a corporation
listed on the Dar es Salaam Stock Exchange ... five percent";
(bb): "of any other corporation - ten percent". Sections 105 and 111
give withholding and final-payment treatment. This branch uses the typed
record's domestic source, listed issuer and DSE exchange; the section54(2)
alternative and non-resident cases are outside the added branch. Other
records retain the existing rule. MF's synthetic household-dividend record
has no issuer-listing facts and retains its existing ordinary rate.
FA2024 s.46, FA2025 s.60 and FA2026 s.27 leave these two rates unchanged.
Held official The_Income_Tax_Act.pdf, Cap.332 R.E.2023, TRA
https://www.tra.go.tz/resource-center/8, SHA256
a128d3293c3d9c5c019a36d1b3a0d2d1c30d4c79b524eeee6818af5ee3560516.
-/
def divWht : Family :=
  let ordinary := R4.finalWhtFamily .dividend "Final withholding tax on dividends to resident individuals (10 %)" 1000 "Income Tax Act Cap. 332 s. 54, 82, 86 (final withholding payments for resident individuals), First Schedule para 4 (held The_Income_Tax_Act.txt) [text version: ITA Cap. 332 R.E. 2023 (as amended to Act 7 of 2023); Finance Act 2024 s. 46 (b) and Finance Act 2025 s. 60 (e) (in force 1 July 2025) amend para 4 (b) (iii) (resident sports royalties) and para 4 (c) (i)-(ii), (v) (resident service fees and insurance premiums 5 -> 10 %, gaming commissions): para 4 (b) (i) (bb) and (ii) are unchanged in 2025, no split]"
  { ordinary with run := fun es g rs =>
      g.incomes.zipIdx.flatMap fun (x, i) =>
        let raw := ((arrField g.raw "incomes")[i]?).getD Lean.Json.null
        let event := s!"income {i + 1} ({x.kind.name})"
        if g.entity == .household && (g.year == 2025 || g.year == 2026)
            && x.kind == .dividend && !x.foreign && x.amount > 0
            && x.person < g.household.adults.length
            && boolField g.raw "taxResident" true && boolField g.household.raw "taxResident" true
            && strField g.raw "region" != "zanzibar" && strField g.household.raw "region" != "zanzibar"
            && strField raw "sourceCountry" == "TZ"
            && boolField raw "listed" false && strField raw "exchange" == "DSE" then
          [charge .pit "Final withholding tax on DSE-listed corporation dividends (5 %)" x.amount id
            (fun n => divR .down (500 * pos n) BP) -- First Schedule4(b)(i)(aa): "five percent", both years.
            (event := event)
            (statute := "ITA Cap.332 ss.105,111; First Schedule4(b)(i)(aa), DSE-listed issuer five percent; unchanged FA2024s46/FA2025s60/FA2026s27")]
        else
          (ordinary.run es { g with incomes := [x] } rs).map fun c => { c with event := event } }

def divWhtT : CanonGlobal := { id := "h", household := { id := "h" }, incomes := [{ kind := .dividend, amount := 1000000 }] }
#guard ((divWht.run [] divWhtT []).map (·.due)) == [100000]

def intWht : Family :=
  R4.finalWhtFamily .interest "Final withholding tax on interest to resident individuals (10 %)" 1000 "Income Tax Act Cap. 332 s. 82, 86, First Schedule para 4 [text version: ITA Cap. 332 R.E. 2023 (as amended to Act 7 of 2023); Finance Act 2024 s. 46 (b) and Finance Act 2025 s. 60 (e) (in force 1 July 2025) amend para 4 (b) (iii) (resident sports royalties) and para 4 (c) (i)-(ii), (v) (resident service fees and insurance premiums 5 -> 10 %, gaming commissions): para 4 (b) (i) (bb) and (ii) are unchanged in 2025, no split]"

def intWhtT : CanonGlobal := { id := "h", household := { id := "h" }, incomes := [{ kind := .interest, amount := 1000000 }] }
#guard ((intWht.run [] intWhtT []).map (·.due)) == [100000]

def capitalNotes (g : CanonGlobal) : List String :=
  []

end TzGlobal
