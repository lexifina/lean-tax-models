import MtGlobal.Corporate
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Malta 2026: Employer Childcare Fee Deduction Cap — ITA (Cap. 123) art. 14 (1) (n)

Worker: 4 Neon (job mfx58). Tax year: 2026 (Year of Assessment 2027). Sub-national level: National (Malta).

## Official Statutory Sources (2026 Law)
1. **Income Tax Act (Cap. 123), English consolidated text** (amended through Act III of 2026, applicable to income year
   2026 / YA 2027):
   - URL: `https://legislation.mt/eli/cap/123/eng/pdf`
   - Held copy: `global/europe/mt/law/cap123.pdf`
     (PDF sha256 `9bd748c7dcf0921bee803642a21b54631cc022120c81cdebf21cf30fd2483aeb`;
      text sha256 `454468fd207d43da714f71aa7f67c429e86ae0913943b1c1e3c2f814081f78c5`)
   - Art. 14 (1) chapeau:
     > "For the purpose of ascertaining the total income of any person there shall be deducted all outgoings and expenses
     > incurred by such person during the year preceding the year of assessment to the extent to which such outgoings
     > and expenses were wholly and exclusively incurred in the production of the income, including -"
   - Art. 14 (1) (n):
     > "(n) any sum proven to the satisfaction of the Commissioner to have been paid by an employer to a licensed or
     > registered childcare centre as fees in respect of childcare services for the children of his employees, up to a
     > maximum of nine hundred and thirty-five Euro (€935) per child;"
   - Art. 56 (6) (a):
     > "The tax shall be charged at the rate of thirty-five cents (0.35) on every euro of the chargeable income of every -
     > (a) company"
2. **Att dwar it-Taxxa fuq l-Income (Kap. 123), Maltese consolidated text** (amended through Act III of 2026, applicable
   to income year 2026 / YA 2027):
   - URL: `https://legislation.mt/eli/cap/123/mlt/pdf` (fetched 2026-12-04T13:36Z;
     text sha256 `b228cbe26853da78e085b13084a41c97797a139beb888071e31afddbe1955fe3`)
   - Art. 14 (1) (n):
     > "(n) kull somma li dwarha tinġieb prova għas-sodisfazzjon tal-Kummissarju li tkun intnefqet minn min iħaddem lil
     > ċentru liċenzjat jew reġistrat ta’ childcare rigward miżati mħallsa għal servizzi ta’ childcare għat-tfal
     > tal-impjegati tiegħu, sa massimu ta’ disa’ mija u ħamsa u tletin euro (€935);"
   - Note on bilingual text divergence: both consolidated texts state €935 (fixed statutory amount, not indexed; neither
     text states €934). The Maltese text omits "per child" ("għal kull wild", which is present in art. 14Ċ immediately
     below), capping the employer's deduction at **€935 in aggregate** across all employees' children, whereas the
     English text states **€935 per child**.
3. **Constitution of Malta, art. 74** (official consolidated text):
   - URL: `https://legislation.mt/eli/const/eng/pdf` (fetched 2026-12-04T13:36Z;
     text sha256 `4d7b87c7e15f1fd0ec7ce942e0cff0a4a76fd0d4c0108756d644e24d6741eb52`)
   - Art. 74:
     > "74. Save as otherwise provided by Parliament, every law shall be enacted in both the Maltese and English
     > languages and, if there is any conflict between the Maltese and the English texts of any law, the Maltese text
     > shall prevail."
4. **Act III of 2026 (Budget Measures Implementation Act, 2026)**:
   - Held copy: `global/europe/mt/law/act_iii_2026.pdf`
     (text sha256 `c22109a315d093aa344702228a66fe30626fc0cdcd4ed38b98f364571c764b88`)
   - Art. 16 amended art. 14 (1) by adding paragraph (ha) only; art. 14 (1) (n) is unamended for 2026.

## Statutory Conditions Mapping
- Taxpayer is an employer (corporate entity, `entity == "company"`): **modelled** (unincorporated employers under PIT
  are outside the `1200` corporate income tax family: **not modelled** here).
- Incurred during the basis year preceding the year of assessment (2026 / YA 2027): **modelled**.
- Wholly and exclusively incurred in the production of income (art. 14 (1) chapeau): **input flag**
  (`whollyAndExclusively`, default `true`).
- Proven to the satisfaction of the Commissioner (`tinġieb prova għas-sodisfazzjon tal-Kummissarju`): **input flag**
  (`proven`, default `true`).
- Paid to a licensed or registered childcare centre (`lil ċentru liċenzjat jew reġistrat ta’ childcare`): **input flag**
  (`licensed`, default `true`).
- Services for the children of his employees (`għat-tfal tal-impjegati tiegħu`): **input flag**
  (`forEmployeesChildren`, default `true`), and `children > 0`.
- Cap of €935:
  - Maltese text (prevailing under Constitution art. 74, default): **€935 aggregate per employer** (**modelled**).
  - English text (selectable via `textVersion: "english"`): **€935 per child** (**modelled**).
- Accounting treatment: **input flag** (`alreadyDeductedInProfit`, default `true`). When `true`, `company.profit` is
  net of childcare expenses already recorded in the accounts, so the non-deductible excess (`paid - deductible`) is
  added to `company.addBacks`. When `false`, `company.profit` is before deducting childcare expenses, so the qualifying
  `deductible` amount is added to `company.exemptIncome` (reducing `beforeLosses` without distorting EBITDA).
- Interaction with administrative concessions / Free Childcare Scheme: **not modelled** (not in art. 14 (1) (n)).

## Input Keys (under `company`)
- `employerChildcareFees` (optional array of objects, one entry per child):
  - `amount` (Int, EUR paid in 2026)
  - `licensed` (Bool, default `true`)
  - `proven` (Bool, default `true`)
  - `forEmployeesChildren` (Bool, default `true`)
  - `whollyAndExclusively` (Bool, default `true`)
  - `alreadyDeductedInProfit` (Bool, default `true`)
- `employerChildcare` (optional aggregate object):
  - `totalPaid` (Int, total EUR paid in 2026; if omitted, computed as `feesPerChild * children`)
  - `feesPerChild` (Int, optional EUR per child when `totalPaid` is omitted)
  - `children` (Int, number of employees' children; defaults to `1` if omitted and `totalPaid > 0`, respects explicit `0`)
  - `licensed`, `proven`, `forEmployeesChildren`, `whollyAndExclusively`, `alreadyDeductedInProfit` (Bool, default `true`)
  - `textVersion` (String, optional: `"maltese"` (default, prevailing per Const. art. 74) | `"english"`)
- `childcareTextVersion` (optional String under `company`: `"maltese"` (default) | `"english"`)
- `childcareCapMode` (optional String under `company`: `"aggregate"` | `"per_child"` | `"perChild"`)
- Absent all childcare keys: every corporate line is unchanged (`MtGlobal.Corporate.citStatute`, zero adjustment).
-/

namespace MtGlobal.Y2026.Req58Childcare14n
open TaxKernel TaxKernel.Global

/-- Statutory cap in EUR under Income Tax Act (Cap. 123) art. 14 (1) (n) (both Maltese and English texts). -/
def capEur : Int := 935

/-- Language text applied for the art. 14 (1) (n) cap.
    Under Constitution of Malta art. 74, the Maltese text prevails in case of conflict. -/
inductive TextVersion where
  /-- Maltese text: `sa massimu ta’ disa’ mija u ħamsa u tletin euro (€935)` — €935 aggregate cap per employer. -/
  | maltese
  /-- English text: `up to a maximum of nine hundred and thirty-five Euro (€935) per child` — €935 per child. -/
  | english
  deriving Repr, BEq, DecidableEq

/-- Normalized employer childcare expenditure record. -/
structure ChildcareItem where
  amount : Int
  children : Int
  qualifying : Bool
  alreadyDeducted : Bool
  deriving Repr, BEq

/-- Computed result of applying ITA Cap. 123 art. 14 (1) (n). -/
structure ChildcareResult where
  hasInput : Bool
  textVersion : TextVersion
  totalPaid : Int
  deductible : Int
  addBack : Int
  extraDeduction : Int
  deriving Repr, BEq

def companyJson (g : CanonGlobal) : Lean.Json :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with
  | .ok j => j
  | .error _ => Lean.Json.mkObj []

def parseTextVersion (s : String) : Option TextVersion :=
  match s.toLower with
  | "english" | "eng" | "en" | "per_child" | "perchild" | "per-child" => some .english
  | "maltese" | "mlt" | "mt" | "aggregate" | "agg" => some .maltese
  | _ => none

def resolveTextVersion (co : Lean.Json) : TextVersion :=
  let fromAgg : Option TextVersion :=
    match co.getObjVal? TaxKernel.K.«employerChildcare».name with
    | .ok j => parseTextVersion (TaxKernel.K.«textVersion».str j)
    | .error _ => none
  match fromAgg with
  | some tv => tv
  | none =>
    match parseTextVersion (TaxKernel.K.«childcareTextVersion».str co) with
    | some tv => tv
    | none =>
      match parseTextVersion (TaxKernel.K.«childcareCapMode».str co) with
      | some tv => tv
      | none => .maltese

def parseQualifying (j : Lean.Json) : Bool :=
  TaxKernel.K.«licensed».bool j true
  && TaxKernel.K.«proven».bool j true
  && TaxKernel.K.«forEmployeesChildren».bool j true
  && TaxKernel.K.«whollyAndExclusively».bool j true

def parseFeeEntry (j : Lean.Json) : ChildcareItem :=
  { amount := pos (TaxKernel.K.«amount».int j),
    children := 1,
    qualifying := parseQualifying j,
    alreadyDeducted := TaxKernel.K.«alreadyDeductedInProfit».bool j true }

def parseAggregate (co : Lean.Json) : Option ChildcareItem :=
  match co.getObjVal? TaxKernel.K.«employerChildcare».name with
  | .ok j =>
    let hasChildrenKey := match j.getObjVal? TaxKernel.K.«children».name with | .ok _ => true | .error _ => false
    let rawTotal := pos (TaxKernel.K.«totalPaid».int j)
    let rawPerChild := pos (TaxKernel.K.«feesPerChild».int j)
    let rawChildren := pos (TaxKernel.K.«children@count».int j)
    let children := if hasChildrenKey then rawChildren else (if rawTotal > 0 || rawPerChild > 0 then 1 else 0)
    let amount := if rawTotal > 0 then rawTotal else rawPerChild * children
    if amount > 0 then
      some {
        amount := amount,
        children := children,
        qualifying := parseQualifying j,
        alreadyDeducted := TaxKernel.K.«alreadyDeductedInProfit».bool j true }
    else none
  | .error _ => none

def parseItems (co : Lean.Json) : List ChildcareItem :=
  let listItems := (TaxKernel.K.«employerChildcareFees».arr co).toList.map parseFeeEntry
  match parseAggregate co with
  | some agg => listItems ++ [agg]
  | none => listItems

/-- Evaluate art. 14 (1) (n) cap across normalized items under the chosen text version. -/
def evalItems (tv : TextVersion) (items : List ChildcareItem) : ChildcareResult :=
  if items.isEmpty then
    { hasInput := false, textVersion := tv, totalPaid := 0, deductible := 0, addBack := 0, extraDeduction := 0 }
  else
    match tv with
    | .maltese =>
      let (remCap, totPaid, totDed, totAdd, totExtra) :=
        items.foldl (fun (rem, tp, td, ta, te) it =>
          let p := pos it.amount
          let d := if it.qualifying && pos it.children > 0 then min p rem else 0
          let rem' := rem - d
          let ta' := if it.alreadyDeducted then ta + (p - d) else ta
          let te' := if it.alreadyDeducted then te else te + d
          (rem', tp + p, td + d, ta', te')) (capEur, 0, 0, 0, 0)
      let _ := remCap
      { hasInput := true, textVersion := .maltese,
        totalPaid := totPaid, deductible := totDed, addBack := totAdd, extraDeduction := totExtra }
    | .english =>
      let (totPaid, totDed, totAdd, totExtra) :=
        items.foldl (fun (tp, td, ta, te) it =>
          let p := pos it.amount
          let itemCap := capEur * pos it.children
          let d := if it.qualifying then min p itemCap else 0
          let ta' := if it.alreadyDeducted then ta + (p - d) else ta
          let te' := if it.alreadyDeducted then te else te + d
          (tp + p, td + d, ta', te')) (0, 0, 0, 0)
      { hasInput := true, textVersion := .english,
        totalPaid := totPaid, deductible := totDed, addBack := totAdd, extraDeduction := totExtra }

def evaluate (g : CanonGlobal) : ChildcareResult :=
  if g.entity != .company then
    { hasInput := false, textVersion := .maltese, totalPaid := 0, deductible := 0, addBack := 0, extraDeduction := 0 }
  else
    let co := companyJson g
    evalItems (resolveTextVersion co) (parseItems co)

def statute (r : ChildcareResult) : String :=
  if !r.hasInput then MtGlobal.Corporate.citStatute
  else
    let modeNote := match r.textVersion with
      | .maltese =>
        "Maltese text (prevailing under Constitution art. 74): €935 aggregate employer cap (omits 'per child' present in English text)"
      | .english =>
        "English text: €935 per child cap (note: Maltese text omits 'per child' and prevails under Constitution art. 74)"
    MtGlobal.Corporate.citStatute
      ++ s!"; ITA (Cap. 123) art. 14 (1) (n) [{modeNote}]: paid {r.totalPaid}, deductible {r.deductible}, addBack {r.addBack}, extraDeduction {r.extraDeduction}"

def applyToCompany (co : Company) (r : ChildcareResult) : Company :=
  if !r.hasInput || (r.addBack == 0 && r.extraDeduction == 0) then co
  else { co with
    addBacks := co.addBacks + r.addBack,
    exemptIncome := co.exemptIncome + r.extraDeduction }

/-- Corporate income tax (1200) family for Malta 2026 incorporating ITA (Cap. 123) art. 14 (1) (n). -/
def family : Family :=
  { name := "1200 Income tax (companies)", covers := [.cit],
    run := fun _ g _ =>
      if g.entity != .company then []
      else
        let r := evaluate g
        let co := applyToCompany g.company r
        [MtGlobal.Corporate.cit.citCharge co (statute r)] }

/-! ## Unit Proofs (`#guard`) -/

private def mkItem (amt : Int) (ch : Int := 1) (qual : Bool := true) (dedInProf : Bool := true) : ChildcareItem :=
  { amount := amt, children := ch, qualifying := qual, alreadyDeducted := dedInProf }

-- 1. Empty inputs leave tax completely unchanged
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (evalItems .maltese []).hasInput == false
#guard (evalItems .maltese []).addBack == 0

-- 2. Single child at exact cap (€935): zero add-back under both texts
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (evalItems .maltese [mkItem 935]).deductible == 935
#guard (evalItems .maltese [mkItem 935]).addBack == 0
#guard (evalItems .english [mkItem 935]).deductible == 935
#guard (evalItems .english [mkItem 935]).addBack == 0

-- 3. Single child above cap (€1,200): €265 add-back under both texts
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (evalItems .maltese [mkItem 1200]).addBack == 265
#guard (evalItems .english [mkItem 1200]).addBack == 265

-- 4. Bilingual divergence: 10 children × €935 = €9,350
--    Maltese (prevailing, Const. art. 74): €935 deductible, €8,415 add-back -> CIT on €100k = €37,945 (+€2,945)
--    English: €9,350 deductible, €0 add-back -> CIT on €100k = €35,000
private def tenChildren : List ChildcareItem := List.replicate 10 (mkItem 935)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (evalItems .maltese tenChildren).deductible == 935
#guard (evalItems .maltese tenChildren).addBack == 8415
#guard (evalItems .english tenChildren).deductible == 9350
#guard (evalItems .english tenChildren).addBack == 0
#guard MtGlobal.Corporate.cit.citTax (applyToCompany { profit := 100000, turnover := 500000 } (evalItems .maltese tenChildren)) == 37945
#guard MtGlobal.Corporate.cit.citTax (applyToCompany { profit := 100000, turnover := 500000 } (evalItems .english tenChildren)) == 35000

-- 5. Aggregate input: 10 children, €10,000 paid
--    Maltese: €935 deductible, €9,065 add-back; English: €9,350 deductible, €650 add-back
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (evalItems .maltese [mkItem 10000 10]).addBack == 9065
#guard (evalItems .english [mkItem 10000 10]).addBack == 650

-- 6. Two children × €600 = €1,200: Maltese caps aggregate at €935 (addBack 265), English allows full €1,200 (addBack 0)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (evalItems .maltese [mkItem 600, mkItem 600]).addBack == 265
#guard (evalItems .english [mkItem 600, mkItem 600]).addBack == 0

-- 7. Non-qualifying entry (unlicensed / unproven / non-employee child) is fully disallowed and does not consume €935 cap
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (evalItems .maltese [mkItem 500 1 false]).addBack == 500
#guard (evalItems .maltese [mkItem 500 1 false, mkItem 935 1 true]).deductible == 935
#guard (evalItems .maltese [mkItem 500 1 false, mkItem 935 1 true]).addBack == 500

-- 8. Gross profit before childcare expense (`alreadyDeductedInProfit = false`): deductible reduces taxable profit
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (evalItems .maltese [mkItem 9350 10 true false]).extraDeduction == 935
#guard (evalItems .maltese [mkItem 9350 10 true false]).addBack == 0
#guard (evalItems .english [mkItem 9350 10 true false]).extraDeduction == 9350
#guard MtGlobal.Corporate.cit.citTax (applyToCompany { profit := 100000, turnover := 500000 } (evalItems .maltese [mkItem 9350 10 true false])) == 34672
#guard MtGlobal.Corporate.cit.citTax (applyToCompany { profit := 100000, turnover := 500000 } (evalItems .english [mkItem 9350 10 true false])) == 31727

-- 9. Loss-making company: add-back reduces loss without triggering positive CIT while taxable profit <= 0
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard MtGlobal.Corporate.cit.citTax (applyToCompany { profit := -50000, turnover := 500000 } (evalItems .maltese tenChildren)) == 0

-- 10. Explicit 0 children: non-qualifying under both texts
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (evalItems .maltese [mkItem 1000 0 true]).deductible == 0
#guard (evalItems .maltese [mkItem 1000 0 true]).addBack == 1000
#guard (evalItems .english [mkItem 1000 0 true]).deductible == 0
#guard (evalItems .english [mkItem 1000 0 true]).addBack == 1000

end MtGlobal.Y2026.Req58Childcare14n
