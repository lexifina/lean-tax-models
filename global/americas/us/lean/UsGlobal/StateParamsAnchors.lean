import UsGlobal.StateParams26
import UsGlobal.TableAnchorsWi
import UsGlobal.TableAnchorsCt

/-!
# State parameter tables against the statutes that define them

Alabama's standard deduction (`pAL.stdTable`): Ala. Code § 40-18-15(b)(4) ("For tax years beginning after December 31,
2021"), as printed in 2026 Regular Session HB 527 Enrolled, law/al_hb527_2026rs_enrolled.pdf (sha256
66f49e9885f92fe434565f6abc9693794d0a3ecc17a87341612f52605e3ac04b), p. 12: single $3,000 for AGI "less than" $25,500,
"reduced further by twenty-five dollars ($25) for each five hundred dollars ($500) of adjusted gross income in excess of"
$25,500, not less than $2,500; MFJ $8,500, $175 per $500, not less than $5,000; head of family $5,200, $135 per $500, not
less than $2,500; MFS $4,250 for AGI less than $12,750, $88 per $250, not less than $2,500.
-/

namespace UsGlobal.StateParamsAnchors
open UsGlobal.StateParams26

/-- § 40-18-15(b)(4) as the table applies it: the base below the threshold; from the threshold itself each started
`width` of AGI takes one `step` off (the reading of the Department of Revenue's chart; the literal "for each $500 ... in
excess" counts complete steps, one step less on each band: a reading question, not changed here). -/
def alStd (base step width thr floor x : Int) : Int :=
  if x < thr then base else max floor (base - step * ((x - thr) / width + 1))

/-- (single, MFJ, head of family, MFS) at AGI `x`. -/
def alRow (x : Int) : Int × Int × Int × Int :=
  (alStd 3000 25 500 25500 2500 x, alStd 8500 175 500 25500 5000 x, alStd 5200 135 500 25500 2500 x,
   alStd 4250 88 250 12750 2500 x)

/-- The engine reads row `(hi, s, j, h, m)` for AGI in `[previous hi, hi)`; each band is checked at both ends (the
formula never rises with AGI, so equal ends mean the whole band). -/
def bandsOk : Int → List (Int × Int × Int × Int × Int) → Bool
  | _, [] => true
  | lo, (hi, s, j, h, m) :: rest => alRow lo == (s, j, h, m) && alRow (hi - 1) == (s, j, h, m) && bandsOk hi rest

-- source: Ala. Code § 40-18-15(b)(4), text of 2026RS HB 527 Enrolled (law/al_hb527_2026rs_enrolled.pdf)
-- provenance: statute (official table vs the statutory formula, Ala. Code § 40-18-15(b)(4))
/-- Every band of the 41-row Alabama standard-deduction table, for all four filing statuses, from AGI 0 to the last
row, is § 40-18-15(b)(4), and the flat amounts below the table are its bases. -/
theorem pAL_stdTable_from_formula :
    bandsOk 0 pAL.stdTable = true ∧ pAL.stdTable.length = 41 ∧
    (pAL.stdSingle, pAL.stdMfj, pAL.stdHoh, pAL.stdMfs) = (3000, 8500, 5200, 4250) := by
  decide +kernel

-- provenance: statute (expected table parsed from the official source law/wi_2026_form1_instructions.pdf (Wisconsin 2026 Form 1 instructions, "2026 Standard Deduction Table", Wis. Stat. 71.05(22)), sha256 ddb2e5b03180967c308e1d46d2f477ae28762ee41355567784746a788f85c3c5; parser the build tools)
/-- Wisconsin's standard deduction table (`pWI.stdTable`, 295 rows x 4 filing statuses) is the Department of Revenue's
2026 table, row for row. -/
theorem pWI_stdTable_matches_source : pWI.stdTable = UsTableAnchors.expectedWiStd2026 := by decide +kernel

/-- An official Connecticut table for one filing status: the amount of the row with `more than < x ≤ less than or equal
to`, 0 outside the table. -/
def ctOff (rows : List (Int × Int × Int)) (x : Int) : Int :=
  match rows.find? (fun r => decide (r.1 < x) && decide (x ≤ r.2.1)) with
  | some r => r.2.2
  | none => 0

/-- The engine's reading of a merged table (`StateEngine26`, `pick`): the first row with `x ≤ bound`; columns single,
MFJ, HOH, MFS. -/
def ctModel (rows : List (Int × Int × Int × Int × Int)) (st : Nat) (x : Int) : Int :=
  match rows.find? (fun r => decide (x ≤ r.1)) with
  | some r => [r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2].getD st 0
  | none => 0

/-- Both are step functions, constant between consecutive bounds of either; they agree everywhere iff they agree at
every bound and one above it (below 10^12, the "and up" bound). -/
def ctAgree (rows : List (Int × Int × Int × Int × Int)) (offs : List (List (Int × Int × Int))) : Bool :=
  let pts := (rows.map (·.1)).flatMap (fun h => [h, h + 1]) ++
    offs.flatMap (fun o => o.flatMap (fun r => [r.1, r.1 + 1, r.2.1, r.2.1 + 1]))
  pts.all fun x => decide (1000000000000 ≤ x) ||
    (List.range 4).all fun st => ctModel rows st x == ctOff (offs.getD st []) x

-- provenance: statute (expected table parsed from the official source law/ct_1040es_2026_rev0126.pdf (Form CT-1040ES Rev. 01/26, Tables C, D, E; Conn. Gen. Stat. §§ 12-700(a), 12-703), sha256 9acc155236a24c9bce3ab62d6604036c16d60bb425c37778814d770f34765068; parser the build tools)
/-- Connecticut's 2% phase-out add-back (Table C), tax recapture (Table D) and personal tax credit decimals (Table E), as
the model merges them across filing statuses (`pCT.addTables`, `pCT.pctTaxTable`), give for every Connecticut AGI and
every filing status the amount the Department of Revenue Services' 2026 tables give. -/
theorem pCT_tables_match_source :
    pCT.addTables.length = 2 ∧
    ctAgree (pCT.addTables.getD 0 []) [UsTableAnchors.ctC_single, UsTableAnchors.ctC_mfj, UsTableAnchors.ctC_hoh,
      UsTableAnchors.ctC_mfs] = true ∧
    ctAgree (pCT.addTables.getD 1 []) [UsTableAnchors.ctD_single, UsTableAnchors.ctD_mfj, UsTableAnchors.ctD_hoh,
      UsTableAnchors.ctD_mfs] = true ∧
    ctAgree pCT.pctTaxTable [UsTableAnchors.ctE_single, UsTableAnchors.ctE_mfj, UsTableAnchors.ctE_hoh,
      UsTableAnchors.ctE_mfs] = true := by
  decide +kernel

end UsGlobal.StateParamsAnchors
