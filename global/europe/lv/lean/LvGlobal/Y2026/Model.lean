import LvGlobal.Model
import TaxKernel.Global2
import LvGlobal.Y2026.PitLine
import LvGlobal.Y2026.Consumption
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Latvia: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/lv.json`. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/lv_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT | changed (NTM 550, A) | Y2026/PitLine.lean, Y2026/Pit/ |
| PVN | unchanged (A); food 12 % from 1.7.2026 not separated | Y2026/Consumption.lean |
| excise | changed, dated 1.1 / 1.3.2026 (A) | Y2026/Consumption.lean |
| UIN | unchanged (B) | |
| others | unknown | |
-/

namespace LvGlobal.Y2026
open TaxKernel TaxKernel.Global

/-- UIN 4.² panta pirmā daļa: the elected subtotal of calculated dividends included in
`dividendsPaid`, before personal withholding; all members must be individuals in those periods. -/
def electedDividends (g : CanonGlobal) : Int :=
  let amount := (do
    let company ← g.raw.getObjVal? TaxKernel.K.«company».name
    let subtotal ← company.getObjVal? TaxKernel.K.«lvArt42ElectedDividends».name
    subtotal.getInt?).toOption.getD 0
  if g.company.flags.contains "lvArt42AllMembersIndividuals" && 0 < amount && amount ≤ g.company.dividendsPaid then amount else 0

/-- UIN likums 4.² panta otrā daļa: dala ar koeficientu 0,85 (85/100). -/
def distributionCoeffPct : Int := 85

/-- UIN likums 3. panta piektā daļa: alternatīvā nodokļa likme ir 15 procenti. -/
def alternativeRatePct : Int := 15

def distributionFamily : Family :=
  { name := "1200 UIN (sadalītā peļņa)", covers := [.cit], run := fun _ g _ =>
      if g.entity != .company || g.company.dividendsPaid ≤ 0 then [] else
      let elected := electedDividends g
      let ordinary := g.company.dividendsPaid - elected
      (if ordinary > 0 then [LvGlobal.Corporate.ordinaryDistributionCharge ordinary] else []) ++
      (if elected > 0 then [charge .cit "Uzņēmumu ienākuma nodoklis (4.² pants)" elected
        (fun paid => divR .down (paid * 100) distributionCoeffPct) (fun base => divR .down (base * alternativeRatePct) 100)
        (statute := "UIN likums 3. panta piektā daļa: alternatīvā nodokļa likme ir 15 procenti; 4.² panta otrā daļa: dala ar koeficientu 0,85")]
       else []) }

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 UIN (sadalītā peļņa)" =>
    .replace [distributionFamily]
  | "5111 PVN, 5121 akcīzes nodoklis" => .replace LvGlobal.Y2026.Consumption.families
  | "1200 Uzņēmumu ienākuma nodoklis, ko ietur no nerezidentiem (pass 8)" =>
    .same "UIN likums 5. pants last amended by the law of 07.12.2023 (in force 1. 1. 2024); the law of 03.12.2025 (in force 1. 1. 2026) does not touch it (likumi.lv; errata reviewer L2 lv 6, A)"
  | "4100 Nekustamā īpašuma nodoklis (local rate input, framework pass)" =>
    .same "NĪN likums 3. pants frame (0,2-3 % set by the municipality) unchanged, latest version 10.04.2024 (likumi.lv; errata reviewer L2 lv 12, A); 3. panta (12) special value for rural land over 3 ha applies to tax years up to 2025 only (not modelled)"
  | "1100 Iedzīvotāju ienākuma nodoklis no kapitāla pieauguma" => .same LvGlobal.Capital.securitiesStatute
  | "1200 Iedzīvotāju ienākuma nodoklis, ko ietur no nerezidentiem (pass 9)" =>
    .same "IIN likums 3. panta 3. daļa, 9. panta 1. daļa, 15. panta 2., 5., 8. daļa read in the likumi.lv versions of 2025-07-01 and 2026-11-22 (reviewer R1, A): the rules applied here unchanged; new 15. panta 5.1 daļa (law of 03.12.2025, from 1. 1. 2026): 6 % on dividends of a company that chose UIN 4.2, not applied (no input)"
  | "2200/3000 employer contributions" =>
    .replace LvGlobal.Social.families -- MK Nr. 656, 2. punkts (2026): “ir 780 euro”; VSAOI 20⁴
  | "4400 Valsts nodeva (zemesgrāmata)" => .same LvGlobal.Property.registrationStatute
  | "5200 Transportlīdzekļa ekspluatācijas nodoklis (reviewer F2)" => .same "TEDB 1102 version of 1.1.2026: the same EUR amounts (text reworded only) (reviewer R22, B) (reviewer F2)"
  | _ => .unknown

/-- UIN 4.² concerns the payer; its election does not identify an individual recipient. -/
def opt42 (g : CanonGlobal) : List String :=
  if g.entity == .company && g.company.dividendsPaid > 0 then
    if electedDividends g > 0 then
      ["UIN 4.²: payer election applied to the stated subtotal; individual dividend tax under IIN 15. panta 5.¹ daļa is not attributed to an individual by this company line"]
    else ["UIN 4.²: no qualifying elected subtotal established; ordinary distribution tax applies. lvArt42ElectedDividends must be within dividendsPaid and lvArt42AllMembersIndividuals must cover those periods"]
  else []

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "IIN likums: 2026 monthly non-taxable minimum 550 euro (pārejas noteikumi 197. punkts), progressive rates 25,5 / 33 % (15. panta otrā daļa), dependant allowance (13. panta 1.2 daļa); ordinary employee VSAOI ceiling and rate, family benefit amounts and employee solidarity treatment verified for 2026; special insurance classes, claimant-specific family benefit and rounding are not fully modelled",
    families := familyYear,
    absent := [{ oecd := .other, why := "TEDB lists the same other direct and other indirect taxes on 2026-07-01 as on 2025-07-01 (none added or removed; taxIds 4447, 4542, 6825, 406, 412, 416, 789, 1081, 1102), so the 2025 heading-6000 ... (builder B13)" }, { oecd := .wealth, why := "likums 'Par nodokļiem un nodevām' 8. pants (closed list of 16 state taxes) with 2. panta (4) and 3. panta (1) (system = state taxes, state and municipal fees, EU taxes): \"obligātus maksājumus, kuri atbilst šā likuma 1.pantā minētajiem terminiem \"nodoklis\" vai \"pašvaldības nodeva\", bet kuri nav paredzēti šajā likumā, ... piemērošana nav pieļaujama\" (likumi.lv 'Par nodokļiem un nodevām' versions 2025-07-01 (workB/fetch/notlevied/lv_nn_20250701.html) and in force 2026-11-22 (lv_nn.html): art. 8 list identical; research reviewer G A, 2026)" },
               { oecd := .estate, why := "likums 'Par nodokļiem un nodevām' 8. pants (closed list of 16 state taxes) with 2. panta (4) and 3. panta (1) (system = state taxes, state and municipal fees, EU taxes): \"obligātus maksājumus, kuri atbilst šā likuma 1.pantā minētajiem terminiem \"nodoklis\" vai \"pašvaldības nodeva\", bet kuri nav paredzēti šajā likumā, ... piemērošana nav pieļaujama\" (likumi.lv 'Par nodokļiem un nodevām' versions 2025-07-01 (workB/fetch/notlevied/lv_nn_20250701.html) and in force 2026-11-22 (lv_nn.html): art. 8 list identical; research reviewer G A, 2026)" }],
    notes := ["Latvia 2026: kernel 2.10.0 dated model; family statuses in LvGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => LvGlobal.VehicleOperation.notes g ++ LvGlobal.Y2026.Consumption.unsupported args g ++ LvGlobal.Property.unsupported args g ++ LvGlobal.Capital.unsupported args g ++ LvGlobal.Corporate.unsupported args g ++ LvGlobal.Social.minimumScope g ++ opt42 g }

/-- 2026-11-30: likums "Par iedzīvotāju ienākuma nodokli" 9. panta 1. daļas 35. punkts (likumi.lv, redakcija
2025-07-01, `lv/law/iin.txt`; unchanged for 2026): gifts from natural persons are not taxable "a) pilnā apmērā - ja
dāvinātāju ar maksātāju saista laulība vai radniecība līdz trešajai pakāpei", "b) līdz 1425 euro taksācijas gada laikā -
ja dāvinātājs ir šā punkta "a" apakšpunktā neminēta fiziskā persona", c) and d) in full when given for and used on
education or medical costs. So the part of a person's gifts (`transfers`, kind gift, received by `person`) from other
natural persons (relation unrelated) above 1 425 euro in the year is taxable income at the progressive rates (15. panta
2. daļa). Spouse, child, grandchild, parent, sibling and niece/nephew (third degree) are exempt in full; a transfer
with `purpose` education or medical is exempt; otherRelative (degree not stated) is left exempt. -/
def giftExemptPurpose (r : Lean.Json) : Bool := ["education", "medical"].contains (TaxKernel.K.«purpose».str r)

def taxableGift (g : CanonGlobal) (i : Nat) : Int :=
  let raws := (TaxKernel.K.«transfers».arr g.raw).toList
  let vals := (g.transfers.zip raws).filterMap fun (t, r) =>
    if t.kind == .gift && t.person == i && t.relation == .unrelated && !giftExemptPurpose r then some (pos t.value) else none
  pos (isum vals - 1425)

/-- The household the 2026 PIT line sees: each adult's taxable gifts as `lvGiftsTaxable` (read by `LvTax26.lvGift`). -/
def withGifts (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  if g.entity == .company || g.transfers.isEmpty then c else
  let as := (TaxKernel.K.«adults».arr c.raw).toList
  let xs : List Int := as.zipIdx.map fun p => taxableGift g p.2
  if xs.all (· == 0) then c else
  { c with raw := c.raw.setObjVal! TaxKernel.K.«adults».name (Lean.Json.arr (as.zipIdx.map fun (a, i) =>
      let x : Int := xs.getD i 0
      if x == 0 then a else a.setObjVal! TaxKernel.K.«lvGiftsTaxable».name (Lean.toJson x)).toArray) }

def model : GlobalModel :=
  let m := LvGlobal.model.forYear plan
  { m with route := fun g => withGifts g (m.route g) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (LvGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

end LvGlobal.Y2026

namespace LvGlobal
open TaxKernel TaxKernel.Global

/-- Latvia with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem dated_base : dated.base = model := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]

end LvGlobal
