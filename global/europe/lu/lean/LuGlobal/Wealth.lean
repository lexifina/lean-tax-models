import LuGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# LU 2025: Wealth family not reached (grade C)

* 4300 Inheritance and gift tax (Loi du 27 décembre 1817 (droits de succession)): tried not read in the P6 pass; would unlock: the act's 2025 classes, allowances and tariff (or a provision showing the tax is not levied)
* 4200 Net wealth tax (Loi du 16 octobre 1934 (impôt sur la fortune des collectivités 0,5 %)): tried not read in the P6 pass; would unlock: the act's 2025 rates and allowances (or a provision showing no wealth tax is levied)

* **4200 not levied (cited, pass 6, grade B)**: PwC Worldwide Tax Summaries, Luxembourg, Individual - Other taxes, accessed 2025-06-24 (an archived copy; `law/pwc_indother_wb2025.txt`): wealth tax on individuals: abolished from 1.1.2006 (the companies' impôt sur la fortune is outside this household entry) (PwC WWTS Individual - Other taxes, 2025-06-24 (an archived copy))
-/

namespace LuGlobal.Wealth
open TaxKernel TaxKernel.Global

/- Loi13juin1984 arts9,10(2e), Loi1aout2001 art25 (8bis), as read in the official Journal.
https://legilux.public.lu/eli/etat/leg/loi/1984/06/13/n1/jo
https://legilux.public.lu/eli/etat/leg/loi/2001/08/01/n16/jo
Ordinary net resident estate with one unrelated beneficiary; no foreign assets, ownership division or prior gifts. -/
def successionSteps25 : List (Int × Int) := [(10000, 1), (20000, 2), (30000, 3), (40000, 4), (50000, 5), (75000, 6), (100000, 7), (150000, 8), (200000, 9), (250000, 12), (380000, 13), (500000, 14), (620000, 15), (750000, 16), (870000, 17), (1000000, 18), (1250000, 19), (1500000, 20), (1750000, 22)]

def successionDue25 (value : Int) : Int :=
  let v := pos value
  let increment := (successionSteps25.filter (fun r => r.1 < v)).foldl (fun acc r => max acc r.2) 0
  let full := v * 15 * (10 + increment) / 1000
  if v ≤ 1250 then 0 else min full ((v - 1250) / 2)

/-- Loi du 13 juin 1984, art. 10(2)(e): for one unrelated inheritance, a bare transfer represents the net
share of the sole beneficiary of an ordinary resident estate. Supplied estate facts must agree with that scope. -/
def successionScope25 (g : CanonGlobal) : Bool :=
  let missing (key : String) := (g.raw.getObjVal? key).toOption.isNone
  (g.year == 2025 || g.year == 2026) && g.entity != .company && g.transfers.length == 1 &&
  (missing "estateRenunciation" || (g.raw.getObjValAs? Bool "estateRenunciation").toOption == some false) &&
  (missing "singleResidentEstate" || (g.raw.getObjValAs? Bool "singleResidentEstate").toOption == some true) &&
  (missing "eventDate" || TaxKernel.K.«eventDate».str g.raw == s!"{g.year}-12-31") &&
  (missing "estateRecipientCount" || (g.raw.getObjValAs? Int "estateRecipientCount").toOption == some 1) &&
  g.transfers.all (fun transfer => transfer.kind == .inheritance && transfer.relation == .unrelated &&
    transfer.prior.isEmpty && transfer.statutoryValue >= 0 &&
    (missing "netEstateValue" || (g.raw.getObjValAs? Int "netEstateValue").toOption == some transfer.statutoryValue))

/-- Loi1817 art.24(2): "Tout ce qui est recueilli ou acquis entre époux" is exempt from both
succession and mutation duties. Explicit spouse inheritances need no estate-value or residence assumption.
AED official consolidated version1September2021, and current exemption page, read26November2026.
The same fixed exemption applies in2025 and2026; partnership duration and gifts are distinct. -/
def spouseOnlyInheritanceScope (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) && !g.transfers.isEmpty &&
  g.transfers.all (fun t => t.kind == .inheritance && t.relation == .spouse)

/- National succession duty, both2025/2026: Loi13juin1984 art10(2)(b),
"entre frères et soeurs, 6%"; Loi31janvier1921 art1 (remplacant Loi7aout1920 art22), "au delà ... ab intestat 15%".
Loi1aout2001 art25/1984art9: whole-share tenths and1250/half-excess limit.
Source/version/hash/conditions: owners/LU/SIBLING_INHERITANCE_APPLIED_SOURCE_20261127.json.
Q12 ordinary-case convention: one sibling transfer is the entire resident net estate;
absent legalShareValue means its full legal share. Supplied legalShareValue takes precedence. -/
def siblingSuccessionDue (value legalShare : Int) : Int :=
  let v := pos value
  let legal := min v (pos legalShare)
  let increment := (successionSteps25.filter (fun r => r.1 < v)).foldl (fun acc r => max acc r.2) 0
  let full := (legal * 6 + (v - legal) * 15) * (10 + increment) / 1000
  if v ≤ 1250 then 0 else min full ((v - 1250) / 2)

/-- Loi du 13 juin 1984 art. 10 (2) c): «entre oncles ou tantes et neveux ou nièces, entre l'adoptant et l'adopté, 9%»
on the legal share; 15 % beyond it; the same whole-share surcharge, 1,250 exemption and half-excess ceiling as
between brothers and sisters. -/
def nephewSuccessionDue (value legalShare : Int) : Int :=
  let v := pos value
  let legal := min v (pos legalShare)
  let increment := (successionSteps25.filter (fun r => r.1 < v)).foldl (fun acc r => max acc r.2) 0
  let full := (legal * 9 + (v - legal) * 15) * (10 + increment) / 1000
  if v ≤ 1250 then 0 else min full ((v - 1250) / 2)

def siblingLegalShare (g : CanonGlobal) (value : Int) : Int :=
  (g.raw.getObjValAs? Int "legalShareValue").toOption.getD value

def siblingSuccessionScope (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) && g.entity != .company && g.transfers.length == 1 &&
  !TaxKernel.K.«estateRenunciation».bool g.raw &&
  (g.raw.getObjValAs? Bool "singleResidentEstate").toOption != some false &&
  ((g.raw.getObjVal? TaxKernel.K.«estateRecipientCount».name).toOption.isNone ||
    (g.raw.getObjValAs? Int "estateRecipientCount").toOption == some 1) &&
  ((g.raw.getObjVal? TaxKernel.K.«eventDate».name).toOption.isNone ||
    (TaxKernel.K.«eventDate».str g.raw).startsWith s!"{g.year}-") &&
  g.transfers.all (fun t => t.kind == .inheritance && (t.relation == .sibling || t.relation == .nieceNephew) && t.prior.isEmpty &&
    t.statutoryValue >= 0 &&
    ((g.raw.getObjVal? TaxKernel.K.«netEstateValue».name).toOption.isNone ||
      (g.raw.getObjValAs? Int "netEstateValue").toOption == some t.statutoryValue) &&
    ((g.raw.getObjVal? TaxKernel.K.«legalShareValue».name).toOption.isNone ||
      ((g.raw.getObjValAs? Int "legalShareValue").toOption.isSome &&
        siblingLegalShare g t.statutoryValue >= 0 && siblingLegalShare g t.statutoryValue <= t.statutoryValue)))

/-- One movable gift under a Luxembourg notarial deed outside a marriage contract or a gift in view
of marriage, with duty payable by the donee; the caller confirms those deed facts. -/
def spouseMovableGiftScope (g : CanonGlobal) : Bool :=
  let facts := (TaxKernel.K.«transfers».arr g.raw).toList.headD Lean.Json.null
  (g.year == 2025 || g.year == 2026) && g.entity != .company &&
  (facts.getObjValAs? Bool "ordinaryLuxembourgNotarialGift").toOption == some true &&
  match transfersX g with
  | [(transfer, extra)] =>
      let notImmovable := match extra.assetKind with
        | some kind => !kind.isRealEstate
        | none => true
      transfer.kind == .gift && transfer.relation == .spouse && transfer.value > 0 &&
        transfer.homeValue == 0 && notImmovable && extra.realPropertyValue.all (· <= 0) &&
        realPropertyPart transfer extra == some 0
  | _ => false

def spouseMovableGiftDue (value : Int) : Int :=
  pos value * 48 / 1000  -- Loi 7 août 1920 art. 37 § VIII(2°): 4%; Loi 13 mai 1964 art. 7(1°): two-tenths, saved by Loi 22 déc. 1987 art. 35.

def successionFamily25 : Family :=
  { name := "4300 Droits de succession (2025)", covers := [.estate],
    run := fun _ g _ => if successionScope25 g then g.transfers.map (fun t =>
      charge .estate "Droits de succession" t.statutoryValue id successionDue25
        (event := "inheritance 1")
        (statute := "Loi13juin1984 arts9,10(2e); Loi1aout2001 art25 (8bis): 15% ordinary rate and whole-share surcharge; single net resident estate"))
      else if siblingSuccessionScope g then g.transfers.map (fun t =>
        charge .estate (if t.relation == .nieceNephew then "Droits de succession: transmission entre oncle ou tante et neveu ou nièce"
            else "Droits de succession: transmission entre frère et soeur") t.statutoryValue id
          (fun v => if t.relation == .nieceNephew then nephewSuccessionDue v (siblingLegalShare g v)
            else siblingSuccessionDue v (siblingLegalShare g v))
          (event := "inheritance 1")
          (statute := "Loi13juin1984 art10(2)(b):6% legal share (brothers and sisters), art10(2)(c):9% (uncles, aunts, nephews, nieces); Loi31janvier1921 art1 (remplacant Loi7aout1920 art22):15% excess; Loi1aout2001 art25:whole-share surcharge; Loi1817 art24(4)/1984art9:1250 exemption and half-excess ceiling; ordinary resident net estate convention"))
      else if spouseMovableGiftScope g then g.transfers.map (fun transfer =>
        charge .estate "Droits d’enregistrement : donation mobilière entre époux" transfer.value id spouseMovableGiftDue
          (event := "gift 1")
          (statute := "Loi7aout1920 art37 §VIII(2°); Loi13mai1964 art7(1°), maintenu par Loi22decembre1987 art35"))
      else if g.year == 2025 || g.year == 2026 then
        (g.transfers.zipIdx.filter (fun (t, _) => t.kind == .inheritance && t.relation == .spouse)).map (fun (t, i) =>
          charge .estate "Droits de succession: transmission entre époux" t.statutoryValue id (fun _ => 0)
            (event := s!"inheritance {i + 1}")
            (statute := "Loi27decembre1817 art.24(2): Tout ce qui est recueilli ou acquis entre époux; exempt from succession and mutation duties, AED coordinated1September2021/current exemption page"))
      else [] }

def families : List Family := [successionFamily25]

def absent : List Absent :=
  [{ oecd := .wealth, why := "wealth tax on individuals: abolished from 1.1.2006 (the companies' impôt sur la fortune is outside this household entry)" }]

def notes : List String := []

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if siblingSuccessionScope g then
    ["4300 sibling inheritance: ordinary resident net estate convention; legalShareValue when supplied, otherwise entire received amount treated as the legal share of a sole sibling; deceased family, domicile, ownership division and valuation facts not computed"]
   else if successionScope25 g then
    ["4300 unrelated inheritance: a single transfer is treated as the net share of the sole beneficiary of an ordinary resident estate when estate details are omitted; domicile, valuation, foreign assets and ownership division are not inferred"]
   else if (!g.transfers.isEmpty || !g.assets.isEmpty) && !(successionScope25 g || spouseOnlyInheritanceScope g || spouseMovableGiftScope g) then
    ["4300 Inheritance and gift tax: not modelled (grade C: recipient relationship, estate scope or gift registration conditions not computed)"]
   else [])


-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard successionDue25 1250 == 0
#guard successionDue25 1300 == 25
#guard successionDue25 20000 == 3300
#guard successionDue25 1000000 == 405000
#guard spouseMovableGiftDue 1000000 == 48000

end LuGlobal.Wealth
