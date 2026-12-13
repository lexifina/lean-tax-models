import TaxKernel.Global2.MultiYear
import AlGlobal.Capital
import TaxKernel.Keys
import TaxKernel.KeyRead
import AlGlobal.FamilyIds

/-!
Albania, national resident individual liquidation dividends, 2025 and 2026.
Law29/2023 art3(19)(d): "shumat e marra nga procesi i likuidimit, në masën që
tejkalojnë kapitalin e kontribuar në mjete monetare ose në natyrë".
Art24(3)(a): "të ardhurat nga dividentët 8%";24(4): "asnjë kosto nuk zbritet"
unless otherwise provided. Contributed capital attributable to the owner is
separate from the personal share purchase price; the latter is not substituted.
Official QBZ https://qbz.gov.al/eli/ligj/2023/03/30/29, held dated versions
2025-03-13/2026-01-30: selected3(19) SHA25600ae83dd4224c1c68f632468800908582e839818387a992b45a35441ef647984;
24 SHA256e201cf7954ea97800efbbbad518afbee1531cf8f6bbe87f6923971dfe47a2e4d.
Original81/2025 of11Dec2025, promulgated12Jan2026, SHA256ba5f5d77e821f23fff94bab9f9be9fa92496a54a1bad60ebf00d4f0c5048279f,
https://qbz.gov.al/files/ba5f5d77e821f23fff94bab9f9be9fa92496a54a1bad60ebf00d4f0c5048279f.docx,
changes3(24)crypto definition, not3(19) or24. No indexed amount is used.
Strict verified facts certify residence/nonbusiness status, actual liquidation,
owner-attributable contributed capital (not capitalized retained profit),
contract payout/share cost, legal tax year, no special exemption/treaty/other
classification, complete accounts, no loss/credit or prior tax. Only one owner
and one explicitly labelled liquidation-share record are supported. Verified
nonnegative statutory dividend equals max(actual payout-contributed capital,0).
Multiple25 dividend is a precision guard for integral8%tax, not a legal limit.
Wage income, economic resources and other charges are preserved. Ordinary share
sales, company gains, capital reductions, buybacks, mixed accounts, nonresidents,
foreign/treaty cases and incomplete facts retain the previous computation.
Full sources/annual scope/operative quotes/conditions:
cover/SG1/AL_liquidation_20261127_1600/evidence.json.
-/
namespace AlGlobal.Liquidation
open TaxKernel TaxKernel.Global Lean

def facts : List String :=
  ["alLiquidationResidentIndividualVerified", "alLiquidationProcessVerified",
   "alLiquidationContributedCapitalVerified", "alLiquidationContractValuesVerified",
   "alLiquidationTaxYearVerified", "alLiquidationNoSpecialTreatmentVerified",
   "alLiquidationCompleteAccountsVerified", "alLiquidationNoLossOrCreditVerified",
   "alLiquidationNoPriorTaxVerified"]

def verified (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok (.bool true) => true
  | _ => false

def whole (j : Json) (k : String) (missing : Option Int := some 0) : Option Int :=
  match j.getObjVal? k with
  | .error _ => missing
  | .ok (.num n) =>
    let denominator : Int := (10 : Int) ^ n.exponent
    if n.mantissa >= 0 && n.mantissa % denominator == 0
    then some (n.mantissa / denominator) else none
  | _ => none

def emptyArray (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .error _ => true
  | .ok Json.null => true
  | .ok (.arr a) => a.isEmpty
  | _ => false

def falseOrMissing (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .error _ => true
  | .ok (.bool false) => true
  | _ => false

def eventCompatible (j : Json) : Bool :=
  match j.getObjVal? TaxKernel.K.«event».name with
  | .error _ => true
  | .ok (.str s) => s == "" || s == "liquidation"
  | _ => false

def clean (j : Json) : Bool :=
  ["capitalGains", "interest", "dividends", "rentalIncome",
   "ownCompanyLiquidationGain", "liquidationGain", "exemptShareBp"].all
    (fun k => whole j k == some 0) && emptyArray j "incomes" &&
  ["nonResident", "foreign", "reorganisation"].all (falseOrMissing j) && eventCompatible j

def sameYear (g : CanonGlobal) (j : Json) : Bool :=
  (whole j "year" == some 0 || whole j "year" == some (Int.ofNat g.year)) &&
  (match j.getObjVal? TaxKernel.K.«date».name with
    | .error _ => true
    | .ok (.str s) => s == "" || s.startsWith (toString g.year ++ "-")
    | _ => false)

def inputHousehold (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«household».name

def dividend (g : CanonGlobal) : Option Int :=
  if !(g.year == 2025 || g.year == 2026) || g.entity != .household ||
      g.household.adults.length != 1 || (TaxKernel.K.«adults».arr (inputHousehold g)).size != 1 ||
      !facts.all (verified g.raw) || !g.incomes.isEmpty ||
      !clean g.raw || !clean (inputHousehold g) ||
      !(TaxKernel.K.«adults».arr (inputHousehold g)).all clean ||
      whole g.raw "year" none != some (Int.ofNat g.year) then none else
  match g.disposals, (TaxKernel.K.«disposals».arr g.raw).toList with
  | [d], [raw] =>
    let payout := (whole g.raw "alLiquidationProceeds" none).getD (-1)
    let capital := (whole g.raw "alLiquidationContributedCapital" none).getD (-1)
    let surplus := (whole g.raw "alLiquidationStatutoryDividend" none).getD (-1)
    if payout <= 0 || capital < 0 || surplus < 0 || surplus % 25 != 0 ||
        surplus != pos (payout - capital) ||
        !d.kind.isShares || d.person != 0 || d.proceeds != payout ||
        d.cost < 0 || d.costs != 0 || d.indexBp != 10000 ||
        whole raw "proceeds" none != some payout ||
        whole raw "cost" none != some d.cost || whole raw "costs" != some 0 ||
        whole raw "person" != some 0 || whole raw "indexBp" (some 10000) != some 10000 ||
        TaxKernel.K.«event».str raw != "liquidation" || !sameYear g raw || !clean raw ||
        !sameYear g g.raw || !sameYear g (inputHousehold g) ||
        !(TaxKernel.K.«adults».arr (inputHousehold g)).all (sameYear g) ||
        !emptyArray (inputHousehold g) "disposals" ||
        !(TaxKernel.K.«adults».arr (inputHousehold g)).all (fun a => emptyArray a "disposals")
    then none else some surplus
  | _, _ => none

def oldCharge (c : Charge) : Bool :=
  c.oecd == .pit && c.level == .central && c.bearer == .entity &&
    c.isId AlGlobal.Capital.gainsId  -- L057 (reviewer D11): by the id its making rule sets (was: its tax and event texts)

def qualified (m : GlobalModel) (args : List String) (g : CanonGlobal) : Bool :=
  if (dividend g).isNone then false else
  match (m.computeGlobal args g).charges.filter oldCharge, g.disposals with
  | [c], [d] => c.base == d.gain && c.relieved == pos d.gain && c.credit == 0
  | _, _ => false

def statute : String :=
  "Ligji29/2023 neni3(19)(d),24(3)(a)/(4), official2025-03-13/2026-01-30: liquidation dividend above owner-attributable contributed cash/in-kind capital,8%, no separate cost deduction; original81/2025 leaves these clauses unchanged. Verified resident private owner/process/capital/contract/year/no special treatment/complete accounts/no loss-credit-prior tax; personal share purchase price does not replace contributed capital."

/-- Ligji 29/2023 neni 24(3)(a): "të ardhurat nga dividentët 8%" (bp). -/
def liqDividendBp : Int := 800

def wrapFamily (m : GlobalModel) (f : Family) : Family :=
  { f with run := fun args g prior =>
      let cs := f.run args g prior
      if !qualified m args g then cs else
      let amount := (dividend g).getD 0
      cs.map (fun c => if oldCharge c then
        { c with
          tax := "Dividend nga likuidimi (8 %)", event := "liquidation",
          base := amount, relieved := amount, gross := divR .down (liqDividendBp * amount) BP,
          credit := 0, due := divR .down (liqDividendBp * amount) BP, statute := statute, chargeId := none }
        else c) }

def diagnostics (m : GlobalModel) (args : List String) (g : CanonGlobal) : List String :=
  if !facts.any (verified g.raw) then [] else
  if qualified m args g then
    ["Verified liquidation dividend:8%above contributed capital; purchase price, economic income and other charges preserved."]
  else ["1100 liquidation dividend uncomputed: complete verified resident private liquidation/capital/contract/year/no special treatment/no loss-credit-prior tax required; one share record and integral8%tax. Existing treatment retained."]

def wrap (m : GlobalModel) : GlobalModel :=
  if m.year != 2025 && m.year != 2026 then m else
  { m with
    families := m.families.map (fun f =>
      if f.id == some AlGlobal.FamilyIds.fam1100GainsOfIndividualsOnSharesAndProp
      then wrapFamily m f else f),
    unsupported := fun args g => m.unsupported args g ++ diagnostics m args g }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }
end AlGlobal.Liquidation

-- O3b literal pins: begin
-- provenance: statute (law/AL_income_29_2023.txt sha256 73ae478714cc8e5f, offset 53565, neni 24(3)(a): "a) të ardhurat nga dividentët 8%"; neni 41 and 59 also print 8%): liquidation dividend rate 800 bp
theorem anchor_AlGlobal_Liquidation_liqDividendBp_o3b : AlGlobal.Liquidation.liqDividendBp = 800 := by decide
-- O3b literal pins: end
