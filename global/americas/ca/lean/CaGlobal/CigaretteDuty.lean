import CaGlobal.Sub
import CaGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
Canada federal cigarette duty, declared ordinary domestic taxable packaging,
2025 and2026. Source identities/conditions: owners/CA/cigarette_packages.json.
ExciseAct2001 s42(1)(a): payable by the tobacco licensee "at the time they are packaged".
Section45 relieves duty on unstamped products; imports and relief cases are outside this route.
Schedule1s1: "for each five cigarettes or fraction of five cigarettes contained in any package".
Section2: "If a cigarette exceeds 102 mm in length, each portion of 76 mm or less is considered
to be a separate cigarette". Section43.1(2)-(3) indexes onApril1 tofive decimal places.
https://laws-lois.justice.gc.ca/eng/acts/E-14.1/FullText.html, current2026-10-29,
lastamended2026-06-18, heldrawSHA25682af669835cac398a7983e42ecd6b01513be7a5a0a4cbecd88dbdd78c8cbc469.
CRA "Excise duty rates", page2026-06-19: "Cigarettes" "$0.92883" (17April2024–31March2025),
"$0.95391" (1April2025–31March2026), "$0.97299" (from1April2026), perSchedule1unit.
https://www.canada.ca/en/revenue-agency/services/forms-publications/publications/edrates/excise-duty-rates.html,
heldrawSHA256aad12bd4ed827302be0d12b28103aa21b1e5a53e9d2f5058080f171b18321feb.

Per-line caOrdinaryCigarettePackaging declares licensed domestic manufacture, ordinary stamped
cigarettes, no relief or special duty, and date as the packaging tax point. packageCount and
sticksPerPackage are whole counts for uniform packages; cigaretteLengthMm is exact decimal length.
Quantity remains physical sticks times1000 under the global contract. Mixed package sizes or
lengths use separate lines. Incomplete/contrary declared facts are unpriced with gradeC.
Without the positive declaration the existing reference calculation is unchanged; its general
package/tax-point limitations remain. Duty uses the global interface's whole-CAD down convention.
-/
namespace CaGlobal.CigaretteDuty
open TaxKernel TaxKernel.Global

def numberField? (j : Lean.Json) (k : String) : Option (Int × Int) :=
  match j.getObjVal? k with
  | .ok (.num n) => some (n.mantissa, (10 : Int) ^ n.exponent)
  | _ => none

def wholeField? (j : Lean.Json) (k : String) : Option Int :=
  match numberField? j k with
  | some (n, d) => if n % d == 0 then some (n / d) else none
  | none => none

def calendar (year : Nat) (date : String) : Bool :=
  match date.splitOn "-" with
  | [y, m, d] =>
    let month := m.toNat?.getD 0
    let day := d.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    y == toString year && m.length == 2 && d.length == 2 && month >= 1 && month <= 12
      && day >= 1 && day <= (days[month - 1]?).getD 0
  | _ => false

def declared (s : Spend) (j : Lean.Json) : Bool :=
  s.good == .cigarettes && TaxKernel.K.«caOrdinaryCigarettePackaging».bool j

def facts? (g : CanonGlobal) (s : Spend) (x : SpendX) (j : Lean.Json) : Option (Int × Int × Int × Int) :=
  if !((g.year == 2025 || g.year == 2026) && calendar g.year x.date.text
      && CaGlobal.CaSub.ofText x.sub == CaGlobal.CaSub.«standard_stamped» && !x.imported
      && ["", "CA"].contains ((TaxKernel.K.«origin».str j).toUpper)
      && !(TaxKernel.K.«caExciseRelief».bool j)) then none else
  match wholeField? j "packageCount", wholeField? j "sticksPerPackage",
      numberField? j "cigaretteLengthMm", wholeField? j "quantity" with
  | some p, some n, some (ln, ld), some q =>
    if p >= 0 && n > 0 && ln > 0 && q == s.quantity && q == p * n * 1000 then
      some (p, n, ln, ld) else none
  | _, _, _, _ => none

/-- Section2: more than102mm, each76mm portion or fraction counts as a cigarette. -/
def pieces (lengthNum lengthDen : Int) : Int :=
  if lengthNum > 102 * lengthDen then ceilDiv lengthNum (76 * lengthDen) else 1

/-- Schedule1s1: start a five-cigarette unit separately in each uniform package. -/
def units (p n ln ld : Int) : Int := p * ceilDiv (n * pieces ln ld) 5

def rate (date : String) : Int :=
  if date < "2025-04-01" then 92883 -- CRA2024–25 "Cigarettes $0.92883" perfive.
  else if date < "2026-04-01" then 95391 -- CRA2025–26 "$0.95391" perfive.
  else 97299 -- CRAfrom1April2026 "$0.97299" perfive; 43.1 publishesfive decimal places.

def charges (rules : List ExciseRule) (g : CanonGlobal) : List Charge :=
  let raw := (TaxKernel.K.«consumption».arr g.raw).toList
  (consumptionX g).zipIdx.flatMap fun ((s, x), i) =>
    let j := raw.getD i Lean.Json.null
    if declared s j then
      match facts? g s x j with
      | some (p, n, ln, ld) =>
        [charge .excise "Federal excise duty on cigarettes" s.quantity id
          (fun _ => divR .down (units p n ln ld * rate x.date.text) 100000)
          (event := x.sub) (bearer := .consumer)
          (statute := "Excise Act2001 s2 cigarette length,42(1)(a),43.1,45,Schedule1s1; CRA annual per-five rates: declared licensed ordinary stamped domestic packaging taxpoint, package and length facts; whole-CAD interface")]
      | none => []
    else
      (rules.filter (fun r => r.appliesTo g.year s x)).map (fun r => r.toCharge g.year s x)

def notes (g : CanonGlobal) : List String :=
  let raw := (TaxKernel.K.«consumption».arr g.raw).toList
  (consumptionX g).zipIdx.flatMap fun ((s, x), i) =>
    let j := raw.getD i Lean.Json.null
    if declared s j && (facts? g s x j).isNone then
      [s!"5121 grade C: cigarette packaging line {i + 1} needs2025/2026 valid taxpoint, ordinary stamped domestic product without relief, exact whole package/stick counts, positive length and matching physical quantity; actual duty unpriced"] else []

end CaGlobal.CigaretteDuty
