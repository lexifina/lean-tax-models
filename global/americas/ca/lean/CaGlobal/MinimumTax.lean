import CaGlobal.Capital
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! Federal Canada, Ontario and Alberta, 2025/2026: minimum tax on a declared ordinary return.
Owner generator input: owners/CA/minimum_tax.json. Official URLs, version dates,
hashes, operative English and complete profile conditions: CA34_MINIMUM_TAX_REVIEW.md.
`caOrdinaryMinimumReturn = true` declares one living individual, resident throughout
the year in the declared province (Ontario by default, or Alberta), with full provincial
allocation, an ordinary annual return (none of ITA127.55(a)/(c)), annual
CPP/EI employment and ordinary non-exempt capital gains only. All ordinary BPA,
CEA and CPP/EI credits are claimed. There are no other income/deductions/credits,
foreign tax, TOSI, LCGE, ABIL, reserves, gifts, resource/partnership adjustments,
loss or minimum-tax carryovers, pre-1986/ITA79 dispositions, or advanced CWB.
The narrow input profile below rejects contrary or additional positive facts.
Other returns, trusts, principal-residence claims and partial years are unpriced.
Missing/false/zero declarations retain the existing ordinary-tax reference.
Cent and whole-CAD half-up are the existing published interface conventions.
-/

namespace CaGlobal.MinimumTax
open TaxKernel TaxKernel.Global AmerCommon Lean

/-- Neutral extra fields do not change the declared profile. Depth is an input limit. -/
def neutral : Nat → Json → Bool
  | 0, _ => false
  | n + 1, j => match j with
    | .null => true
    | .bool b => !b
    | .str s => s == ""
    | .num _ => j.getInt?.toOption == some 0
    | .arr a => a.all (neutral n)
    | .obj kv => kv.toList.all (fun (_, v) => neutral n v)

def field (j : Json) (k : String) : Json := j.getObjVal? k |>.toOption.getD .null
def integer (j : Json) (k : String) : Int := (j.getObjValAs? Int k).toOption.getD 0
def known (j : Json) (keys : List String) : Bool :=
  match j with
  | .obj kv => kv.toList.all (fun (k, v) => keys.contains k || neutral 20 v)
  | _ => false
def declared (g : CanonGlobal) : Bool := !neutral 20 (field g.raw TaxKernel.K.«caOrdinaryMinimumReturn».name)

def profile (g : CanonGlobal) : Bool :=
  let h := g.household
  let hr := field g.raw TaxKernel.K.«household».name
  let province := TaxKernel.K.«provinceDec31».str hr
  let ar := (TaxKernel.K.«adults».arr hr).toList.getD 0 .null
  let zeroFields := ["selfEmployment", "pension"]
  -- interest received is in net income, hence in the adjusted taxable income of ITA 127.52 (1), with no adjustment;
  -- interest on a home mortgage is no deduction of the return (it changes neither tax).
  let zeroHouse := ["married", "cohabiting", "children", "dividends",
    "rentalIncome", "charitable", "pensionContributions"]
  -- ITA127.5: the minimum amount applies to every individual (127.55 aside); the declaration adds no fact.
  (neutral 20 (field g.raw TaxKernel.K.«caOrdinaryMinimumReturn».name) || TaxKernel.K.«caOrdinaryMinimumReturn».bool g.raw) && g.entity == .household
    && (g.year == 2025 || g.year == 2026) && h.year == g.year
    && h.adults.length == 1 && h.adult1.age >= 25 && h.adult1.age <= 64
    && (field ar TaxKernel.K.«age».name).getInt?.toOption == some (Int.ofNat h.adult1.age)
    -- a line that states no wages states none (the same return as wages 0)
    && ((field ar TaxKernel.K.«wages».name).getInt?.toOption == some h.adult1.wages || (neutral 20 (field ar TaxKernel.K.«wages».name) && h.adult1.wages == 0))
    && h.adult1.wages >= 0 && h.capitalGains >= 0
    && zeroFields.all (fun k => neutral 20 (field ar k))
    && zeroHouse.all (fun k => neutral 20 (field hr k))
    && (neutral 20 (field hr TaxKernel.K.«capitalGains».name) || (field hr TaxKernel.K.«capitalGains».name).getInt?.toOption == some h.capitalGains)
    && known ar ["age", "wages", "selfEmployment", "pension", "taxResident", "yearsResident"]
    -- ITA2(1),127.5: residence facts; resident individual (taxResident true or absent, years resident >= 1 or absent).
    && (neutral 20 (field ar TaxKernel.K.«taxResident».name) || (field ar TaxKernel.K.«taxResident».name).getBool?.toOption == some true)
    && (neutral 20 (field ar TaxKernel.K.«yearsResident».name) || ((field ar TaxKernel.K.«yearsResident».name).getInt?.toOption.any (· >= 1)))
    -- APITA48(1): full Alberta allocation; Ontario19.2 applies to full Ontario allocation.
    && (neutral 20 (field hr TaxKernel.K.«provinceDec31».name) || province == "ON" || province == "AB")
    -- ITA38(a): the legacy proposal flag has no tax effect, including under the declared minimum-tax profile.
    && (neutral 20 (field hr TaxKernel.K.«inclusionRateProposal2024».name) ||
      (field hr TaxKernel.K.«inclusionRateProposal2024».name).getBool?.toOption.isSome)
    && (neutral 20 (field hr TaxKernel.K.«country».name) || (field hr TaxKernel.K.«country».name).getStr?.toOption == some "CA")
    && (neutral 20 (field hr TaxKernel.K.«kind».name) || (field hr TaxKernel.K.«kind».name).getStr?.toOption == some "household")
    && (neutral 20 (field hr TaxKernel.K.«interest».name) || (field hr TaxKernel.K.«interest».name).getInt?.toOption.any (· >= 0))
    && known hr ["id", "year", "country", "kind", "adults", "capitalGains", "interest", "homeLoanInterest", "provinceDec31", "inclusionRateProposal2024"]
    && (neutral 20 (field g.raw TaxKernel.K.«country».name) || (field g.raw TaxKernel.K.«country».name).getStr?.toOption == some "CA")
    && (neutral 20 (field g.raw TaxKernel.K.«kind».name) || (field g.raw TaxKernel.K.«kind».name).getStr?.toOption == some "household")
    && known g.raw ["id", "schema", "year", "date", "country", "kind", "entity", "household", "disposals", "caOrdinaryMinimumReturn"]
    && ((field g.raw TaxKernel.K.«entity».name).getStr?.toOption == some "household" || neutral 20 (field g.raw TaxKernel.K.«entity».name))
    && g.incomes.isEmpty && g.disposals.all (fun d => !d.mainHome && d.gain >= 0)
    && (TaxKernel.K.«disposals».arr g.raw).all (fun d =>
      known d ["kind", "proceeds", "cost", "costs", "heldMonths", "acquiredYear", "listed", "stakeBp"]
      && neutral 20 (field d TaxKernel.K.«mainHome».name)
      && ["proceeds", "cost"].all (fun k => (field d k).getInt?.toOption.any (· >= 0))
      && (neutral 20 (field d TaxKernel.K.«costs».name) || (field d TaxKernel.K.«costs».name).getInt?.toOption.any (· >= 0)))

/-- ITA127.51 C: first dollar amount117(2)(d); CRA annual row
"Taxable income above which the 29% bracket begins":2025 $177,882;2026 $181,440. -/
def exemption (year : Nat) : Int := if year == 2026 then 18144000 else 17788200

/-- Ontario16/19.2/23, ON4282025 and T4127January2026:
"$5,710"/"×20%", "$7,307"/"×36%";2026 5,818/7,446 and0.20/0.36. -/
def surtax (year : Nat) (gross : Int) : Int :=
  divR .halfUp (pos (gross - (if year == 2026 then 581800 else 571000)) * 2000) 10000
    + divR .halfUp (pos (gross - (if year == 2026 then 744600 else 730700)) * 3600) 10000

def amounts (year : Nat) (person : Json) : Int × Int :=
  -- ITA127.52(1)(d)(i): "1/1"; (j)(iii): "1/2" of60(e)/(e.1)/(g).
  -- ITA 127.52 (1) (j) (ii): half of the interest deducted under 20 (1) (c) on money borrowed to earn income from
  -- property is not deducted (`investmentLoanInterestCents`, nil when absent).
  let adjusted := integer person "netIncomeCents" + integer person "taxableCapitalGainsCents"
    + divR .halfUp (integer person "cppEnhancedCents") 2
    + divR .halfUp (pos ((person.getObjValAs? Int "investmentLoanInterestCents").toOption.getD 0)) 2
  -- ITA127.51 A "20.5%";127.531(a) "1/2" of ordinary118/118.7 credits.
  let gross := divR .halfUp (2050 * pos (adjusted - exemption year)) 10000
  let credit := divR .halfUp (integer person "fedNrtcCents") 2
  let minimum := pos (gross - credit)
  let fed := pos (minimum - integer person "fedTaxCents")
  -- Ontario19.2(3.1) I: lowest Ontario rate5.05% / federal127.51 A20.5%; J=1.
  let basic := divR .halfUp (fed * 505) 2050
  let oldGross := pos (integer person "onBasicTaxCents" - integer person "onNrtcCents")
  let extraSurtax := pos (surtax year (oldGross + basic) - integer person "onSurtaxCents")
  (fed, basic + extraSurtax)

/-- Alberta PIT Act48(1), both 2025/2026: additional minimum tax "is 35% of the
amount ... determined under subsection 120.2(3) ... without reference to paragraph (c)".
Official https://kings-printer.alberta.ca/documents/Acts/A30.pdf, consolidation 2025-12-11,
SHA256 2a293bbb636247e4f52de4376357cbebb334a7da5c163c4032efa50554d9eb62.
ITA120.2(3)/127.51: the ordinary declared profile excludes foreign tax and carryovers;
APITA48(2)-(6) allocation adjustments do not apply to declared full Alberta income.
Quotes/conditions and both annual federal exemptions: jobs/owncab/AMT_AB_REVIEW.md. -/
def albertaSupplement (federal : Int) : Int := divR .halfUp (35 * pos federal) 100

def family (pit : List String → HouseholdLine → Json) : Family :=
  { name := "1100 minimum tax (declared ordinary return)", covers := [],
    run := fun args g _ =>
      if !profile g then [] else
      let total := addToRaw g.household (CaGlobal.Capital.addAll g)
      let detail := field (pit args total) TaxKernel.K.«detail».name
      let person := (TaxKernel.K.«persons».arr detail).toList.getD 0 .null
      let (fed, ontario) := amounts g.year person
      let alberta := TaxKernel.K.«provinceDec31».str g.household.raw == "AB"
      let provincial := if alberta then albertaSupplement fed else ontario
      if fed == 0 then [] else
      [flatCharge .pit "Federal minimum income tax supplement" (divR .halfUp fed 100)
        (statute := "ITA127.5/127.51/127.52(1)(d),(j)/127.531/127.55; declared ordinary resident return; CRA annual exemption"),
       flatCharge .pit (if alberta then "Alberta minimum income tax supplement" else "Ontario minimum income tax supplement")
        (divR .halfUp provincial 100) (level := .state)
        (statute := if alberta then "Alberta Personal Income Tax Act48(1); ITA120.2(3), excluding(c); 35%; full Alberta allocation; declared ordinary return"
          else "Ontario Taxation Act19.2(3.1),(4),(5),16,23; full Ontario allocation; declared ordinary return")] }

def unsupported (g : CanonGlobal) : List String :=
  if !(declared g || profile g) then [] else
  if profile g then
    if TaxKernel.K.«provinceDec31».str g.household.raw == "AB" then
      ["minimum tax: declared ordinary individual Alberta return priced; full Alberta allocation; other returns, credits, deductions, losses, foreign tax and carryovers not modelled"]
    else ["minimum tax: declared ordinary individual Ontario return priced; other returns, credits, deductions, losses, foreign tax and carryovers not modelled"]
  else ["minimum tax: declared ordinary-return profile invalid or outside implemented conditions; unpriced (grade C); ordinary tax continues"]

end CaGlobal.MinimumTax
