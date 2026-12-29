import NlGlobal.Y2026.Pit.Withholding
import NLTax.DirectorProfile
import TaxKernel.Keys
import TaxKernel.KeyRead

-- Copied from the vendored 1.x `NLTax/Household.lean` by y2026/tools/pit_copy.py (namespace NLTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# NLTax26.Household: the contract household through the Dutch assessment

Mapping of the canonical household (`cmp/shared/CONTRACT.md`) to Dutch law, stated once:

* **Fiscal partners** (art. 1.2 Wet IB; toeslagpartner, Awir art. 3): two adults who are married, or who live
  together with a child (art. 1.2 lid 1 counts unmarried cohabitants with a child as partners). Two unmarried adults
  without children are assessed separately and the household's investment items are split equally.
* **wages** are loon. `pensionContributions` (household total) are read as employee contributions to an
  occupational pension scheme, which are not part of loon (Wet LB 1964 art. 11 lid 1 c), shared out in proportion to
  wages. Under `--oecd` an adult's contribution is the OECD's own convention (`Params.oecdPensionRate`).
* **selfEmployment** is winst uit onderneming; the urencriterium is taken as met (extension `nlUrencriterium`);
  zelfstandigenaftrek (art. 3.76, no starters' increase), MKB-winstvrijstelling (art. 3.79a), Zvw 5,26 %.
  For 2022/2023/2025/2026, arbeidsinkomen uses active business profit before entrepreneur deductions and MKB; the 2024 treatment is retained pending its dated article.
* **pension** (AOW and other pensions) is box-1 income that is not arbeidsinkomen; Zvw 5,26 % is withheld from it.
* **interest, dividends, capitalGains, rentalIncome** are *not* the Dutch tax base: box 3 taxes a deemed return on
  wealth at 1 January (art. 5.2). Wealth is given by the extension fields `nlBank`, `nlOtherAssets`, `nlDebts`
  (household totals, euros). `nlBox2` is income from a substantial interest (aanmerkelijk belang, box 2).
* **charitable** = andere giften (art. 6.39), a persoonsgebonden aftrek.
* **Joint items** of partners (art. 2.17 lid 2, 5: box-2 income, box-3 grondslag, persoonsgebonden aftrek) are
  allocated as the partners choose: the model chooses the allocation with the lowest combined tax and premie (a grid
  of 5 % steps), or half each (art. 2.17 lid 3) under `--split-half`.
* Ages are one number for the year: AOW age 67 (art. 7a AOW, 2025), born before 1946 = 80 or more, born before 1963
  (art. 8.9) = 63 or more. Children's ages are constant over the year (as in the OECD's Taxing Wages).
-/

namespace NLTax26
open TaxKernel Lean

structure Opts where
  oecd : Bool := false
  bandSum : Bool := false
  splitHalf : Bool := false
  /-- Belastingjaar (round 3). -/
  year : Nat := 2025
  /-- `--june30` (EUROMOD convention, round 14): the AKW amounts in force on 30 June for the whole year ("Legislative
  parameters of the tax system are referred in EM to 30 June", EUROMOD technical note on nowcasting excise prices,
  JRC 2025, section 1.4), i.e. the Q1-Q2 amount in all four quarters; the statute pays Q3-Q4 at the 1 July amount. -/
  june30 : Bool := false
  /-- Declared domestic single-payer regular full-year pension withholding. -/
  pensionWithholding : Bool := false
  deriving Repr

structure PIn where
  age : Nat
  wages : Int
  pensionContrib : Int
  pension : Int
  winst : Int
  uren : Bool
  controllingDirector : Bool := false
  /-- gfr1b: the heffingskorting voor de inkomstenbelasting this person gets (`ibKortingScopeOf`). -/
  ibKortingScope : Nat := 2
  deriving Repr

def PIn.loon (p : PIn) : Int := p.wages - p.pensionContrib
/-- Arbeidsinkomen before the ondernemersaftrek: computed in `eval`. -/

structure PRes where
  za : Int
  mkb : Int
  belWinst : Int
  box1 : Int
  box2 : Int
  box3 : Int
  pga : Int
  vi : Int
  ai : Int
  t1 : Int
  t2 : Int
  t3 : Int
  prem : Int
  zvw : Int
  ahk : Int
  ak : Int
  iack : Int
  ok : Int
  aok : Int
  split : Split
  taxDue : Int
  premDue : Int
  /-- reached the AOW age: the korting has no AOW part (Wfsv art. 12 lid 1) -/
  aowAged : Bool := false
  deriving Repr

/-- One person's assessment. `b2` box-2 income, `b3` box-3 voordeel, `pga` persoonsgebonden aftrek (cents), all
after allocation; `iackOk` = the conditions of art. 8.14a lid 1 b-c hold; `single` = no partner. -/
def eval (o : Opts) (p : PIn) (b2 b3 pga : Int) (iackOk single : Bool) : PRes :=
  let y := ypFor o.year
  let aowAged := decide (p.age ≥ aowAge)
  -- Wet IB 2001 art.2.10a(1): "geboren is vóór 1 januari 1946".
  -- Annual age convention: born in 1945 or earlier; applies in 2022/2023/2025/2026.
  -- Official versions: wetten.overheid.nl/BWBR0011353/{2025,2026}-01-01;
  -- dated original text and full-page SHA256: ownnl/birth1946_*_article210a.txt,
  -- ownnl/iack_*_source.json (2022/2023/2025/2026).
  let pre1946 := decide (p.age + 1945 ≥ o.year)
  -- art. 3.76 lid 2, 4, 5
  -- Y2026: art. 3.76 lid 2 (2026) "€ 1.200"
  -- WetIB3.76(2),(4),(5),2024: "€ 3.750", "50%", "niet meer ... dan het bedrag van de winst".
  -- https://wetten.overheid.nl/BWBR0011353/2024-01-01; source/hash ownnl/deductions_2024_law.json.
  -- WetIB3.76(2),(4),(5):2022 "€ 6.310",2023 "€ 5.030"; AOW "50%", currentprofitcap.
  -- Dated official URLs, fullSHA256 andoriginals: ownnl/deductions_2022_2023_law.json.
  let zaFull := if o.year = 2026 then eur 1200 else if o.year = 2022 then eur 6310 else if o.year = 2023 then eur 5030 else if o.year = 2024 then eur 3750 else zelfstandigenaftrek
  let za := if p.winst > 0 && p.uren then min (if aowAged then zaFull / 2 else zaFull) p.winst
            else 0
  -- Wet IB art.3.79a, 2025/2026: "12,7% van het gezamenlijke bedrag van de winst"
  -- after ondernemersaftrek; the signed exemption also reduces a business loss.
  -- Art.2.10(3)(b) restricts the rate adjustment to a positive exemption below.
  -- WetIB3.79a,2024: "13,31% ... nadat dit bedrag is verminderd met de ondernemersaftrek".
  -- Signed enterprise profit includes a loss; dated source and SHA256: ownnl/deductions_2024_law.json.
  -- WetIB3.79a,2022/2023: "14% ... nadat dit bedrag is verminderd met de ondernemersaftrek".
  -- Signed enterprise profit; datedoriginals andhashes: ownnl/deductions_2022_2023_law.json.
  let mkbBase := if o.year = 2022 || o.year = 2023 || o.year = 2024 || o.year = 2025 || o.year = 2026 then p.winst - za else p0 (p.winst - za)
  let mkbRateForYear := if o.year = 2022 || o.year = 2023 then 14000 else if o.year = 2024 then 13310 else mkbRate
  let mkb := mkbRateForYear * mkbBase / 100000
  let bw := p.winst - za - mkb
  let box1 := p.loon + p.pension + bw - pga
  -- Wet IB2.18,2025/2026: "het gezamenlijke bedrag van ... het inkomen uit
  -- werk en woning ... het inkomen uit aanmerkelijk belang". Current Box1
  -- losses enter aggregate income used by art.8.10: "het gedeelte van het
  -- verzamelinkomen". Each box retains its own tax base and loss-carry rules.
  -- Official2025-01-01/BWBR0011353 SHA256
  -- f7b2400ecf54cefe155b9a4d183ad9d3b420704952252babb15df9ae9f4bfa56;
  -- official2026-02-21/BWBR0011353 SHA256
  -- 7dfc78ef5d2156d0043c46df7c7a55d7708298fcf8096d120c0059a15004f11f.
  -- URLs/versioned original articles: ownnlb/X28a4ac19_law.json.
  let vi := (if o.year = 2025 || o.year = 2026 then box1 else p0 box1) + b2 + b3
  -- Wet IB art.8.1(1)(e), 2022/2023/2024/2025/2026: "winst uit een of meer ondernemingen".
  -- Active business profit precedes ondernemersaftrek and MKB-winstvrijstelling
  -- in earned income; taxable Box 1 profit above keeps those deductions.
  -- Held 2022/2023 official versions: ownnl/iack_2022.html.gz and iack_2023.html.gz;
  -- dated URLs, full SHA256 and original words: ownnl/historical_ai_held_law.json.
  -- 2024 WetIB8.1(1)(e): "winst uit een of meer ondernemingen".
  -- https://wetten.overheid.nl/BWBR0011353/2024-01-01; full-page SHA256
  -- 2b2e3ef72f546f5a8328b8ae27e3b56831da35fb638e0c7cae058c2b1c279c67; ownnl/workcredit_2024_law.json.
  -- Current recognised enterprise-profit base; existing 2025/2026 bases preserved.
  let ai := p0 (p.loon + (if o.year = 2022 || o.year = 2023 || o.year = 2024 || o.year = 2025 || o.year = 2026 || p.winst < 0 then p.winst else bw))
  let tbl := if pre1946 then y.t210a else y.t210
  let t1 := box1Tax tbl o.bandSum box1 + grondslagExtra box1 (za + p0 mkb + pga) y
  let t2 := (if o.bandSum then box2BandTicks b2 y else box2Ticks b2 y) / 10000
  let t3 := y.box3Rate * b3 / 10000
  let prem := premie aowAged pre1946 box1 y
  -- Zvw art.43(5), ordinary wages charged under art.42, 2025/2026:
  -- "het in het derde lid bedoelde bedrag, verminderd met het loon,
  -- bedoeld in artikel 42". Individual assessment income uses the residual
  -- annual ceiling after current-employment wages; existing rates/caps retained.
  -- Ordinary pension/business assessment income; withholding and foreign
  -- insurance exceptions require their existing separate classification.
  -- https://wetten.overheid.nl/BWBR0018450/2025-01-01
  -- owners/NL/zvw-2025-01-01.html SHA2565944921ba840420b50df66d4b69d0a4e3a67e062d2fce54c14a5b19c9fc840ca
  -- https://wetten.overheid.nl/BWBR0018450/2026-01-01
  -- owners/NL/zvw-2026-01-01.html SHA2568ee1ffd404e0bfe437aed8189c216563e8f1d79088f0c00f3455872bb21c69f2
  -- Zvw43(4)/49(2): "bij wijze van inhouding geheven";50(1): "een
  -- teruggaaf van de op het loon ingehouden inkomensafhankelijke bijdrage".
  -- A single domestic pension payer withholds on its own ceiling, but the
  -- annual burden nets the personal excess after employer-covered wages.
  -- Zvw50(2): "niet meer bedraagt dan het in artikel9.4,vijfde lid ... bedrag";
  -- WetIB9.4(5),both2025/2026: "niet, of met niet meer dan EUR18 te boven gaat".
  -- The strictly-greater-than refundfloor is18EUR in both supportedyears.
  -- Employer levies are retained. Existing rates/caps and ordinary full-year
  -- one-payer/no-business profile remain; other payers/years are not added.
  -- Official dated2025/2026 versions, originals/hashes: ownnl/X14_refund_law.json.
  -- Zvw43(2)(a), Handboek2025 18.1.1 /2026 18.1.6: a controlling
  -- director pays personal Zvw on current wage; no employer levy applies.
  -- Only the declared single-employer/no-other-stream profile is selected.
  -- Dated official originals and hashes: ownnlb/X87b9e997_law.json.
  let personalWage := if p.controllingDirector then p0 p.loon else 0
  let employerWage := if p.controllingDirector then 0 else p0 p.loon
  let annualBase := min (p0 (bw + p.pension + personalWage)) (p0 (y.zvwMax - employerWage))
  let annualZvw := y.zvwRate * annualBase / 10000
  let zvw := if o.pensionWithholding && p.winst == 0 then
      let withheld := y.zvwRate * min (p0 p.pension) y.zvwMax / 10000
      let refund := p0 (withheld - annualZvw)
      if 1800 < refund then annualZvw else withheld
    else annualZvw
  let ahk := ofPcm (ahkNum (if y.ahkOnVi then vi else p0 box1) y)
  let ak := if ai > 0 then ofPcm (akNum ai y) else 0
  let ik := if iackOk && ai > y.iackStart then ofPcm (iackNum ai y) else 0
  let ok := if aowAged then ofPcm (okNum vi y) else 0
  let aok := if aowAged && single then y.aokAmount else 0
  let s := split (ahk + ak + ik) (ok + aok) (!aowAged) y
  -- gfr1b: Wet IB 2001 art. 2.7 lid 1 for a buitenlandse belastingplichtige (`ibKortingScopeOf`).
  let kIb := match p.ibKortingScope with
    | 2 => s.ib
    | 1 => (split (ak + ik) 0 (!aowAged) y).ib
    | _ => 0
  let (td, pd) := setOff (t1 + t2 + t3) prem kIb s.prem
  { za, mkb, belWinst := bw, box1, box2 := b2, box3 := b3, pga, vi, ai, t1, t2, t3, prem, zvw, ahk, ak, iack := ik,
    ok, aok, split := s, taxDue := td, premDue := pd, aowAged }

/-- What the korting actually took off the levy (art. 8.8 cap applied). -/
def PRes.creditUsed (r : PRes) : Int := (r.t1 + r.t2 + r.t3 + r.prem) - (r.taxDue + r.premDue)

/-- Art. 8.9: the partner whose korting art. 8.8 capped below the toetsniveau has it raised to that level, at most by
what the other partner pays after their own korting. Returns the payout (cents).
* 2023-2025 (lid 1 as in force on 1 January 2023, 2024 and 2025): only "de belastingplichtige die geboren is vóór
  1 januari 1963", toetsniveau = the algemene heffingskorting.
* 2022 (round 15; lid 1 and 2 as in force on 1 January 2022, law/hist/wib_2022-01-01.txt): every partner, toetsniveau
  "6 2/3% van het totaal van de voor de belastingplichtige geldende algemene heffingskorting, arbeidskorting en
  inkomensafhankelijke combinatiekorting", and for the one born before 1963 "de algemene heffingskorting voor 100% in
  aanmerking genomen".
Born before 1 January 1963 = reaching `year - 1962` or more in the year (63 in 2025; round 15: was 63 in every
year). -/
def toets89 (r : PRes) (age : Nat) (y : YP := y2025) : Int :=
  let born := age + 1962 ≥ y.year
  if y.year ≤ 2022 then (if born then r.ahk else r.ahk / 15) + (r.ak + r.iack) / 15
  -- Art. 8.9 lid 1: the level is "de voor de belastingplichtige geldende algemene heffingskorting"; for a person
  -- of AOW age that korting has no AOW part (art. 8.4, Wfsv art. 12 lid 1), so the level is the IB, Anw and Wlz
  -- parts only (EUR 1 536 of 3 068 in 2025, EUR 1 556 of 3 115 in 2026), not the full amount.
  else if born then (if r.aowAged then (split r.ahk 0 false y).total else r.ahk) else 0

def payout89 (r other : PRes) (age : Nat) (y : YP := y2025) : Int :=
  let t := toets89 r age y
  if r.creditUsed < t then min (t - r.creditUsed) (other.taxDue + other.premDue) else 0

structure HRes where
  people : List PRes
  payouts : List Int
  /-- percent of the joint box-2 income / box-3 voordeel booked on adult 1; gifts on adult 1? -/
  share2 : Int
  share3 : Int
  giftsOn1 : Bool
  box3 : Box3
  giftDeduction : Int
  kb : Int
  kgb : Int
  partner : Bool
  deriving Repr

def HRes.levy (h : HRes) : Int :=
  h.people.foldl (fun a r => a + r.taxDue + r.premDue) 0 - h.payouts.foldl (· + ·) 0

def ext (c : HouseholdLine) (k : String) : Int := eur ((c.int? k).getD 0)

/-- Complete statutory annual net return (cents), accepted proof declared by the taxpayer.
One taxpayer or a declared full-year married couple; for the couple this input
is the COMPLETE JOINT statutory return, not one spouse's separate return.
WetIB5.25(4),(5): "naar rato van ... toegepaste toerekening"; "van de
belastingplichtige en zijn partner tezamen". Both2025/2026 original articles,
URLs, versions and hashes: ownnlb/Xa387eb9b_law.json. Return reconstruction and
other partner profiles are not computed.
Wet IB 2001 art.5.25(1): "aannemelijk maakt ... lager is dan het voordeel uit sparen en beleggen";
art.5.25(2): "ten minste op nihil". The declared amount includes all relevant assets/debts
and any minor return attributed under art.5.25(3), per the applicable year's law.
Official2025-07-19/2026-02-21 art.5.25/2.13, original text and full SHA256:
ownnl/actual_return_law.json; https://wetten.overheid.nl/BWBR0011353/2025-07-19
and https://wetten.overheid.nl/BWBR0011353/2026-02-21. -/
def provedActualBox3 (c : HouseholdLine) : Option Int :=
  if (c.year == 2025 || c.year == 2026) &&
      (c.adults.length == 1 || (c.adults.length == 2 && c.married)) &&
      (c.bool? "nlBox3ActualReturnProven").getD false &&
      ((c.int? "nlBank").isSome || (c.int? "nlOtherAssets").isSome) then
    c.int? "nlBox3ActualReturnCents"
  else none

/-- Extension: an adult's `wagesExact` (euros with cents) replaces `wages` (so the OECD's unrounded wages can be fed
in); returns cents. -/
def wagesCents (c : HouseholdLine) (i : Nat) (a : Adult) : Int :=
  match c.raw.getObjVal? TaxKernel.K.«adults».name with
  | .ok (.arr xs) =>
    match xs[i]? with
    | some j => match j.getObjVal? TaxKernel.K.«wagesExact».name with
      | .ok (.num n) => (n.mantissa * 100 * 2 + (10 : Int) ^ n.exponent) / (2 * (10 : Int) ^ n.exponent)
      | _ => eur a.wages
    | none => eur a.wages
  | _ => eur a.wages

/-- gfr1b (2026-11-30): which heffingskorting voor de inkomstenbelasting an adult gets, Wet IB 2001 art. 2.7 lid 1
(text in force 1 January 2025, no change for 2026): the tax is reduced by "het bedrag van de heffingskorting voor de
inkomstenbelasting (artikel 8.3)" only "Voor belastingplichtigen die ... binnenlandse belastingplichtige of
kwalificerende buitenlandse belastingplichtige als bedoeld in artikel 7.8 zijn"; for "andere buitenlandse
belastingplichtigen die inwoner zijn van een andere lidstaat van de Europese Unie, een staat die partij is bij de
Overeenkomst betreffende de Europese Economische Ruimte, Zwitserland of de BES eilanden" only "voor zover dat betrekking
heeft op de arbeidskorting of op de inkomensafhankelijke combinatiekorting"; other non-residents get none. The premium
part (art. 8.4-8.6) is unchanged: an employee working in the Netherlands stays insured. Art. 7.8 lid 6: a kwalificerende
buitenlandse belastingplichtige is an EU/EEA/Swiss/BES resident whose income is "geheel of nagenoeg geheel in Nederland
... onderworpen" (with an inkomensverklaring): all income this model reads is Dutch, so an adult with such a
`residenceCountry` is taken as qualifying unless `nlQualifyingNonResident` is false.
2 = all, 1 = the arbeidskorting and IACK part only, 0 = none. Input: `resident` or `taxResident` false. -/
def ibKortingScopeOf (a : Json) : Nat :=
  let nr := (a.getObjValAs? Bool "resident").toOption == some false ||
    (a.getObjValAs? Bool "taxResident").toOption == some false
  if !nr then 2 else
  let rc := ((a.getObjValAs? String "residenceCountry").toOption.getD "").toUpper
  let eu := ["AT", "BE", "BG", "HR", "CY", "CZ", "DK", "EE", "FI", "FR", "DE", "GR", "EL", "HU", "IE", "IT", "LV", "LT",
    "LU", "MT", "PL", "PT", "RO", "SK", "SI", "ES", "SE", "IS", "LI", "NO", "CH", "BQ"].contains rc
  if !eu then 0 else if (a.getObjValAs? Bool "nlQualifyingNonResident").toOption == some false then 1 else 2

/-- The person inputs from the household. -/
def people (o : Opts) (c : HouseholdLine) : List PIn :=
  let rawAdults := (TaxKernel.K.«adults».arr c.raw).toList
  let ws := (List.range c.adults.length).zip c.adults |>.map fun (i, a) =>
    NLTax.DirectorProfile.wage c.year c.raw (rawAdults.getD i Json.null) (wagesCents c i a)
  let totalW := ws.foldl (· + ·) 0
  let pc := c.pensionContributions
  let uren := (c.bool? "nlUrencriterium").getD true
  (ws.zip c.adults).zipIdx.map fun ((w, a), i) =>
    let contrib :=
      if o.oecd && pc = 0 then oecdPensionRate * p0 (w - oecdPensionFranchise) / 10000
      else if totalW > 0 then eur pc * w / totalW else 0
    { age := a.age, wages := w, pensionContrib := contrib, pension := eur a.pension,
      winst := eur a.selfEmployment, uren,
      controllingDirector := NLTax.DirectorProfile.eligible c.year c.raw (rawAdults.getD i Json.null),
      ibKortingScope := ibKortingScopeOf (rawAdults.getD i Json.null) }

/-- Art. 6.39 lid 1, 4: deductible andere giften (cents) given the (joint) verzamelinkomen before the
persoonsgebonden aftrek. -/
def giftDeduction (gifts viBefore : Int) : Int :=
  let thr := max giftFloor (viBefore / 100)
  min (p0 (gifts - thr)) (p0 viBefore / 10)

/-- Declared regular full-year pension from one domestic withholding payer,
insured all year, with ordinary employer-paid Zvw on current wages and no other
personal contribution streams. Initial scope: one adult, no assessed business
income,2025/2026. Zvw43(4),49(2); original official sources in
ownnl/X5b365bf6_law.json. Partial years and multiple personal payers require
separate computation and must not use this profile. -/
def pensionWithholdingProfile (c : HouseholdLine) : Bool :=
  (c.year == 2025 || c.year == 2026) && c.adults.length == 1 &&
    c.adults.all (fun a => a.selfEmployment == 0) &&
    (c.bool? "nlPensionZvwRegularFullYearSinglePayer").getD false

def assess (o0 : Opts) (c : HouseholdLine) : HRes :=
  let o := { o0 with year := c.year, pensionWithholding := pensionWithholdingProfile c }
  let y := ypFor c.year
  let ps := people o c
  let kids := c.children.map (·.age)
  let partner := ps.length == 2 && (c.married || !kids.isEmpty)
  let bank := ext c "nlBank"
  let other := ext c "nlOtherAssets"
  let debts := ext c "nlDebts"
  let box2Total := ext c "nlBox2"
  let gifts := eur c.charitable
  let kb := kinderbijslag kids (if o.june30 then { y with kbQ3 := y.kbQ1 } else y)
  let iackKids := kids.any (· < 12)
  match ps with
  | [p] =>
    let b3 := box3 bank other debts 1 y
    -- Wet IB5.25(1),(2),2025/2026: use lower proven actual return, floored at zero.
    let b3 := match provedActualBox3 c with
      | some actual => { b3 with voordeel := min b3.voordeel (p0 actual) }
      | none => b3
    let r0 := eval o p box2Total b3.voordeel 0 iackKids true
    let gd := giftDeduction gifts r0.vi
    let r := eval o p box2Total b3.voordeel gd iackKids true
    let k := kgb kids false r.vi b3.rg y
    { people := [r], payouts := [0], share2 := 100, share3 := 100, giftsOn1 := true, box3 := b3,
      giftDeduction := gd, kb, kgb := k, partner := false }
  | [p, q] =>
    if !partner then
      let b3a := box3 (half1 bank) (half1 other) (half1 debts) 1 y
      let b3b := box3 (half2 bank) (half2 other) (half2 debts) 1 y
      let ra0 := eval o p (half1 box2Total) b3a.voordeel 0 false true
      let rb0 := eval o q (half2 box2Total) b3b.voordeel 0 false true
      let ga := giftDeduction (half1 gifts) ra0.vi
      let gb := giftDeduction (half2 gifts) rb0.vi
      let ra := eval o p (half1 box2Total) b3a.voordeel ga false true
      let rb := eval o q (half2 box2Total) b3b.voordeel gb false true
      { people := [ra, rb], payouts := [0, 0], share2 := 50, share3 := 50, giftsOn1 := true,
        box3 := b3a, giftDeduction := ga + gb, kb, kgb := 0, partner := false }
    else
      let b3 := box3 bank other debts 2 y
      -- WetIB5.25(1),(2),(4),(5): lower proved JOINT return, at least zero,
      -- allocated "naar rato" by the same box3Shares ratio used below.
      let b3 := match provedActualBox3 c with
        | some actual => { b3 with voordeel := min b3.voordeel (p0 actual) }
        | none => b3
      -- art. 8.14a lid 1 c, lid 3: the partner with the lower arbeidsinkomen; equal: the older (then adult 1)
      let aiP := (eval o p 0 0 0 false false).ai
      let aiQ := (eval o q 0 0 0 false false).ai
      let iackP := iackKids && (aiP < aiQ || (aiP == aiQ && p.age ≥ q.age))
      let iackQ := iackKids && !iackP
      -- gift threshold on the joint verzamelinkomen before the persoonsgebonden aftrek (art. 6.39 lid 4)
      let viBefore := (eval o p box2Total 0 0 false false).vi + (eval o q 0 b3.voordeel 0 false false).vi
      let gd := giftDeduction gifts viBefore
      let try_ (s2 s3 : Int) (g1 : Bool) : HRes :=
        let b2p := box2Total * s2 / 100
        let (b3p, b3q) := box3Shares b3 s3
        let gp := if g1 then gd else 0
        let rp := eval o p b2p b3p gp iackP false
        let rq := eval o q (box2Total - b2p) b3q (gd - gp) iackQ false
        let pp := payout89 rp rq p.age y
        let pq := payout89 rq rp q.age y
        { people := [rp, rq], payouts := [pp, pq], share2 := s2, share3 := s3, giftsOn1 := g1, box3 := b3,
          giftDeduction := gd, kb, kgb := kgb kids true (rp.vi + rq.vi) b3.rg y, partner := true }
      if o.splitHalf then
        -- art. 2.17 lid 3: "voor de helft" when no choice is made
        let (h3p, h3q) := box3Shares b3 50
        let rp := eval o p (box2Total / 2) h3p (gd / 2) iackP false
        let rq := eval o q (box2Total - box2Total / 2) h3q (gd - gd / 2) iackQ false
        { people := [rp, rq], payouts := [payout89 rp rq p.age y, payout89 rq rp q.age y], share2 := 50, share3 := 50,
          giftsOn1 := false, box3 := b3, giftDeduction := gd, kb, kgb := kgb kids true (rp.vi + rq.vi) b3.rg y,
          partner := true }
      else
        -- WetIB2.17(2),(3),(5)(b),2025/2026: declared Box2 allocation has
        -- priority; the disposal route supplies50 when no choice was made.
        -- Valid input nlBox2AllocationPct is adult1's integer share0..100.
        let grid2 : List Int := match c.int? "nlBox2AllocationPct" with
          | some pct => [max 0 (min 100 pct)]
          | none => if box2Total = 0 then [50] else (List.range 21).map (fun (i : Nat) => (5 * (i : Int)))
        let grid3 : List Int := if b3.voordeel = 0 then [50] else (List.range 21).map (fun (i : Nat) => (5 * (i : Int)))
        let gridG : List Bool := if gd = 0 then [true] else [true, false]
        let cands := grid2.flatMap fun s2 => grid3.flatMap fun s3 => gridG.map fun g => try_ s2 s3 g
        -- WetIB2.17(2): the initial candidate must respect the declared choice too.
        let start2 := max 0 (min 100 ((c.int? "nlBox2AllocationPct").getD 50))
        cands.foldl (fun best h => if h.levy < best.levy then h else best) (try_ start2 50 true)
  | _ => { people := [], payouts := [], share2 := 0, share3 := 0, giftsOn1 := true, box3 := box3 0 0 0 1,
           giftDeduction := 0, kb := 0, kgb := 0, partner := false }

/-! ## Output (contract, euros with cents) -/

def jc (x : Int) : Json := Json.num ⟨x, 2⟩

def personJson (r : PRes) (payout : Int) : Json :=
  Json.mkObj [("box1", jc r.box1), ("box2", jc r.box2), ("box3", jc r.box3), ("verzamelinkomen", jc r.vi),
    ("arbeidsinkomen", jc r.ai), ("zelfstandigenaftrek", jc r.za), ("mkbWinstvrijstelling", jc r.mkb),
    ("persoonsgebondenAftrek", jc r.pga),
    ("taxBox1BeforeCredits", jc r.t1), ("taxBox2", jc r.t2), ("taxBox3", jc r.t3), ("premieVolksverzekeringen", jc r.prem),
    ("algemeneHeffingskorting", jc r.ahk), ("arbeidskorting", jc r.ak), ("iack", jc r.iack),
    ("ouderenkorting", jc r.ok), ("alleenstaandeOuderenkorting", jc r.aok),
    ("kortingIB", jc r.split.ib), ("kortingPremie", jc r.split.prem),
    ("incomeTaxDue", jc r.taxDue), ("premieDue", jc r.premDue), ("zvwBijdrage", jc r.zvw),
    ("payout89", jc payout)]

/-- The art. 8.9 verhoging raises the gecombineerde heffingskorting, so it is split like any korting (art. 8.3:
IB part in the ratio of the first-bracket tax rate to the combined rate; art. 8.4-8.6 the premium parts; round 15:
before, the whole payout was booked against the income tax). The AOW part only for an AOW-insured person (the
person's own korting has an AOW part). Returns (IB part, premium part). -/
def payoutParts (r : PRes) (pay : Int) (y : YP := y2025) : Int × Int :=
  let s := if r.aowAged then split 0 pay false y else split pay 0 (r.split.aow > 0 || r.split.total == 0) y
  (s.ib, pay - s.ib)

/-- Zorgtoeslag, berekeningsjaar 2026 (cents a year). Wet op de zorgtoeslag, text in force on 1 January 2026:
art. 2 lid 1 "Indien de normpremie voor een verzekerde in het berekeningsjaar minder bedraagt dan de standaardpremie
in dat jaar, heeft de verzekerde aanspraak op een zorgtoeslag ter grootte van dat verschil. Voor een verzekerde met
een partner wordt daarbij tweemaal de standaardpremie in aanmerking genomen"; lid 3: with a partner "4,289% van het
drempelinkomen, vermeerderd met 13,730% van het toetsingsinkomen voor zover dat boven het drempelinkomen uitgaat",
without a partner 1,912 % and 13,730 %; lid 5: the claim is set for each calendar month. Art. 1 lid 1 f: the
drempelinkomen is 108 % of twelve times the January monthly amount of Wet minimumloon art. 8 lid 1 b (€ 2.294,40 per
1 January 2026): € 29.735,424. Standaardpremie 2026: € 2.119 (Regeling vaststelling standaardpremie en
bestuursrechtelijke premies 2026 art. 1). Art. 3 lid 1: no claim where the rendementsgrondslag of Wet IB 2001
art. 5.3 at the start of the year exceeds € 146.011, or € 184.633 jointly with a full-year partner. Toetsingsinkomen
(Awir art. 7-8): the verzamelinkomen, of both partners together. Awir art. 14 lid 1, 4, 5: granted on application,
rounded to whole euros, not granted below € 24. Read only where the household states the application
(`nlZorgtoeslagClaimed`); both adults are taken as insured. -/
def zorgtoeslag26 (partner : Bool) (vi rg : Int) : Int :=
  if rg > (if partner then 18463300 else 14601100) then 0 else
  -- thousandths of a euro
  let drempel : Int := 29735424
  let over : Int := max 0 (vi * 10 - drempel)
  let norm : Int := ((if partner then 4289 else 1912) * drempel + 13730 * over) / 100000
  let yr : Int := max 0 ((if partner then 2 else 1) * 2119000 - norm)
  let month : Int := (yr + 6000) / 12000
  if 12 * month < 24 then 0 else 12 * month * 100
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard zorgtoeslag26 false 2500000 0 == 154800 ∧ zorgtoeslag26 false 2500000 14601200 == 0
  ∧ zorgtoeslag26 false 3500000 0 == 82800 ∧ zorgtoeslag26 true 3500000 0 == 224400 ∧ zorgtoeslag26 false 5000000 0 == 0

def outJson (o : Opts) (c : HouseholdLine) : Json :=
  let h := assess o c
  let y := ypFor c.year
  let rows := h.people.zip h.payouts
  let it := rows.foldl (fun a (r, pay) => a + r.taxDue - (payoutParts r pay y).1) 0
  let soc := rows.foldl (fun a (r, pay) => a + r.premDue + r.zvw - (payoutParts r pay y).2) 0
  let ztClaimed := c.year == 2026 && (c.bool? "nlZorgtoeslagClaimed").getD false
  let zt : Int := if ztClaimed then zorgtoeslag26 h.partner (h.people.foldl (fun a r => a + r.vi) 0) h.box3.rg else 0
  let ben := h.kb + h.kgb + zt
  let unsup : List String :=
    (if (TaxKernel.K.«adults».arr c.raw).toList.any (fun a => ibKortingScopeOf a != 2) then
      ["non-resident adult (Wet IB 2001 art. 2.7 lid 1): no heffingskorting voor de inkomstenbelasting, or only its arbeidskorting/IACK part for an EU/EEA/Swiss/BES resident who is not kwalificerend; premium part kept; art. 7.6 box 3 scope and final dividendbelasting not read"] else []) ++
    (if c.interest + c.dividends + c.capitalGains + c.rentalIncome ≠ 0 && (c.int? "nlBank").isNone
        && (c.int? "nlOtherAssets").isNone then
      ["box 3 taxes a deemed return on wealth at 1 January (Wet IB art. 5.2), not interest/dividends/gains/rent: "
        ++ "give nlBank, nlOtherAssets, nlDebts (euros) to tax it; the flows given are not taxed here"] else []) ++
    (if c.adults.length > 2 then ["more than 2 adults"] else []) ++
    [if ztClaimed then "huurtoeslag, kinderopvangtoeslag not modelled"
     else "toeslagen (zorgtoeslag, huurtoeslag, kinderopvangtoeslag) not modelled"] ++
    (if (provedActualBox3 c).isSome then [] else
      ["box-3 tegenbewijs (actual return lower than deemed) not modelled"]) ++
    ["starters' zelfstandigenaftrek, jonggehandicaptenkorting, groene beleggingen, lijfrente jaarruimte not modelled"]
  Json.mkObj [("id", Json.str c.id), ("country", Json.str "NL"), ("currency", Json.str "EUR"),
    ("incomeTax", jc it), ("surtaxes", Json.mkObj []), ("localIncomeTax", jc 0),
    ("employeeSocial", jc soc), ("benefits", jc ben),
    ("detail", Json.mkObj [
      ("partners", Json.bool h.partner),
      ("persons", Json.arr (rows.map fun (r, pay) => personJson r pay).toArray),
      ("CGTC", jc (h.people.foldl (fun a r => a + r.box1) 0)),
      ("CGITLETC", jc (h.people.foldl (fun a r => a + r.t1) 0)),
      ("TC", jc (h.people.foldl (fun a r => a + min r.split.ib (r.t1 + r.t2 + r.t3)) 0)),
      ("premieVolksverzekeringenDue", jc (h.people.foldl (fun a r => a + r.premDue) 0)),
      ("zvwBijdrage", jc (h.people.foldl (fun a r => a + r.zvw) 0)),
      ("kinderbijslag", jc h.kb), ("kindgebondenBudget", jc h.kgb), ("zorgtoeslag", jc zt),
      ("box3", Json.mkObj [("rendementsgrondslag", jc h.box3.rg), ("grondslag", jc h.box3.grondslag),
         ("voordeel", jc h.box3.voordeel),
         -- WetIB5.2/10.6ter; official2026 provisional publication, cited in Years.y2026.
         ("rateBasis", Json.str (if c.year == 2026 then "provisional annual projection" else "year parameters")),
         ("finalBankDebtRatesKnown", Json.bool (c.year != 2026))]),
      ("giftenaftrek", jc h.giftDeduction),
      ("shareBox2Adult1Pct", Json.num ⟨h.share2, 0⟩), ("shareBox3Adult1Pct", Json.num ⟨h.share3, 0⟩),
      ("giftsOnAdult1", Json.bool h.giftsOn1),
      ("employeePensionContributions", jc ((people o c).foldl (fun a p => a + p.pensionContrib) 0)),
      ("loonheffingAnnual", Json.arr ((people o c).map fun p =>
          if decide (p.age ≥ aowAge) || p.pension != (0 : Int) || p.winst != (0 : Int) then Json.null
          else match lbAnnualMonthly (p.loon / 100) (lbFor c.year) with | some v => jc v | none => Json.null).toArray),
      ("mode", Json.str (if o.oecd then "oecd" else if o.bandSum then "band-sum" else "statute"))]),
    ("unsupported", Json.arr (unsup.map Json.str).toArray)]

end NLTax26
