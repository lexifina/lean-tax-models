import CyGlobal.Y2026.PitLine
import TaxKernel.Global2.MultiYear
import TaxKernel.WellFormed

/-! # Cyprus 2026: corporate income tax (1200) and the defence contribution on dividends (1100)

* Law 244(I)/2025 replaces in ITL Second Schedule para (2) "12,5%" with "15%" from tax year 2026 (research cy.json
  entry 2, A). Withholding on royalties paid to non-residents: not read (C).
* SDC Law 117(I)/2002 art. 3 (1) (α) as replaced by Law 245(I)/2025 from 1 January 2026: dividends 5 % (17 % stays for
  six years on distributions of profits of years before 2026: an income line carries no profit year, so 5 % is
  applied and the case noted). SDC interest is charged under art. 3Β; the current 2026 consolidation has no rent SDC charge. Extra interest income remains uncomputed.
Builder 3. -/

namespace CyGlobal.Y2026
open TaxKernel TaxKernel.Global R5Common Lean

def eft26 : CorpRegime := { CyGlobal.eft with sched := Schedule.flat 1500 }

-- provenance: property (well-formedness of the parameter record)
theorem eft26_valid : TaxKernel.Global.CorpRegime.wf eft26 = true := by decide

/-- ITL s. 21 royalty withholding 10 %, unchanged in the ITL consolidation of 30.10.2026 (history to 47(Ι)/2025; the 2025-26
reform laws do not touch it): reviewer R2 cy 3, A (builder B2). Dividends and interest (SDC s. 3(2)) were not re-read for 2026:
left out, grade C note. -/
def whtNonResident26 : Wht :=
  { CyGlobal.whtNonResident with
    rules := (CyGlobal.whtNonResident.rules.filter (fun r => r.kind == .royalty || r.kind == .services)).map fun r =>
      { r with statute := r.statute ++ (if r.kind == .services then "; carried forward, 2026 unverified" else "; 2026: unchanged in the ITL consolidation of 30.10.2026 (reviewer R2 cy 3, A)") } }

-- provenance: property (well-formedness of the parameter record)
theorem whtNonResident26_valid : TaxKernel.Global.Wht.wf whtNonResident26 = true := by decide

/-- Employer contributions 2026: the applied SI rate is 8,8 %. The Social Insurance Department employer notice of December 2025, under Contributions
Regulations 8(1)-(2) and Social Insurance Law art. 20, says "Ανώτατο όριο για μηνιαίους εργοδοτούμενους: €5.742
από 1/1/2026" and "Ανώτατο όριο για εβδομαδιαίους εργοδοτούμενους: €1.325 από 5/1/2026". The annual proxy
for evenly paid monthly wages is 12 × €5.742 = €68.904; 52 weekly ceilings total €68.900. Pay frequency and
irregular payment weeks are not inputs. GHS employer 2,90 % applies to each employee wage without the personal €180.000 cap (GHS Law art. 19(1)(β), (4)(α); held CyLaw text and SHA256 in CyGlobal/Social.lean).
Official URL: https://www.mlsi.gov.cy/mlsi/sid/sidv2.nsf/All/8477F2B7998AD8F1C2258D6800300FC5?OpenDocument
Held body SHA256 6c2322d943ac8f058d3b02cb06ffe6e50086dbba8bacacb5f694efce308954ba. -/
def siCeiling26 : Int := CYTax26.siEmployeeCeiling26 / 100

def social26 : Family :=
  { CyGlobal.social with
    run := fun _ g _ => CyGlobal.employerContributions
      "SIL 59(Ι)/2010 art. 5(1)(στ) (8,8 % applied; 8,9 % printed); Contributions Regulations 8(1)-(2), SIL art. 20; SID December 2025 notice: €5.742 monthly from 1.1.2026, €1.325 weekly from 5.1.2026; €68.904 is the evenly monthly annual proxy"
      "GHS Law 89(Ι)/2001 art. 19(1)(β) (2,90 %), (4)(α) (personal €180.000 cap excludes employer); 2026"
      "Termination of Employment Law 24/1967 art. 24, 25(2)(α) and Regulations (1,2 %); SID Dec 2025 notice (€5.742/mo = €68.904 annual proxy); 2026"
      "HRDA Law 125(Ι)/1999 art. 20(1)-(2) and Κ.Δ.Π. 128/2026 reg. 5(1) (0,5 %); SID Dec 2025 notice (€68.904 annual proxy); 2026"
      "Social Cohesion Fund Laws of 2002-2003 (2,0 %, uncapped; businessincyprus.gov.cy & SID notices); 2026"
      siCeiling26 g }

def corporate26 : Family :=
  corpFamily "1200 εταιρικός φόρος" (fun _ => eft26) (fun _ => "ITL 118(Ι)/2002 s. 29(2) and Second Schedule para (2) as amended by Law 244(I)/2025 (15 % from tax year 2026), s. 8(20) (dividends exempt)") whtNonResident26

/-- CGT Law 52/1980 s. 5 as amended by Ν. 242(Ι)/2025 (in force 1.1.2026; cylaw text read by reviewer R2 cy 1, A; builder B2):
€30.000 general (s. 5(1)), €150.000 for a main residence (s. 5(2)), and only the larger of the two (s. 5(2)(v)); rate 20 % (s. 4). -/
def cgtGeneral26 : Int := 30000
def cgtMainHome26 : Int := 150000

def cgtGain (d : Disposal) : Int := d.proceeds - d.cost - d.costs

/-- The taxable gain of the line's immovable-property disposals: the main-home exemption or the general one, the larger. -/
def cgtTaxable26 (ds : List Disposal) : Int :=
  let home := isum (ds.map fun d => if d.mainHome then pos (cgtGain d - cgtMainHome26) else cgtGain d)
  min (pos home) (pos (isum (ds.map cgtGain) - cgtGeneral26))

def cgt26Charges (g : CanonGlobal) : List Charge :=
  let props := g.disposals.filter (·.kind.isRealEstate)
  if g.entity == .company || props.isEmpty then [] else
  [charge .pit "Φόρος Κεφαλαιουχικών Κερδών" (isum (props.map cgtGain)) (fun _ => cgtTaxable26 props)
     (fun x => divR .down (2000 * x) BP) (event := "immovable property")
     (statute := "CGT Law 52/1980 s. 4 (20 %), s. 5(1) (€30.000), s. 5(2) (main home €150.000; only the larger exemption, proviso (v)) as amended by Ν. 242(Ι)/2025 from 1.1.2026")]

def capital26 : Family :=
  { CyGlobal.capital with
    run := fun args g _ =>
      if g.entity == .company then [] else
      -- SDC Law 117(I)/2002 art. 2 & 3(1)(α): only resident and domiciled individuals bear SDC.
      let dom := !args.contains "--non-dom" && !CYTax26.boolOf g.household.raw "cyNonDom" && !CYTax26.allNonResidentCy g.household.raw
      let div := CyGlobal.incomesOf g .dividend
      -- SDC Law 117(I)/2002 art. 3(1)(α) proviso (ii) as replaced by Law 245(I)/2025 (from 2026-01-01):
      -- dividends from a CY-resident company ("από εταιρεία κάτοικο της Δημοκρατίας") within 6 years of
      -- 2026-01-01 out of profits of tax years up to and including 2025 bear 17 % (`dividendsFromPre2026Profits`,
      -- absent = 0). Household dividends are computed in CYTax26.sdc; any remaining pre-2026 amount applies here.
      let domesticDiv := isum ((g.incomes.filter (fun x => x.kind == .dividend && !x.foreign)).map (·.amount))
      let key := pos ((g.household.int? "dividendsFromPre2026Profits").getD 0)
      let rem := pos (key - pos g.household.dividends)
      let pre := min (pos domesticDiv) rem
      if dom && div ≠ 0 then
        (if div - pre ≠ 0 then
        [charge .pit "Έκτακτη εισφορά για την άμυνα (μερίσματα)" (div - pre) pos (fun x => divR .down (500 * x) BP) (event := "dividends")
           (statute := "SDC Law 117(Ι)/2002 s. 3(1)(α) as replaced by Law 245(I)/2025 (5 % from 2026-01-01)")] else []) ++
        (if pre > 0 then
        [charge .pit "Έκτακτη εισφορά για την άμυνα (μερίσματα από κέρδη έως το 2025)" pre pos (fun x => divR .down (1700 * x) BP) (event := "dividends of pre-2026 profits")
           (statute := "SDC Law 117(Ι)/2002 s. 3(1)(α) proviso (ii) as replaced by Law 245(I)/2025: 17 % on dividends paid within 6 years of 2026-01-01 out of profits of tax years up to and including 2025")] else []) ++ cgt26Charges g
      else cgt26Charges g }

def families26 : List Family := [corporate26]
def capitalFamilies26 : List Family := [capital26]

def unsupported26 (g : CanonGlobal) : List String :=
  (if g.entity == .company then ["Φόρος παρακράτησης (μη κάτοικοι) on dividends and interest (SDC s. 3(2) (a1), (b1)): 2026 not modelled (grade C)"] else [])
  ++ (if g.entity == .company && (g.company.dividendsReceived ≠ 0 || CyGlobal.incomesOf g .dividend ≠ 0) then
    ["SDC on company dividends: conditional domestic and foreign receipts are uncomputed (Law 117(I)/2002 art. 3(1)(β),(γ))"] else [])
  ++ (if g.entity != .company && (g.household.adults.any (fun x => x.selfEmployment > 0) ||
      g.incomes.any (fun x => x.kind == .selfEmployment && x.amount > 0)) then
    ["HRDA fee for self-employed from 6 April 2026: insurable-earnings ceiling and earning period not computed (Κ.Δ.Π. 128/2026 regs. 5(3), 11)"] else [])
  ++ (if g.entity != .company && CyGlobal.incomesOf g .interest ≠ 0 then
    ["SDC on extra interest income: 2026 not modelled (art. 3Β)"] else [])
  ++ (if g.entity != .company && (CyGlobal.incomesOf g .dividend ≠ 0 || (g.household.dividends ≠ 0 && (g.household.int? "dividendsFromPre2026Profits").isNone)) then
    ["SDC on dividends: 5 %; distributions of pre-2026 profits from a CY-resident company stay at 17 % for six years (SDC Law 117(I)/2002 art. 3(1)(α) proviso (ii)): supply dividendsFromPre2026Profits"] else [])
  ++ (if g.entity != .company && g.disposals.any (·.kind.isRealEstate) then ["CGT 2026: the lifetime exemption taken as unused; cost indexation (s. 6) not applied; the €50.000 for a farmer's agricultural land (s. 5(1)) not applied (occupation not an input); a main home taken as meeting s. 5(2) (five years' own use, up to 1,5 dekar)"] else [])
  ++ (if g.entity != .company && g.disposals.any (·.kind.isShares) then ["gains on shares are outside CGT unless the company holds Cypriot immovable property (s. 2): not computed; s. 5(3A) (2026: listed on a non-regulated market, €50.000 a year) not computed"] else [])
  ++ ["PIT 2026 (1.x copy): dependant and child reliefs of the 2026 reform not re-read"]

/- Guards: CIT 15 % on 1 000 000 (12,5 % in 2025); SDC on 10 000 of dividends 500 (1 700). The PIT: 60 000 of wages
taxed on the 2026 scale gives less tax than the 2025 line (the bands are wider). -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard eft26.citTax { profit := 1000000 } == 150000 && CyGlobal.eft.citTax { profit := 1000000 } == 125000
#guard (capital26.run [] { id := "t", household := { id := "t" }, incomes := [{ kind := .dividend, amount := 10000 }] } []).map (·.due) == [500]
#guard (capital26.run [] { id := "t", household := { id := "t", raw := Json.mkObj [("dividendsFromPre2026Profits", (4000 : Nat))] }, incomes := [{ kind := .dividend, amount := 10000 }] } []).map (·.due) == [300, 680]
#guard (capital26.run [] { id := "t", household := { id := "t", raw := Json.mkObj [("dividendsFromPre2026Profits", (99999 : Nat))] }, incomes := [{ kind := .dividend, amount := 10000 }] } []).map (·.due) == [1700]
#guard (CYTax26.sdc { year := 2026 } { d := 10000000 }).1 == 500000
#guard (CYTax26.sdc { year := 2026 } { d := 10000000, dPre26 := 10000000 }).1 == 1700000
#guard (CYTax26.sdc { year := 2026 } { d := 10000000, dPre26 := 4000000 }).1 == 980000
#guard (CYTax26.sdc { year := 2026, nonDom := true } { d := 10000000, dPre26 := 10000000 }).1 == 0
#guard (CYTax26.sdc { year := 2025 } { d := 10000000 }).1 == 1700000
#guard (capital26.run [] { id := "t", household := { id := "t", raw := Json.mkObj [("cyNonDom", true), ("dividendsFromPre2026Profits", (10000 : Nat))] }, incomes := [{ kind := .dividend, amount := 10000 }] } []).isEmpty
#guard (capital26.run [] { id := "t", household := { id := "t", raw := Json.mkObj [("adults", Json.arr #[Json.mkObj [("resident", false)]]), ("dividendsFromPre2026Profits", (10000 : Nat))] }, incomes := [{ kind := .dividend, amount := 10000 }] } []).isEmpty
def j60 : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", (60000 : Nat))]])]
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard jsonIncomeTax (pitLine26 [] j60) < jsonIncomeTax (CyGlobal.pitLine [] j60)
def j18 : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", (18000 : Nat))]])]
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard jsonIncomeTax (pitLine26 [] j18) == jsonIncomeTax (CyGlobal.pitLine [] j18)

def evidence : String :=
  "ITL Second Schedule para 1 (γ) from tax year 2026 (Law 244(I)/2025 art. 24): 0 % to 22 000, 20 / 25 / 30 / 35 % at 32 000 / 42 000 / 72 000 (A); SDC on dividends 5 % (Law 245(I)/2025); dependant and child reliefs of the reform, SI/GESY 2026 not re-read (B); 1.x copy CYTax26 + build/b3/cy_patch26.py (copy check diff=0)"


def gd (ds : List Disposal) : CanonGlobal := { id := "t", household := { id := "t" }, disposals := ds }
def mh (gain : Int) : Disposal := { kind := .home, proceeds := 300000 + gain, cost := 300000, mainHome := true }
def oh (gain : Int) : Disposal := { kind := .home, proceeds := 300000 + gain, cost := 300000, mainHome := false }
-- main home, gain 200 000: 2026 50 000 taxable, 10 000 (2025 rule: 200 000 - 85 430 - 17 086, 19 496)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (capital26.run [] (gd [mh 200000]) []).map (·.due) == [10000]
-- 2025 after the proviso (v) fix (builder B3, CY 2025-FIX-1): 20 % of 114 570 (was 19 496 with both exemptions)
#guard (CyGlobal.capital.run [] (gd [mh 200000]) []).map (·.due) == [22914]
-- other property, gain 100 000: 2026 14 000 (2025: 16 582); the general exemption moved: 30 000 -> 0 in 2026, 2 582 in 2025
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (capital26.run [] (gd [oh 100000]) []).map (·.due) == [14000]
#guard (CyGlobal.capital.run [] (gd [oh 100000]) []).map (·.due) == [16582]
#guard (capital26.run [] (gd [oh 30000]) []).map (·.due) == [0]
#guard (capital26.run [] (gd [oh 30010]) []).map (·.due) == [2]
#guard (CyGlobal.capital.run [] (gd [oh 30000]) []).map (·.due) == [2582]
-- main home 140 000 and other 20 000: main-home exemption 20 000 taxable vs general 130 000: 4 000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (capital26.run [] (gd [mh 140000, oh 20000]) []).map (·.due) == [4000]

-- royalty withholding 10 % in both years
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard whtNonResident26.amount { kind := .royalty, amount := 1000 } == 100
#guard CyGlobal.whtNonResident.amount { kind := .royalty, amount := 1000 } == 100
#guard whtNonResident26.rules.length == 2
#guard whtNonResident26.amount { kind := .services, amount := 1000 } == 100
#guard CyGlobal.whtNonResident.amount { kind := .services, amount := 1000 } == 100

-- SI/Redundancy/HRDA ceiling moved: €100.000 of wages in 2026 (cap €68.904) vs 2025 (cap €66.612); below both ceilings equal; age 65 omits SI only
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard isum ((social26.run [] { id := "t", household := { id := "t", adults := [{ wages := 100000 }] } } []).map (·.due)) == 12135
#guard isum ((CyGlobal.social.run [] { id := "t", household := { id := "t", adults := [{ wages := 100000 }] } } []).map (·.due)) == 11894
#guard isum ((social26.run [] { id := "t", household := { id := "t", adults := [{ wages := 100000, age := 65 }] } } []).map (·.due)) == 6071
#guard isum ((CyGlobal.social.run [] { id := "t", household := { id := "t", adults := [{ wages := 100000, age := 65 }] } } []).map (·.due)) == 6032
#guard (social26.run [] { id := "t", household := { id := "t", adults := [{ wages := 50000 }] } } []).map (·.due) == (CyGlobal.social.run [] { id := "t", household := { id := "t", adults := [{ wages := 50000 }] } } []).map (·.due)

end CyGlobal.Y2026

-- B5 statute tests: begin (euros, 2026; expected values by arithmetic from the anchored exemptions (Anchors.lean) and the quoted provisions; not the model's output)
-- provenance: statute (Capital Gains Tax Law 52/1980 s. 5 (1) as amended for 2026: lifetime exemption €30.000, via anchor anchor_CyGlobal_Y2026_cgtGeneral26; s. 5 (2): main residence €150.000, via anchor anchor_CyGlobal_Y2026_cgtMainHome26; only the larger exemption applies): gains 25 000 / 100 000 on other property, 100 000 / 200 000 on the main home
#guard CyGlobal.Y2026.cgtTaxable26 [{ kind := .realEstate, proceeds := 125000, cost := 100000, mainHome := false }] == 0
#guard CyGlobal.Y2026.cgtTaxable26 [{ kind := .realEstate, proceeds := 200000, cost := 100000, mainHome := false }] == 70000
#guard CyGlobal.Y2026.cgtTaxable26 [{ kind := .realEstate, proceeds := 200000, cost := 100000, mainHome := true }] == 0
#guard CyGlobal.Y2026.cgtTaxable26 [{ kind := .realEstate, proceeds := 300000, cost := 100000, mainHome := true }] == 50000
-- B5 statute tests: end

/- O5B statute tests (2026). SDC Law 117(I)/2002 art. 3(1)(α) as replaced by Law 245(I)/2025
("σε ποσοστό πέντε τοις εκατό (5%)"; proviso (ii): pre-2026 profits of a resident company "δεκαεπτά τοις εκατό (17%)",
law/sdc_117_2002_cylaw_20261119.txt lines 119-124). Dividends 37 481, none pre-2026: 5 % = 1 874,05 -> 1 874.
Dividends 37 481 of which 12 345 pre-2026: 17 % x 12 345 = 2 098,65 -> 2 098; 5 % x 25 136 = 1 256,80 -> 1 256.
CGT Law 52/1980 s. 4 ("φόρος κατά συντελεστήν είκοσι τοις εκατόν", law/cgt_2025-04-19.txt line 334), s. 5(1) €30 000
(2026): other property gain 123 457: 20 % x 93 457 = 18 691,40 -> 18 691. -/
-- provenance: statute (SDC Law 117(I)/2002 art. 3(1)(α) and proviso (ii) as replaced by Law 245(I)/2025; CGT Law 52/1980 s. 4, s. 5(1))
#guard (CyGlobal.Y2026.capital26.run [] { id := "t", household := { id := "t" }, incomes := [{ kind := .dividend, amount := 37481 }] } []).map (·.due) == [1874]
-- provenance: statute (SDC Law 117(I)/2002 art. 3(1)(α) proviso (ii), 17 % on pre-2026 profits)
#guard (CyGlobal.Y2026.capital26.run [] { id := "t", household := { id := "t", raw := Lean.Json.mkObj [("dividendsFromPre2026Profits", (12345 : Nat))] }, incomes := [{ kind := .dividend, amount := 37481 }] } []).map (·.due) == [1256, 2098]
-- provenance: statute (CGT Law 52/1980 s. 4 20 %, s. 5(1) €30 000 from 2026)
#guard (CyGlobal.Y2026.capital26.run [] { id := "t", household := { id := "t" }, disposals := [{ kind := .realEstate, proceeds := 223457, cost := 100000 }] } []).map (·.due) == [18691]
