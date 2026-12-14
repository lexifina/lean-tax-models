import MnGlobal.Sub
import MnGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Mongolia 2025 & 2026: value added tax (5111); excise tax and fuel tax (5121)

Sources (all held official texts, unchanged on 2025 and 2026 except as dated):
* Law on Value Added Tax of 9 July 2015 (restated, lawId=11227, `mn/law/mn_vat2015_legalinfo.txt`,
  `mongolia-law.git` commit `fde23fa30661`): arts. 4.1.8, 5.2, 13.6 (50m MNT threshold in 2025-2026;
  2026-06-26 change to 400m applies from 2027-01-01 only); art. 11.1 (10 %); arts. 11.2, 12.1 (exports 0 %);
  arts. 11.3-11.4 (petrol/diesel 0-10 % Gov. Res. not read); arts. 13.1, 13.5 (exemptions).
* Law on Excise Tax of 29 June 2006 (lawId=434, `mn/law/mn_excise2006_legalinfo434.html`,
  `mongolia-law.git` commit `fde23fa30661`, `law/2006/434/zuil-6.md` SHA-256
  `6bc92305bbeeac161a29dbcd03b1399faf6e4349dbede2854b9391ad890f2254`, `zuil-7.md` SHA-256
  `bf91386c42f23714955b1e8cbe50310a8177715f55dad37b74f42b855983dbb2`):
  - art. 6.1.1 (2025-2026 column): vodka/spirits 3,900 / 7,700 / 10,440 / 11,500 / 34,450 MNT/L;
    cognac/whisky/rum/gin 9,600 / 19,200 / 26,100 / 28,700 / 44,000 MNT/L.
  - art. 6.1 table (column "2020 он ба түүнээс хойш"): industrial domestic milk spirit 350 MNT/L (item 3);
    wine <35 % 870 / >=35 % 7,830 MNT/L (item 4); beer 350 MNT/L (item 5); cigarettes 4,180 MNT/100 sticks (item 6);
    loose/pipe tobacco ("Дүнсэн болон түүнтэй адилтгах задгай тамхи") 3,130 MNT/kg (item 7).
  - art. 7.1.1 (domestic exports exempt), 7.1.2 (home-distilled personal milk spirit exempt),
    7.1.3 (snuff tobacco exempt from item 7 specific duty), 7.1.4 (approved passenger allowance exempt).
  - art. 6.11 (added 2026-07-02): 30 % ad valorem on imported cigarettes and loose tobacco, 20 % on imported snuff.
  - arts. 6.1 items 8-9, 6.2, 6.7 (variable fuel excise set by Government within statutory bands: Gov. Res. not read).
* Law on Petrol and Diesel Fuel Tax (Автобензин, дизелийн түлшний албан татварын тухай хууль, 1995-06-02,
  effective 1995-06-06, lawId=28; General Tax Law art. 7.2.5; `mongolia-law.git` commit `fde23fa30661`,
  `law/1995/28/zuil-6.md` SHA-256 `6a05ab2146180316d675d179fd678f6d258a5e6db1cb6a6d068b1176dc4896b6`,
  unchanged in 2025 & 2026):
  - art. 6: per metric tonne (1,000 kg): petrol <=90 octane 20,350 MNT/t; petrol >90 octane 25,700 MNT/t;
    diesel (winter/summer) 2,140 MNT/t. Modelled only when exact `massG > 0` (and octane sub for petrol) is given.
-/

namespace MnGlobal.Consumption
open TaxKernel TaxKernel.Global

/-- VAT Law (2015) arts. 4.1.8, 5.2 ("50 сая ба түүнээс дээш төгрөгт хүрсэн" = >= 50,000,000) and
art. 13.6 ("50 саяас доош" = < 50,000,000 exempt). Since `Vat.net` exempts `turnover ≤ threshold`,
`threshold := 49999999` gives exempt for `≤ 49,999,999` and taxable for `≥ 50,000,000`. -/
def vat : Vat :=
  { name := "Value added tax", standard := 1000, threshold := 49999999,
    classOf := fun gd => match gd with
      | .financial | .insurance | .rent | .education | .health | .transport | .gas => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "Law on VAT 2015 art. 11.1 (10 %), 5.2 and 13.6 (50 million tugrik in 2025-2026), 13.1, 13.5"

/-- Law on Excise Tax 2006 art. 6.1 and 6.1.1 (2025-2026 column): tugrik per litre or stick; bands [X, Y) as `minAbvBp := X - 1`,
`maxAbvBp := Y - 1`. Sub-specific rules first (`firstOnly`). -/
def mnExcise : List ExciseRule :=
  let sp (sub nm : String) (lo hi r : Int) : ExciseRule :=
    { good := .spirits, sub := sub, name := nm, perUnitNum := r, minAbvBp := lo - 1, maxAbvBp := hi - 1,
      statute := s!"Law on Excise Tax 2006 art. 6.1.1 (2025-2026 column): {r} tugrik per litre" }
  [sp "whisky" "Excise tax (cognac, whisky, rum, gin)" 0 2500 9600, sp "whisky" "Excise tax (cognac, whisky, rum, gin)" 2500 3400 19200,
   sp "whisky" "Excise tax (cognac, whisky, rum, gin)" 3400 3600 26100, sp "whisky" "Excise tax (cognac, whisky, rum, gin)" 3600 4000 28700,
   sp "whisky" "Excise tax (cognac, whisky, rum, gin)" 4000 100001 44000,
   sp "" "Excise tax (vodka and other spirits)" 0 2500 3900, sp "" "Excise tax (vodka and other spirits)" 2500 3400 7700,
   sp "" "Excise tax (vodka and other spirits)" 3400 3600 10440, sp "" "Excise tax (vodka and other spirits)" 3600 4000 11500,
   sp "" "Excise tax (vodka and other spirits)" 4000 100001 34450,
   { good := .wine, name := "Excise tax (wine)", perUnitNum := 870, maxAbvBp := 3499,
     statute := "Law on Excise Tax 2006 art. 6.1 table item 4: wine below 35 %, 870 tugrik per litre" },
   { good := .wine, name := "Excise tax (wine)", perUnitNum := 7830, minAbvBp := 3499,
     statute := "Law on Excise Tax 2006 art. 6.1 table item 4: wine 35 % and above, 7 830 tugrik per litre" },
   { good := .beer, name := "Excise tax (beer)", perUnitNum := 350,
     statute := "Law on Excise Tax 2006 art. 6.1 table item 5: 350 tugrik per litre" },
   { good := .cigarettes, name := "Excise tax (cigarettes)", perUnitNum := 4180, perUnitDen := 100,
     statute := "Law on Excise Tax 2006 art. 6.1 table item 6: 4 180 tugrik per 100 sticks" }]

/-- Law on Excise Tax (2006-06-29, lawId=434, mongolia-law.git commit fde23fa30661):
arts. 6.1 table items 3 & 7 (industrial domestic milk spirit 350 MNT/L; loose/pipe tobacco 3,130 MNT/kg
whenever `good == .tobaccoOther` and `massG > 0` without requiring a custom sub-flag) and arts. 7.1.1-7.1.4
(domestic exports, home personal milk distillate, snuff exemption, approved passenger allowance).
For imported tobacco in 2026 on/after 2026-07-02 (or undated 2026), art. 6.11 added 30 % (20 % snuff)
ad valorem on import customs value, so imported tobacco on 2026 is left out and flagged in `unsupported`. -/
def mnClassifiedDuty2025 (g : CanonGlobal) (s : Spend) (x : SpendX) : Option Int :=
  if (g.year != 2025 && g.year != 2026) || s.amount < 0 then none else
  let alcoholOrTobacco := s.good == .beer || s.good == .wine || s.good == .spirits ||
    s.good == .cigarettes || s.good == .tobaccoOther
  let hasQty := s.quantity > 0 || (s.good == .tobaccoOther && x.massG > 0)
  if !hasQty then none
  else if alcoholOrTobacco && MnGlobal.MnSub.ofText x.sub == MnGlobal.MnSub.«mnDomesticExport» && !x.imported then some 0
  else if alcoholOrTobacco && MnGlobal.MnSub.ofText x.sub == MnGlobal.MnSub.«mnApprovedPassengerAllowance» && x.imported then some 0
  else if s.good == .spirits && MnGlobal.MnSub.ofText x.sub == MnGlobal.MnSub.«mnPersonalHomeMilkAlcohol» && !x.imported then some 0
  else if s.good == .spirits && MnGlobal.MnSub.ofText x.sub == MnGlobal.MnSub.«mnIndustrialMilkAlcohol» && !x.imported then
    some (divR .down (s.quantity * 350) 1000)
  else if s.good == .tobaccoOther && x.massG > 0 then
    let preJul26 := g.year == 2025 || !x.imported || (x.date != TaxKernel.Global.DateIn.absent && x.date.text < "2026-07-02")
    if !preJul26 then none
    else if MnGlobal.MnSub.ofText x.sub == MnGlobal.MnSub.«mnSnuff» || MnGlobal.MnSub.ofText x.sub == MnGlobal.MnSub.«snuff» then some 0
    else if MnGlobal.MnSub.ofText x.sub == MnGlobal.MnSub.unstated || MnGlobal.MnSub.ofText x.sub == MnGlobal.MnSub.«mnLooseTobacco» then some (divR .down (x.massG * 3130) 1000)
    else none
  else none

def mnClassifiedCharges2025 (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s, x) =>
    match mnClassifiedDuty2025 g s x with
    | some due =>
        let b := if s.good == .tobaccoOther && x.massG > 0 then x.massG else s.quantity
        [charge .excise "Excise tax (classified products)" b id (fun _ => due)
          (event := if s.good == .tobaccoOther then "loose tobacco (art. 6.1.7)" else "classified taxable event")
          (bearer := .consumer)
          (statute := "Law on Excise Tax 2006 (lawId=434) arts. 6.1 items 3, 7 and 7.1.1-7.1.4 (2025-2026: industrial domestic milk spirit 350 MNT/L; loose tobacco 3,130 MNT/kg; domestic exports, home personal milk distillate, snuff and approved passenger allowance exempt; 2026-07-02 import ad valorem art. 6.11 excluded)")]
    | none => ((mnExcise.filter (fun r => r.appliesTo g.year s x)).take 1).map
        (fun r => r.toCharge g.year s x)

/-- Law on Petrol and Diesel Fuel Tax (Автобензин, дизелийн түлшний албан татварын тухай хууль, 1995-06-02,
lawId=28, General Tax Law art. 7.2.5; `mongolia-law.git` commit `fde23fa30661`, `law/1995/28/zuil-6.md`):
fixed tax per metric tonne (1,000,000 g): petrol <=90 RON 20,350 MNT/t; petrol >90 RON 25,700 MNT/t;
diesel 2,140 MNT/t. Computed only when exact `massG > 0` (and octane sub for petrol) is given; density
and octane are never guessed. Separate from Law 434 variable fuel excise (Gov. Res. not read). -/
def mnFuelTaxDuty (s : Spend) (x : SpendX) : Option (String × Int) :=
  if s.amount < 0 || x.massG <= 0 then none
  else if s.good == .diesel then
    some ("Автобензин, дизелийн түлшний албан татвар (diesel, 2,140 MNT/t)", divR .down (x.massG * 2140) 1000000)
  else if s.good == .petrol && (MnGlobal.MnSub.ofText x.sub == MnGlobal.MnSub.«ron90OrLess» || MnGlobal.MnSub.ofText x.sub == MnGlobal.MnSub.«lowOctane») then
    some ("Автобензин, дизелийн түлшний албан татвар (petrol <=90 RON, 20,350 MNT/t)", divR .down (x.massG * 20350) 1000000)
  else if s.good == .petrol && (MnGlobal.MnSub.ofText x.sub == MnGlobal.MnSub.«ronAbove90» || MnGlobal.MnSub.ofText x.sub == MnGlobal.MnSub.«highOctane») then
    some ("Автобензин, дизелийн түлшний албан татвар (petrol >90 RON, 25,700 MNT/t)", divR .down (x.massG * 25700) 1000000)
  else none

def mnFuelTaxCharges (g : CanonGlobal) : List Charge :=
  (consumptionX g).filterMap fun (s, x) =>
    match mnFuelTaxDuty s x with
    | some (lbl, due) =>
        some (charge .excise lbl x.massG id (fun _ => due)
          (event := "fuel tax (Law 28 art. 6)") (bearer := .consumer)
          (statute := "Law on Petrol and Diesel Fuel Tax (1995, lawId=28, General Tax Law art. 7.2.5) arts. 4-7 (petrol <=90 RON 20,350 MNT/t, petrol >90 RON 25,700 MNT/t, diesel 2,140 MNT/t; unchanged 2025-2026)"))
    | none => none

def families : List Family :=
  [{ name := "5111 Value added tax; 5121 excise tax", covers := [.vat, .excise],
     run := fun _ g _ =>
       (if g.consumption.isEmpty then [] else [vat.basketCharge g.consumption vatStatute])
       ++ (if g.entity == .company && !g.company.sales.isEmpty then [vat.businessCharge g.company vatStatute] else [])
       ++ mnClassifiedCharges2025 g
       ++ mnFuelTaxCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["MN 5111: Law on VAT 2015 (restated) as amended, legalinfo.mn consolidation read 2026-11-21; 2025-2026 wording from amendment notes", "MN 5121: Law on Excise Tax 2006 arts. 6.1, 6.1.1, 7.1 (lawId=434) and Law on Petrol and Diesel Fuel Tax 1995 art. 6 (lawId=28)"]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel) then ["VAT on petrol and diesel is 0-10 % as set by the Government (Law on VAT 2015 art. 11.3-11.4); the Government resolution was not read: modelled at 10 %"] else [])
  ++ (if g.consumption.any (fun s => s.good == .food) then ["domestic grain, potatoes, vegetables, flour, meat and milk are exempt when supplied by their producers (art. 13.1.15-13.1.17, 13.10); the basket's food is modelled at 10 %"] else [])
  ++ (if g.consumption.any (fun s => s.good == .transport) then ["only public transport under the Auto Transport Law art. 3.1.11 is exempt (art. 13.5.13); applied to the whole class"] else [])
  ++ (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel) then ["variable fuel excise tax (Law on Excise Tax 2006 arts. 6.1 items 8-9, 6.2, 6.7: per tonne within Government-set ranges): Government resolution rates were not read (grade C)"] else [])
  ++ (if (consumptionX g).any (fun (s, x) => (s.good == .petrol || s.good == .diesel) && (mnFuelTaxDuty s x).isNone) then ["Law on Petrol and Diesel Fuel Tax (1995, lawId=28) art. 6 (petrol <=90 RON 20,350 MNT/t, >90 RON 25,700 MNT/t, diesel 2,140 MNT/t): exact massG (and petrol octane sub ron90OrLess/ronAbove90) not given; density and octane not guessed (grade C)"] else [])
  ++ (if (consumptionX g).any (fun (s, x) => s.good == .tobaccoOther && (mnClassifiedDuty2025 g s x).isNone) then ["excise tax on loose tobacco (Law 434 art. 6.1 item 7: 3,130 MNT/kg; 2026-07-02 art. 6.11: 30 % ad valorem on imported tobacco, 20 % imported snuff) not modelled (missing massG or post-2026-07-02 import ad valorem)"] else [])
  ++ (if g.year == 2026 && (consumptionX g).any (fun (s, x) => x.imported && s.good == .cigarettes) then ["Law on Excise Tax art. 6.11 (added 2026-07-02): 30 % ad valorem on import customs value of cigarettes in second half of 2026 not modelled; art. 6.1 specific rate applied"] else [])
  ++ (if g.consumption.any (fun s => s.good == .spirits) then ["spirits without a strength on the line fall in the lowest band; cognac, whisky, rum and gin need the line field \"sub\": \"whisky\""] else [])
  ++ (if g.entity == .company && TaxKernel.K.«consumptionTaxRegistered».bool (g.raw.getObjValD TaxKernel.K.«company».name) && g.company.turnover < 10000000 then ["voluntary VAT registration (Law on VAT 2015 art. 6.5, 2025-2026): initial voluntary registration requires sales turnover of at least 20 % of the 50m threshold (10,000,000 MNT); an already-registered taxpayer remains liable under art. 6.8 until 12 consecutive months below threshold"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 1100 } == 100
#guard vat.embedded { good := .medicines, amount := 1100 } == 100
#guard vat.embedded { good := .health, amount := 1100 } == 0
#guard vat.embedded { good := .rent, amount := 1100 } == 0
#guard vat.net { turnover := 49999999, sales := [{ good := .other, net := 49999999 }] } == 0
#guard vat.net { turnover := 50000000, sales := [{ good := .other, net := 50000000 }] } == 5000000
#guard (mnExcise.find? (fun e => e.good == .spirits && e.sub == "" && e.minAbvBp < 4000 && 4000 <= e.maxAbvBp)).map (·.perUnitNum) == some 34450
#guard (mnExcise.find? (fun e => e.good == .spirits && e.sub == "" && e.minAbvBp < 3800 && 3800 <= e.maxAbvBp)).map (·.perUnitNum) == some 11500
#guard (mnExcise.find? (fun e => e.good == .spirits && e.sub == "" && e.minAbvBp < 2500 && 2500 <= e.maxAbvBp)).map (·.perUnitNum) == some 7700
#guard (mnExcise.filter (fun e => e.good == .cigarettes)).length == 1
#guard mnClassifiedDuty2025 { id := "t", year := 2026, household := { id := "t" } } { good := .spirits, amount := 10000, quantity := 1000 } { sub := "mnIndustrialMilkAlcohol", imported := false } == some 350
#guard mnClassifiedDuty2025 { id := "t", year := 2026, household := { id := "t" } } { good := .beer, amount := 10000, quantity := 1000 } { sub := "mnDomesticExport", imported := false } == some 0
#guard mnClassifiedDuty2025 { id := "t", year := 2025, household := { id := "t" } } { good := .tobaccoOther, amount := 10000, quantity := 0 } { massG := 1000 } == some 3130
#guard mnClassifiedDuty2025 { id := "t", year := 2026, household := { id := "t" } } { good := .tobaccoOther, amount := 10000, quantity := 0 } { imported := false, massG := 1000 } == some 3130
#guard mnClassifiedDuty2025 { id := "t", year := 2026, household := { id := "t" } } { good := .tobaccoOther, amount := 10000, quantity := 0 } { imported := true, massG := 1000 } == none
#guard mnClassifiedDuty2025 { id := "t", year := 2026, household := { id := "t" } } { good := .tobaccoOther, amount := 10000, quantity := 0 } { sub := "mnSnuff", imported := false, massG := 1000 } == some 0
#guard (mnFuelTaxDuty { good := .diesel, amount := 5000000, quantity := 1000 } { massG := 1000000 }).map (·.2) == some 2140
#guard (mnFuelTaxDuty { good := .petrol, amount := 5000000, quantity := 1000 } { sub := "ron90OrLess", massG := 1000000 }).map (·.2) == some 20350
#guard (mnFuelTaxDuty { good := .petrol, amount := 5000000, quantity := 1000 } { sub := "ronAbove90", massG := 1000000 }).map (·.2) == some 25700
#guard (mnFuelTaxDuty { good := .petrol, amount := 5000000, quantity := 1000 } { massG := 1000000 }).isNone

/- PwC Mongolia, corporate other taxes (last reviewed 08 Jun 2026): "whose sales income reaches MNT 50 million or
more within 12 consecutive months must register"; "A VAT rate of 10% is imposed". Registration at 50m: the model's
threshold 49,999,999 is the largest amount below it. (Exempt classes are not checked by this source.) -/
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries Mongolia, 2026)
#guard vat.standard = 1000 ∧ vat.threshold = 50000000 - 1

end MnGlobal.Consumption

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3, applied by B4; not the model's output)
-- provenance: statute (law/mn_vat2015_legalinfo.txt: "alue-added tax on imported goods shall be the day of its declaring to the Customs authority . CHAPTER FIVE TAX RATE Article 11.Rate of taxation 11.1. 10 percent shall be imposed on the sale", quoted): standard rate 10 % on a round base; a supply not listed for another rate (`.other`) of net 1,000,000 bears 100,000, and a tax-inclusive price of 1,100,000 holds 100,000
#guard MnGlobal.Consumption.vat.outputTax [{ good := .other, net := 1000000 }] == 100000
#guard MnGlobal.Consumption.vat.embedded { good := .other, amount := 1100000 } == 100000
-- B3 statute tests: end
