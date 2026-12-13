import KeGlobal.Model
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-! # Kenya 2026: excise duty (5121), dated. Builder 3, eighth session (builder query answered by research F).

Finance Act 2026 (No. 19 of 2026, assent 23.6.2026, s. 1: in force 1.7.2026), text read from the KRA PDF via the
Internet Archive (20261013; `R4/ke/law/ARCHIVE_INDEX.tsv`; research F, RESEARCH_ERRATA 2026-11-22 ke). Its s. 36
(First Schedule of the Excise Duty Act 2015) takes bottled water out of the non-alcoholic beverages line, sets juices
with added sugar at KSh 20 a litre (other non-alcoholic beverages stay KSh 6.41), imported sugar KSh 40/kg, cigars
KSh 18,000/kg and other tobacco KSh 12,550/kg (A). Beer, wine, spirits, cigarettes and fuels are not amended (A), and
no 2026 inflation-adjustment notice was found (B): the 2025 rates are kept all year.
The model's one "waters and non-alcoholic beverages" input cannot tell water (no duty), juices (20) and other drinks
(6.41) apart: from 1 July 2026 that line is not charged and is listed grade C; before it, the 2025 line applies.
Cigars, other tobacco and sugar are not model inputs. -/

namespace KeGlobal.Y2026
open TaxKernel TaxKernel.Global

def keExcKept : String :=
  "; 2026: not amended by Finance Act 2026 (No. 19 of 2026) s. 36 (text read via the Internet Archive); no 2026 inflation-adjustment notice found (B)"

def excises26 : List R4.Exc := KeGlobal.excises.map fun e => { e with statute := e.statute ++ keExcKept }

def excisesJul26 : List R4.Exc := excises26.filter fun e => !(e.good == .nonAlcoholic)

def exciseName : String := "excise duty (Excise Duty Act 2015, First Schedule)"

def exciseDated26 : Dated Family :=
  versions [((TaxKernel.Global.CalDay.ymd 2026 1 1), R4.exciseFamily exciseName excises26), ((TaxKernel.Global.CalDay.ymd 2026 7 1), R4.exciseFamily exciseName excisesJul26)]

def exciseFamilies26 : List Family := [Family.dated ("5121 " ++ exciseName) [.excise] exciseDated26]

def softSplit : Dated Bool := versions [((TaxKernel.Global.CalDay.ymd 2026 1 1), false), ((TaxKernel.Global.CalDay.ymd 2026 7 1), true)]

def exciseNotes26 (g : CanonGlobal) : List String :=
  if g.consumption.any (fun s => s.good == .nonAlcoholic) && softSplit.at (eventDate g) == some true then
    ["5121 excise on waters and non-alcoholic beverages from 1.7.2026 (Finance Act 2026 s. 36: bottled water nil, juices with added sugar KSh 20/l, other KSh 6.41/l): the drink type is not an input (grade C)"]
  else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard excises26.length == 7 && excisesJul26.length == 6
-- the kept rates: the 2025 guard cases give the 2025 values
#guard (R4.exciseCharges excises26 [{ good := .beer, amount := 300, quantity := 1000, abvBp := 500 }]).map (·.due) == [112]
#guard (R4.exciseCharges excisesJul26 [{ good := .petrol, amount := 0, quantity := 1000000 }]).map (·.due) == [21953]
#guard (R4.exciseCharges excisesJul26 [{ good := .cigarettes, amount := 350, quantity := 20000 }]).map (·.due) == [82]
-- the boundary: soft drinks charged at 6.41/l to 30 June 2026 (as in 2025), not from 1 July (listed C)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges excises26 [{ good := .nonAlcoholic, amount := 100, quantity := 1000000 }]).map (·.due) ==
  (R4.exciseCharges KeGlobal.excises [{ good := .nonAlcoholic, amount := 100, quantity := 1000000 }]).map (·.due)
#guard (R4.exciseCharges excisesJul26 [{ good := .nonAlcoholic, amount := 100, quantity := 1000000 }]).isEmpty
#guard softSplit.at "2026-06-30" == some false && softSplit.at "2026-07-01" == some true

-- monitor:begin (MB2 ke.vat_petroleum_rate)
/-! ## 5111 VAT 2026: petroleum products at 8 % from 15 April 2026 (monitor MB2)

VAT Act (Cap. 476) s. 5 (2A), inserted by the Value Added Tax (Amendment) Act, 2026 (Act No. 10 of 2026 s. 2, in force
15 April 2026; Kenya Law revision as at 1 July 2026, published by KRA): "Notwithstanding the provisions of subsection
(2), the rate of tax for the following items shall be eight percent of the taxable value— (a) Motor Spirit (gasoline)
premium of tariff number 2710.12.20; (b) Illuminating Kerosene of tariff number 2710.19.22; and (c) Gas Oil
(automotive, light, amber for high-speed engines) of tariff number 2710.19.31." (2B): ninety days, extendable once by
Gazette notice: L.N. 128 of 2026 (Kenya Gazette Supplement No. 178, 14 July 2026) extended 8 % from 15 July to 14 October
2026; the Tax Laws (Amendment) Act, 2026 (National Assembly Bill No. 65 of 2026, passed October 2026; bill text read on
parliament.go.ke) re-enacts (2A) and (2B) for a further ninety days from its commencement, so 8 % runs to the end of
2026 (the Act's assent and commencement day, 14-16 October 2026, not read from the Act: grade B for those days). The
model's petrol, diesel and heating-oil (illuminating kerosene) lines take 8 % from 15 April 2026; everything else keeps
the 2025 VAT (16 %, LPG zero-rated, the First Schedule exemptions). L.N. 69 of 2026 (14 April 2026, Kenya Law
bot-gated) is not read: the 14 April day is taken at 16 %. An undated basket is split by days (104 / 261 of 365). -/

def fuelClass26 (gd : Good) : RateClass :=
  match gd with
  | .petrol | .diesel | .heatingOil => .reduced
  | gd' => KeGlobal.vatK.classOf gd'

def vatFuel26 : Vat := { KeGlobal.vatK with reduced := 800, classOf := fuelClass26 }

-- provenance: property (well-formedness of the parameter record)
theorem vatFuel26_valid : TaxKernel.Global.Vat.wf vatFuel26 = true := by decide

def vatFuelStatute : String :=
  "VAT Act (Cap. 476) s. 5 (2) (16 %) and s. 5 (2A), (2B): 8 % on motor spirit premium 2710.12.20, illuminating kerosene 2710.19.22 and gas oil 2710.19.31 from 15.4.2026 (Act No. 10 of 2026 s. 2; L.N. 128 of 2026 to 14.10.2026; Tax Laws (Amendment) Act 2026 for ninety days more, B); First Schedule (exempt), Second Schedule para 27 (LPG zero-rated) (monitor MB2)"

def vatDated26 : DatedVat :=
  { periods := [{ vat := KeGlobal.vatK, statute := "VAT Act 2013 s. 5 (2) (16 %); First Schedule (exempt), Second Schedule para 27 (LPG zero-rated); to 14.4.2026" },
                { start := some (TaxKernel.Global.CalDay.ymd 2026 4 15), vat := vatFuel26, statute := vatFuelStatute }],
    undatedSupplies := .split }

/-- VAT Act Cap.476, published2026-07-01, ss2/5/11–13/34/36.
5(2)(b): "sixteen per cent";34(1)(a): "five million shillings or more
in any period of twelve months". Ordinary non-exempt domestic goods only.
Registration labels state effective legal status on every supply date; a
threshold crossing is not itself an effective-registration determination.
Sales net is the final s13 taxable value and date is the s12 legal event.
Exact whole-KES results only; no new settlement rounding rule. -/
def keOrdinaryDate26 (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    ys == "2026" && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0
  | _ => false

def keOrdinarySmall26 (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let net := isum (g.company.sales.map (·.net))
  let previous := TaxKernel.K.«vatPrevious12MonthTaxableSupplies».int co (-1)
  let expected := TaxKernel.K.«vatNext12MonthTaxableSupplies».int co (-1)
  KeGlobal.keRegime g == "keUnregistered2026"
  && previous >= net && previous >= 0 && previous < 5000000
  && expected >= net && expected >= 0 && expected < 5000000
  && TaxKernel.K.«vatNoPriorRegistrationLiability».bool co false
  && TaxKernel.K.«vatNoVoluntaryRegistration».bool co false

def keOrdinaryReady26 (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  g.year == 2026 && keOrdinaryDate26 (TaxKernel.K.«date».str g.raw)
  && (KeGlobal.keRegime g == "keRegistered2026" || keOrdinarySmall26 g)
  && TaxKernel.K.«vatDomesticResident».bool co false
  && TaxKernel.K.«vatOrdinaryCorporation».bool co false
  && g.company.inputs.isEmpty && TaxKernel.K.«inputVat».int co 0 == 0
  && (g.company.sales.zipIdx).all (fun (s,i) =>
    let line := ((TaxKernel.K.«sales».arr co)[i]?).getD Lean.Json.null
    s.good == .other && TaxKernel.K.«sub».str line == "keOrdinaryDomestic"
    && s.net >= 0 && !s.exported && !TaxKernel.K.«imported».bool line false
    && keOrdinaryDate26 (KeGlobal.keLineDate line g)
    && (keOrdinarySmall26 g || (s.net * 16) % 100 == 0))

def keOrdinaryStatute26 : String :=
  "Kenya VAT Act Cap.476 ss2,5(1)(a),5(2)(b),11-13,34,36;2026 published consolidation2026-07-01;ordinary domestic goods16percent,effective registration and actual/expected12month5000000 threshold; https://www.kra.go.ke/images/publications/Value-Added-Tax-Act-2026.pdf"

def keOrdinaryBusiness26 (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.sales.isEmpty || !keOrdinaryReady26 g then [] else
  [charge .vat KeGlobal.vatK.name (isum (g.company.sales.map (·.net))) id
    (fun _ => if keOrdinarySmall26 g then 0 else isum (g.company.sales.map (fun s => s.net * 16 / 100)))
    (eventTag := some .supplies) (bearer := .consumer) (statute := keOrdinaryStatute26)]

def keOrdinaryNotes26 (g : CanonGlobal) : List String :=
  if g.entity == .company && !g.company.sales.isEmpty && !keOrdinaryReady26 g then
    ["5111 grade C: Kenya2026 business VAT requires explicit effective registration or proven unregistered actual/expected12month supplies below5000000, ordinary domestic goods and final taxable values; crossing dates, missing status, other classifications, credits and fractional settlement are unpriced. An unpriced component does not establish exemption."]
  else []


def vatFamilies26 : List Family :=
  [{ (vatDated26.family "Value Added Tax") with
     run := fun _ g _ => vatDated26.basketCharges g ++ keOrdinaryBusiness26 g }]

/-- The 2026 key's value of the monitored parameter ke.vat_petroleum_rate (read by the tax monitor). -/
def vatFuelModelled : String := "8 % (from 15.4.2026; 16 % to 14.4.2026)"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vatFuel26.rateOf .petrol == 800 && vatFuel26.rateOf .diesel == 800 && vatFuel26.rateOf .heatingOil == 800
#guard vatFuel26.rateOf .other == 1600 && vatFuel26.rateOf .gas == 0 && vatFuel26.rateOf .medicines == 0
-- 216,000 of petrol bought on 1.11.2026 carries 16,000 VAT (8/108); 232,000 bought on 1.3.2026 carries 32,000 (16/116)
#guard vatFuel26.embedded { good := .petrol, amount := 216000 } == 16000
#guard KeGlobal.vatK.embedded { good := .petrol, amount := 232000 } == 32000
#guard (vatDated26.vatOn 2026 "2026-04-14").map (·.rateOf .petrol) == some 1600
#guard (vatDated26.vatOn 2026 "2026-04-15").map (·.rateOf .petrol) == some 800
#guard (vatDated26.vatOn 2026 "2026-12-31").map (·.rateOf .diesel) == some 800
#guard vatFamilies26.map (·.name) == ["5111 Value Added Tax"]
-- monitor:end (MB2 ke.vat_petroleum_rate)

end KeGlobal.Y2026

-- B8 statute tests: begin
/- B8 (wrong-number detection): VAT Act Cap. 476 s. 12 supply dates in 2026 (Gregorian calendar, 2026 not a leap year):
the last day of every month is a date, the day after it is not; another year is not a 2026 date. Finance Act 2026
(No. 19 of 2026) s. 36: the waters and non-alcoholic beverages item changes from 1 July 2026, so the excise family in
force from 1 January 2026 still charges a soft-drink line on 30 June 2026 and the one from 1 July 2026 does not
(the new rates need the drink type, grade C); nothing is in force before 1 January 2026. -/
-- provenance: statute (VAT Act Cap. 476 s. 12; Finance Act 2026 s. 36 in force 1.7.2026, via anchor anchor_KeGlobal_keRate_a21)
#guard ["2026-01-31", "2026-02-28", "2026-03-31", "2026-04-30", "2026-05-31", "2026-06-30", "2026-07-31", "2026-08-31",
  "2026-09-30", "2026-10-31", "2026-11-30", "2026-12-31", "2026-01-01"].all KeGlobal.Y2026.keOrdinaryDate26
#guard ["2026-01-32", "2026-02-29", "2026-03-32", "2026-04-31", "2026-05-32", "2026-06-31", "2026-07-32", "2026-08-32",
  "2026-09-31", "2026-10-32", "2026-11-31", "2026-12-32", "2026-13-01", "2026-00-10", "2026-05-00", "2025-12-31",
  "2027-01-01"].all (fun d => !KeGlobal.Y2026.keOrdinaryDate26 d)
#guard ((KeGlobal.Y2026.exciseDated26.at "2026-06-30").map fun f => (f.run [] { id := "s", household := { id := "s" }, consumption := [{ good := .nonAlcoholic, amount := 10000, quantity := 100000 }] } []).length) == some 1
#guard ((KeGlobal.Y2026.exciseDated26.at "2026-01-01").map fun f => (f.run [] { id := "s", household := { id := "s" }, consumption := [{ good := .nonAlcoholic, amount := 10000, quantity := 100000 }] } []).length) == some 1
#guard ((KeGlobal.Y2026.exciseDated26.at "2026-07-01").map fun f => (f.run [] { id := "s", household := { id := "s" }, consumption := [{ good := .nonAlcoholic, amount := 10000, quantity := 100000 }] } []).length) == some 0
#guard ((KeGlobal.Y2026.exciseDated26.at "2025-12-31").map fun f => (f.run [] { id := "s", household := { id := "s" }, consumption := [{ good := .nonAlcoholic, amount := 10000, quantity := 100000 }] } []).length) == none
#guard KeGlobal.Y2026.softSplit.at "2026-06-30" == some false && KeGlobal.Y2026.softSplit.at "2026-07-01" == some true
/- VAT Act Cap. 476 (2026 consolidation) s. 5 (2) (b) 16 %, s. 34 (1) (a) registration from KES 5,000,000 of taxable
supplies in twelve months: a registered company's ordinary domestic sales of 1,000,000 on 15.3.2026 -> 160,000; an
unregistered company whose actual and expected twelve-month supplies are 4,999,999 -> nil (charged at 0); at
5,000,000 it is not below the threshold and the path does not apply (no charge, grade C note); 31.6.2026 is no date. -/
-- provenance: statute (VAT Act Cap. 476 ss. 5 (2) (b), 34 (1) (a), via anchor anchor_KeGlobal_vatK)
#guard (match Lean.Json.parse "{\"id\":\"v\",\"year\":2026,\"entity\":\"company\",\"date\":\"2026-03-15\",\"company\":{\"vatRegime\":\"keRegistered2026\",\"vatDomesticResident\":true,\"vatOrdinaryCorporation\":true,\"sales\":[{\"good\":\"other\",\"sub\":\"keOrdinaryDomestic\",\"net\":1000000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => (KeGlobal.Y2026.keOrdinaryBusiness26 g).map (·.due) == [160000] | .error _ => false) | .error _ => false)
#guard (match Lean.Json.parse "{\"id\":\"v\",\"year\":2026,\"entity\":\"company\",\"date\":\"2026-06-31\",\"company\":{\"vatRegime\":\"keRegistered2026\",\"vatDomesticResident\":true,\"vatOrdinaryCorporation\":true,\"sales\":[{\"good\":\"other\",\"sub\":\"keOrdinaryDomestic\",\"net\":1000000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => (KeGlobal.Y2026.keOrdinaryBusiness26 g).map (·.due) == [] | .error _ => false) | .error _ => false)
#guard (match Lean.Json.parse "{\"id\":\"v\",\"year\":2026,\"entity\":\"company\",\"date\":\"2026-03-15\",\"company\":{\"vatRegime\":\"keUnregistered2026\",\"vatPrevious12MonthTaxableSupplies\":4999999,\"vatNext12MonthTaxableSupplies\":4999999,\"vatNoPriorRegistrationLiability\":true,\"vatNoVoluntaryRegistration\":true,\"vatDomesticResident\":true,\"vatOrdinaryCorporation\":true,\"sales\":[{\"good\":\"other\",\"sub\":\"keOrdinaryDomestic\",\"net\":1000000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => (KeGlobal.Y2026.keOrdinaryBusiness26 g).map (·.due) == [0] | .error _ => false) | .error _ => false)
#guard (match Lean.Json.parse "{\"id\":\"v\",\"year\":2026,\"entity\":\"company\",\"date\":\"2026-03-15\",\"company\":{\"vatRegime\":\"keUnregistered2026\",\"vatPrevious12MonthTaxableSupplies\":5000000,\"vatNext12MonthTaxableSupplies\":4999999,\"vatNoPriorRegistrationLiability\":true,\"vatNoVoluntaryRegistration\":true,\"vatDomesticResident\":true,\"vatOrdinaryCorporation\":true,\"sales\":[{\"good\":\"other\",\"sub\":\"keOrdinaryDomestic\",\"net\":1000000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => (KeGlobal.Y2026.keOrdinaryBusiness26 g).map (·.due) == [] | .error _ => false) | .error _ => false)
#guard (match Lean.Json.parse "{\"id\":\"v\",\"year\":2026,\"entity\":\"company\",\"date\":\"2026-03-15\",\"company\":{\"vatRegime\":\"keUnregistered2026\",\"vatPrevious12MonthTaxableSupplies\":4999999,\"vatNext12MonthTaxableSupplies\":5000000,\"vatNoPriorRegistrationLiability\":true,\"vatNoVoluntaryRegistration\":true,\"vatDomesticResident\":true,\"vatOrdinaryCorporation\":true,\"sales\":[{\"good\":\"other\",\"sub\":\"keOrdinaryDomestic\",\"net\":1000000}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with | .ok g => (KeGlobal.Y2026.keOrdinaryBusiness26 g).map (·.due) == [] | .error _ => false) | .error _ => false)
-- B8 statute tests: end

-- O9B pins (strength bands of the 2026 excise list): begin
/- Excise Duty Act First Schedule: beer "of an alcoholic strength not exceeding 6%", spirits "exceeding 6%" (600 bp).
   Beer at 6.01 % (601 bp) is outside the beer band: no beer charge. Spirits at exactly 6.00 % (600 bp) are outside
   the spirits band: no spirits charge. Beer at 6.00 % is inside: 1,000 ml x 6 % = 6 cl pure alcohol x KSh 22.50 = 135. -/
-- provenance: statute (Excise Duty Act First Schedule, law/ke_excise_sch1_mirror_20261213.md lines 27 and 30)
#guard (R4.exciseCharges KeGlobal.Y2026.excises26 [{ good := .beer, amount := 300, quantity := 1000, abvBp := 601 }]).isEmpty
-- provenance: statute (Excise Duty Act First Schedule, law/ke_excise_sch1_mirror_20261213.md line 30, spirits "exceeding 6%")
#guard (R4.exciseCharges KeGlobal.Y2026.excises26 [{ good := .spirits, amount := 300, quantity := 1000, abvBp := 600 }]).isEmpty
-- provenance: statute (Excise Duty Act First Schedule, law/ke_excise_sch1_mirror_20261213.md line 27, beer "not exceeding 6%")
#guard (R4.exciseCharges KeGlobal.Y2026.excises26 [{ good := .beer, amount := 300, quantity := 1000, abvBp := 600 }]).length == 1
-- O9B pins: end
