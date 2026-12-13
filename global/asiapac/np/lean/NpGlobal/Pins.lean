import NpTax.Basic
import NpGlobal.Model
import NpGlobal.Y2026.Model

/-! # NpGlobal: exact-value pins for 2026 literal sites (O9B). Expected values from the law and hand arithmetic. -/

namespace NpGlobal.Pins
open TaxKernel TaxKernel.Global Lean

/-- Parse a test input; apply `f` to the parsed global input. Test helper, no law figure. -/
def onGlobal (s : String) (f : CanonGlobal → Bool) : Bool :=
  match Json.parse s with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => f g
    | .error _ => false)
  | .error _ => false

def hh : String := "\"household\":{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":0}]}"

/-- 2026 capital-gains family dues for one disposal record (JSON object text). Test helper. -/
def cg26 (disp : String) (v : List Int) : Bool :=
  onGlobal ("{\"id\":\"t\",\"schema\":\"global/2.0\"," ++ hh ++ ",\"disposals\":[" ++ disp ++ "]}") fun g =>
    (NpGlobal.Y2026.CapitalRead.family.run [] g []).map (·.due) == v

def r0 : NpTax.ReturnIn :=
  { isCouple := false, emp := 0, bus := 0, pension := 0, retirement := 0, donation := 0, ssf := false,
    womanOnlyRemuneration := false }

/-! ## Income Tax Act 2058 Schedule 1 para 1 (1), (2), (11); s. 12 (2); s. 88 (law/ird_ita2058_fa2082.pdf, sha256 8a1ca760...) -/

-- provenance: statute (ITA 2058 Sch. 1 para 1 (1) single: 5-7L 10 %, 7-10L 20 %, 10-20L 30 %, 20-50L "थप बीस प्रतिशत" 36 %, >50L "थप तीस प्रतिशत" 39 %; ti 6,543,250: 20,000 + 60,000 + 300,000 + 1,080,000 + 0.39 x 1,543,250 = 601,867.5 -> 2,061,867.5 halfUp 2,061,868; (क) 1 % of 5,00,000 = 5,000; total 2,066,868)
#guard (let o := NpTax.taxReturn { r0 with emp := 6543250 }; o.tax == 2066868 && o.sstAmt == 5000 && o.ti == 6543250)
-- provenance: statute (ITA 2058 Sch. 1 para 1 (2) couple: 6-8L 10 %, 8-11L 20 %, 11-20L 30 %, then as (1); ti 6,543,250: 20,000 + 60,000 + 270,000 + 1,080,000 + 601,867.5 = 2,031,867.5 halfUp 2,031,868; 1 % of 6,00,000 = 6,000; total 2,037,868)
#guard (let o := NpTax.taxReturn { r0 with isCouple := true, emp := 6543250 }; o.tax == 2037868 && o.sstAmt == 6000)
-- provenance: statute (Sch. 1 para 1 (1)(क) "पाँच लाख रुपैयाँसम्म" and (2)(क) "छ लाख रुपैयाँसम्म": the first band is 500,000 single, 600,000 couple)
theorem firstBand_single : NpTax.firstBand false = 500000 := rfl
-- provenance: statute (as above, couple first band 6 lakh)
theorem firstBand_couple : NpTax.firstBand true = 600000 := rfl
-- provenance: statute (ITA s. 12 (2) "एक लाख रुपैयाँ वा ... पाँच प्रतिशत" whichever is less: 5 % of 7,654,321 = 382,716 > 100,000 -> 100,000; 5 % of 1,234,567 = 61,728.35 -> 61,728)
#guard NpTax.donationCap 7654321 == 100000 && NpTax.donationCap 1234567 == 61728
-- provenance: statute (ITA s. 88 (2)(क) 5 % dividends, s. 88 (3) 6 % interest: 7,654,321 x 5 % = 382,716.05 -> 382,716; x 6 % = 459,259.26 -> 459,259)
#guard divR .halfUp (NpTax.dividendRate * 7654321) BP == 382716 && divR .halfUp (NpTax.interestRate * 7654321) BP == 459259
-- provenance: statute (Sch. 1 para 1 (11) 10 % rebate for a resident woman with remuneration only: 2,061,868 - 206,186.8 halfUp 206,187 = 1,855,681; 5,000 - 500 = 4,500; total 1,860,181)
#guard (let o := NpTax.taxReturn { r0 with emp := 6543250, womanOnlyRemuneration := true }; o.tax == 1860181 && o.sstAmt == 4500)

/-! ## SSF: Procedure 2075 s. 25 (11 %), s. 19 (1) (10 % employee, 18.33 % employer to retirement); ITA s. 8 (2)(च), s. 63, Rule 21 -/

def ssfLine (w : Int) : HouseholdLine :=
  { id := "t", year := 2026, adults := [{ wages := w }], raw := Json.mkObj [("npSSF", toJson true)] }

-- provenance: statute (Procedure 2075 s. 25 "११ प्रतिशत", s. 19 (1) "१० प्रतिशत", "१८.३३ प्रतिशत": wages 7,654,321: 11 % = 841,975.31 -> 841,975; 10 % = 765,432.1 -> 765,432; 18.33 %: 7,654,321 x 1,833 = 14,030,370,393 / 10,000 = 1,403,037.04 -> down 1,403,037)
#guard NpTax.ssfEmployee (ssfLine 7654321) 0 {wages := 7654321} == 841975 && NpTax.ssfEmployeeRetirement (ssfLine 7654321) 0 {wages := 7654321} == 765432 && NpTax.ssfEmployerRetirement (ssfLine 7654321) 0 {wages := 7654321} == 1403037
-- provenance: statute (FY 2082/83, wages 1,234,567, SSF: employer 18.33 % = 226,296 added to employment income (s. 8 (2)(च)) -> 1,460,863; deduction 10 % 123,456 + 226,296 = 349,752 <= min(500,000, 1,460,863/3 = 486,954) (Rule 21); ti 1,111,111; tax 20,000 + 60,000 + 30 % x 111,111 = 33,333.3 -> 113,333; 1 % not due (SSF contributor proviso); employee SSF 11 % = 135,802.37 -> 135,802)
#guard (let o := NpTax.compute26 (ssfLine 1234567); o.incomeTax == 113333 && o.employeeSocial == 135802)

/-! ## Withholding and final TDS (ITA s. 88) -/

-- provenance: statute (ITA s. 88 (2)(क) 5 %, s. 88 (1) 15 % on service fees: 7,654,321 x 5 % = 382,716.05 -> 382,716; x 15 % = 1,148,148.15 -> 1,148,148)
#guard NpGlobal.Corporate.wht.amount {kind := .dividend, amount := 7654321} == 382716 && NpGlobal.Corporate.wht.amount {kind := .services, amount := 7654321} == 1148148
-- provenance: statute (ITA s. 88 final TDS: dividend 5 % of 7,654,321 = 382,716; rent 10 % = 765,432.1 -> 765,432)
#guard (NpGlobal.Capital.fam0.run [] { id := "t", household := { id := "t" }, incomes := [{ kind := .dividend, amount := 7654321 }, { kind := .rent, amount := 7654321 }] } []).map (·.due) == [382716, 765432]

/-! ## Gains, FY 2082/83 key: ITA s. 95क as amended by Finance Act 2083 art. 58 (20)-(21) (law/np_finance_act2083_gazette_wb20261115.pdf); gain 8,654,321 - 1,000,000 = 7,654,321 -/

-- provenance: statute (s. 95A lowest rate 5 % for an unclassified household total: 7,654,321 x 5 % = 382,716.05 -> 382,716)
#guard (NpGlobal.Y2026.CapitalRead.family.run [] { id := "t", household := { id := "t", capitalGains := 7654321 } } []).map (·.due) == [382716]
-- provenance: statute (FA 2083: listed shares held over 365 days 7.5 %: 366 days -> 574,074.08 -> 574,074)
#guard cg26 "{\"kind\":\"listedShares\",\"proceeds\":8654321,\"cost\":1000000,\"heldDays\":366,\"date\":\"2026-08-01\"}" [574074]
-- provenance: statute (FA 2083: listed shares, 365 days is not over 365, 10 %: 765,432.1 -> 765,432)
#guard cg26 "{\"kind\":\"listedShares\",\"proceeds\":8654321,\"cost\":1000000,\"heldDays\":365,\"date\":\"2026-08-01\"}" [765432]
-- provenance: statute (ITA s. 95A(2)(ka) before 14 July 2026: over 365 days 5 % = 382,716; otherwise 7.5 % = 574,074)
#guard cg26 "{\"kind\":\"listedShares\",\"proceeds\":8654321,\"cost\":1000000,\"heldDays\":366,\"date\":\"2026-03-01\"}" [382716]
#guard cg26 "{\"kind\":\"listedShares\",\"proceeds\":8654321,\"cost\":1000000,\"heldDays\":100,\"date\":\"2026-03-01\"}" [574074]
-- provenance: statute (FA 2083: without days, 12 months held stands for over 365 days: 7.5 % = 574,074)
#guard cg26 "{\"kind\":\"listedShares\",\"proceeds\":8654321,\"cost\":1000000,\"heldMonths\":12,\"date\":\"2026-08-01\"}" [574074]
-- provenance: statute (ITA s. 95A(2)(kha): unlisted entity interest 10 % = 765,432)
#guard cg26 "{\"kind\":\"unlistedShares\",\"proceeds\":8654321,\"cost\":1000000,\"date\":\"2026-08-01\"}" [765432]
-- provenance: statute (FA 2083: compulsory acquisition 2.5 %: 191,358.03 -> 191,358)
#guard cg26 "{\"kind\":\"realEstate\",\"proceeds\":8654321,\"cost\":1000000,\"npNonBusinessTaxable\":true,\"npCompulsoryAcquisition\":true,\"date\":\"2026-08-01\"}" [191358]
-- provenance: statute (FA 2083: non-business property held at least 5 years 7.5 %: 2021-08-01 to 2026-08-01 = 5 years -> 574,074; one day short -> 10 % = 765,432)
#guard cg26 "{\"kind\":\"realEstate\",\"proceeds\":8654321,\"cost\":1000000,\"npNonBusinessTaxable\":true,\"acquired\":\"2021-08-01\",\"date\":\"2026-08-01\"}" [574074]
#guard cg26 "{\"kind\":\"realEstate\",\"proceeds\":8654321,\"cost\":1000000,\"npNonBusinessTaxable\":true,\"acquired\":\"2021-08-02\",\"date\":\"2026-08-01\"}" [765432]
-- provenance: statute (FA 2083: without dates, 60 months = 5 years: 7.5 % = 574,074)
#guard cg26 "{\"kind\":\"realEstate\",\"proceeds\":8654321,\"cost\":1000000,\"npNonBusinessTaxable\":true,\"heldMonths\":60,\"date\":\"2026-08-01\"}" [574074]

/-! ## Excise Duty Act 2058 Schedule, HS 2402.20 and 2203 (FA 2082 s. 36 (8) to 13.7.2026; FA 2083 s. 56 (16) from 14.7.2026) -/

def d26 (s : Spend) (x : SpendX) : List Int :=
  (NpGlobal.Y2026.exciseRules26.filter (·.appliesTo 2026 s x)).map (·.duty 2026 s x)
def cigOn (dy : TaxKernel.Global.CalDay) (sub : String) : List Int :=
  d26 { good := .cigarettes, amount := 0, quantity := 123457000 } { date := (TaxKernel.Global.DateIn.day dy), sub := sub }
def beerOn (dy : TaxKernel.Global.CalDay) : List Int :=
  d26 { good := .beer, amount := 0, quantity := 7654321 } { date := (TaxKernel.Global.DateIn.day dy) }

-- provenance: statute (FA 2082 per 1000 cigarettes 778 / 1,792 / 2,441 / 3,213 / 4,410; 123,457 sticks: 96,049.5 -> 96,049; 221,234.9 -> 221,234; 301,358.5 -> 301,358; 396,667.4 -> 396,667; 544,445.3 -> 544,445)
#guard cigOn (TaxKernel.Global.CalDay.ymd 2026 3 1) "nonFilter" == [96049] && cigOn (TaxKernel.Global.CalDay.ymd 2026 3 1) "le70mm" == [221234] && cigOn (TaxKernel.Global.CalDay.ymd 2026 3 1) "70to75mm" == [301358] && cigOn (TaxKernel.Global.CalDay.ymd 2026 3 1) "75to85mm" == [396667] && cigOn (TaxKernel.Global.CalDay.ymd 2026 3 1) "gt85mm" == [544445]
-- provenance: statute (FA 2083 per 1000 cigarettes 780 / 1,845 / 2,490 / 3,275 / 4,578: 96,296.5 -> 96,296; 227,778.2 -> 227,778; 307,407.9 -> 307,407; 404,321.7 -> 404,321; 565,186.1 -> 565,186)
#guard cigOn (TaxKernel.Global.CalDay.ymd 2026 8 1) "nonFilter" == [96296] && cigOn (TaxKernel.Global.CalDay.ymd 2026 8 1) "le70mm" == [227778] && cigOn (TaxKernel.Global.CalDay.ymd 2026 8 1) "70to75mm" == [307407] && cigOn (TaxKernel.Global.CalDay.ymd 2026 8 1) "75to85mm" == [404321] && cigOn (TaxKernel.Global.CalDay.ymd 2026 8 1) "gt85mm" == [565186]
-- provenance: statute (beer Rs. 240/litre FA 2082, Rs. 255/litre FA 2083 in force 14 July 2026: 7,654.321 l x 240 = 1,837,037.04 -> 1,837,037; x 255 = 1,951,851.86 -> 1,951,851)
#guard beerOn (TaxKernel.Global.CalDay.ymd 2026 3 1) == [1837037] && beerOn (TaxKernel.Global.CalDay.ymd 2026 7 13) == [1837037] && beerOn (TaxKernel.Global.CalDay.ymd 2026 7 14) == [1951851] && beerOn (TaxKernel.Global.CalDay.ymd 2026 8 1) == [1951851]

/-! ## VAT, FY 2082/83 key (VAT Act 2052 Schedule as amended by FA 2083; law/np_finance_act2083_p100-129_ocr.txt) -/

def gE : CanonGlobal := { id := "t", household := { id := "t" } }
def jE (date purpose : String) (units : Int) : Json :=
  Json.mkObj [("date", toJson date), ("npElectricityPurpose", toJson purpose), ("npElectricityMonthlyUnits", toJson units),
    ("npElectricityTaxableAmount", toJson (7000 : Int)), ("npElectricityTaxableNet", toJson (7000 : Int))]

-- provenance: statute (household electricity up to 50 units a month 0; above 50 units 5 % from 17 July 2026, 13 % 14-16 July; business 13 %)
#guard NpGlobal.Y2026.ConsumptionRead.selectedRate? gE (jE "2026-08-01" "household" 50) .electricity == some 0
#guard NpGlobal.Y2026.ConsumptionRead.selectedRate? gE (jE "2026-08-01" "household" 51) .electricity == some 500
#guard NpGlobal.Y2026.ConsumptionRead.selectedRate? gE (jE "2026-07-15" "household" 51) .electricity == some 1300
#guard NpGlobal.Y2026.ConsumptionRead.selectedRate? gE (jE "2026-08-01" "business" 51) .electricity == some 1300
-- provenance: statute (ride-sharing by a resident operator 5 % from 17 July 2026)
#guard NpGlobal.Y2026.ConsumptionRead.selectedRate? gE (Json.mkObj [("date", toJson "2026-08-01"), ("sub", toJson "rideSharing"), ("npResidentOperator", toJson true)]) .transport == some 500
-- provenance: statute (above 50 units only the stated taxable part of the household bill is charged: 7,000 of 10,000)
#guard (NpGlobal.Y2026.ConsumptionRead.spend gE { good := .electricity, amount := 10000 } (jE "2026-08-01" "household" 51)).amount == 7000
#guard (NpGlobal.Y2026.ConsumptionRead.supply gE { good := .electricity, net := 10000 } (jE "2026-08-01" "household" 51)).net == 7000
#guard (NpGlobal.Y2026.ConsumptionRead.spend gE { good := .electricity, amount := 10000 } (jE "2026-08-01" "household" 51)).good == .electricity

end NpGlobal.Pins
