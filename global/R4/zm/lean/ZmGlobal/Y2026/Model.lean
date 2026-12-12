import ZmGlobal.Model
import ZmGlobal.Y2026.Consumption
import ZmGlobal.Y2026.Social
import ZmGlobal.Y2026.Pit

/-!
# Zambia: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/zm.json` (research F: Acts of 2025 Nos. 10, 11, 17, 18, 19, 21 via the Internet Archive). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/zm_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | changed (B): bands unchanged (A); employee NAPSA at the 2026 ceiling K37 236 (Y2026.Pit; builder B6, reviewer R5 zm 5) | `Y2026.Pit` |
| 2200 NAPSA employer | changed (B): ceiling K37 236 a month (reviewer R5 zm 5; builder B6) | `Y2026.Social` |
| 5121 excise | changed (A): clear beer 40 % (Act No. 18 of 2025), wine/spirits 80 %, petrol K2.34 | `Y2026.Consumption` |
| VAT, CIT + non-resident WHT, PTT, dividend WHT | unchanged (B): Acts 17, 19, 21 of 2025 read | |
| SDL, NHIMA, road tax, customs (as first built; see summary.json years.2026) | unknown (research C) | |
-/

namespace ZmGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def y26StaticRaw (j : Lean.Json) : Lean.Json :=
  match Lean.Json.parse ((j.compress.replace "\"year\":2026" "\"year\":2025").replace "\"date\":\"2026-" "\"date\":\"2025-") with
  | .ok r => r
  | .error _ => j

def y26StaticInput (g : CanonGlobal) : CanonGlobal :=
  { g with year := 2025, raw := y26StaticRaw g.raw, household := { g.household with year := 2025, raw := y26StaticRaw g.household.raw } }

def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Value Added Tax" => .replace [ZmGlobal.Y2026.vat26]
  | "5126 Insurance Premium Levy (5 % of insurance premiums)" =>
    .same "Insurance Premium Levy Act No. 21 of 2015 s. 4 (1)-(2) as amended by Act No. 15 of 2017 s. 2 (reinsurance excluded), Act No. 47 of 2021 s. 2 (5 % levy from 1.1.2022) and Act No. 28 of 2024 (electronic invoicing only); no 2025-2026 amendment on Parliament of Zambia Acts index (A)"
  | "5126 Insurance Premium Levy on insurance policy documents (5 %)" =>
    .same "Insurance Premium Levy Act No. 21 of 2015 s. 4 (1)-(2) as amended by Acts 15/2017, 47/2021 (5 %) & 28/2024; unchanged in 2026 (A)"
  | "5126 Tourism Levy (1.5 % on accommodation services)" =>
    .same "Tourism and Hospitality Act No. 13 of 2015 s. 64 (3) & Tourism and Hospitality (Tourism Levy) Regulations, 2016 (SI 56 of 2016), verified in ZRA Tourism Levy Guide (2026-06-25); Act No. 63 of 2026 amends Board composition only; 1.5 % unchanged in 2026 (A/B)"
  | "1200 Corporate income tax" =>
    .replace [ZmGlobal.corporate26] -- 30 % CIT, 30 % EBITDA ILR, 50 % loss cap & 20 % non-resident WHT unchanged in 2026; Turnover Tax (Ninth Schedule Part II, company.turnoverRegime = true) exempt threshold raised from K12 000 to K30 000 by Act No. 17 of 2025 s. 16 (b)
  | "4400 Property Transfer Tax on land and buildings (8 % of the realised value, charged on the transferor)" =>
    .replace [ZmGlobal.ptt26] -- Property Transfer Tax Act Cap. 340 ss. 4 (2) (d)-(e) (8 %, Act 27/2024 s. 3), 5 (4), 5 (5), 5 (5A) & 6 (1) (a)-(g) unchanged; 2026 Act No. 21 of 2025 ss. 2-3 (held R4/zm/law/zm_ptt21_2025.pdf) amends s. 5 (2B) (3-year group tenure for share group reorganisation) and s. 6 (1) (h) (anti-avoidance condition on share surrender/forfeiture)
  | "4400 Property Transfer Tax on unlisted Zambian shares (8 % of realised value, transferor)" =>
    .same "Property Transfer Tax Act Cap. 340 s. 4 (2) (e) rate 8 % on unlisted domestic shares (Act No. 27 of 2024 s. 3; LuSE-listed shares exempt per ZRA Tax Info 2026): unchanged for 2026 by Act No. 21 of 2025 (amends s. 5 (2B) 3-year group reorganisation & s. 6 (1) (h) share surrender/forfeiture only) (A)"
  | "4400 Property Transfer Tax on property transfers (8 %, seller)" =>
    .same "Property Transfer Tax Act Cap. 340 ss. 2 (1), 4 (1)-(2) (d), 5 (1) rate 8 % on land (incl. buildings/improvements) paid by transferor/seller (Act No. 27 of 2024 s. 3, in operation 1.1.2025): unchanged for 2026 by Act No. 21 of 2025 (amends s. 5 (2B) & s. 6 (1) (h) only) (A)"
  | "4400 Property Transfer Tax on gratuitous transfers of land and unlisted shares (8 %, outside immediate family)" =>
    .same "Property Transfer Tax Act Cap. 340 ss. 2 (1), 4 (1)-(2) (d)-(e), 5 (1)-(2), 5 (4), 6 (4) (Act No. 27 of 2024 s. 3, in operation 1.1.2025): 8 % on gifts/inheritances of land or unlisted domestic shares outside immediate family (spouse/child exempt under ss. 5 (4), 6 (4)); unchanged for 2026 by Act No. 21 of 2025 (A)"
  | "1100 Withholding tax on winnings from gaming, lotteries and betting (15 %, 2025)" =>
    .replace [] -- Abolished effective 1 Jan 2026 by Income Tax (Amendment) (No. 2) Act No. 17 of 2025 s. 12 (held R4/zm/law/zm_ita17_2025.pdf: "Section 82A (1) of the principal Act is amended by the deletion of paragraph (g).")
  | "5126 Gambling and betting operator tax (Ninth Schedule Part III, 15 %)" =>
    .replace [ZmGlobal.gamblingOperator26] -- Act No. 17 of 2025 s. 16 (c) (in operation 1 Jan 2026): keeps brick-and-mortar lottery (15 %) & betting (15 %), removes online casino/lottery/betting (20 %/25 %/35 % in 2025 under Act 22/2024 s. 14 (c)) from Ninth Schedule Part III
  | "5121 Betting services excise duty (10 % on stakes, from 19 Aug 2025)" =>
    .replace [ZmGlobal.bettingExcise26]
  | "1100 Withholding tax on dividends received by resident individuals (15 %, final)" =>
    .same "ITA Cap. 323 Charging Schedule dividend rate 15 % not amended by Act No. 17 of 2025 (in operation 1.1.2026); Acts of 2026 Nos. 1-74 list no Income Tax, VAT, Customs and Excise or Property Transfer Tax amendment (Nos. 34, 35 not fetched) (research F: parliament.gov.zm Acts of 2025 via the Internet Archive 20260719/20260813: B)"
  | "1100 Final withholding tax on Zambian-source royalties and services received by non-resident individuals (20 %)" =>
    .same "ITA Cap. 323 ss. 63 (1) proviso (iv), 81A, 82A (1) (a), (b), (e) & Charging Schedule para 6 (1) (b) (ii), para 7 (iv)-(v) (Acts 10/2012 p. 7, 17/2018 s. 17 (c), 43/2021 s. 10): 20 % final WHT on Zambian-source royalties and services received by non-resident individuals; unchanged in 2026 by Act No. 17 of 2025 (A)"
  | "1100 Foreign tax credit on foreign dividends and interest (ITA Cap. 323 ss. 75-76)" =>
    .same "Income Tax Act Cap. 323 ss. 75 (2) & 76 (1) (held owners/ZM/law/zm_ita_cap323.pdf): DTA and unilateral ordinary foreign tax credit formula not amended by Act No. 17 of 2025 or Acts of 2026 (A)"
  | "5121 Excise duty (Customs and Excise Act, Second Schedule)" => .replace ZmGlobal.Y2026.exciseFamilies26
  | "5121 Airtime / electronic communications excise (flows)" =>
    .same "Customs and Excise Act Cap. 322 s. 76B, Seventh Schedule para 2 (Act No. 25 of 2022 s. 14) & Eighth Schedule heading 1 (0000.11-19: 17.5 %; Act 47/2016; confirmed verbatim in ZRA 2026 Customs Tariff Book p. 542; unchanged by Act No. 18 of 2025) (A)"
  | "4400 Mobile Money Transaction Levy (Act No. 28 of 2023 s. 5 (1))" =>
    .replace [ZmGlobal.mobileMoneyLevy26] -- Mobile Money Transaction Levy Act No. 28 of 2023 s. 5 (1) as amended for 2026 (held ZRA Mobile-Money-Transaction-Levy.pdf p. 2 §4 & 2026-Budget-Highlights.pdf p. 10 §3.1.1): per-transfer levy raised to K0.32/0.40/0.80/2.00/4.00/7.50/8.00/10.00
  | "5200 Carbon emission surtax on motor vehicles (annual, by engine capacity)" =>
    .same "Customs and Excise Act Cap. 322 s. 77 & Fourth Schedule Part II (A) (Act No. 25 of 2022 s. 13 & App. III: Motor Cycles 616, 0-1500cc 616, 1501-2000cc 1232, 2001-3000cc 1760, >3000cc 2420 fee units; verified unchanged by Acts 25/2023, 24/2024, 11/2025, 18/2025 and confirmed verbatim in ZRA 2026 Customs Tariff Book p. 540); fee unit K0.40 (SI 25 of 2024), no subsequent fee-unit SI on ZambiaLII (A)"
  | "5121 Excise duty on motor vehicles (Second Schedule heading 14)" =>
    .replace [ZmGlobal.vehicleExcise26] -- Customs and Excise (Amendment) (No. 2) Act No. 18 of 2025 s. 12 & App. II (c) (in operation 1 Jan 2026): hybrid passenger cars (8703.40-70) reduced from 25 % (Act 25/2023) to 15 %; other heading 14 rates (Ex. 87.02 25 %, petrol/diesel cars 20 %/30 %, goods vehicles 10 %, electric 0 %) unchanged
  | "5120 Surtax on imported motor vehicles older than 5 years (Fourth Schedule Part II (B))" =>
    .same "Customs and Excise Act Cap. 322 s. 77 (1) (a), (2) & Fourth Schedule Part II (B) as enacted by Act No. 18 of 2015 ss. 4 & 13 App. III (held owners/ZM/law/acts/zm_node4885_cea18_2015.pdf): K2,000 flat per imported motor vehicle >5 years old (headings 8701.2x, 8702, 8703, 8704, 8705, 8711); unchanged in 2026 (confirmed verbatim in ZRA 2026 Customs Tariff Book pp. 540-541; not amended by Acts 11/2025 or 18/2025) (A)" 
  | "5120 Export duty (Customs and Excise Act Ninth Schedule, s. 72A)" =>
    .same "Customs and Excise Act Cap. 322 s. 72A & Ninth Schedule Export Tariff (ZRA 2026 Customs Tariff Book pp. 542-550, held owners/ZM/law/zra/Customs-Tariff-Book-2026-schedules.txt; Acts 18/2015, 47/2016, 19/2018, 16/2019, 21/2020, 45/2021, 25/2022): unchanged across 2025 and 2026 (no Ninth Schedule amendment in Acts 25/2023, 24/2024, 11/2025 or 18/2025) (A)"
  | "5120 Mineral royalty (Minerals Regulation Commission Act No. 14 of 2024 s. 68)" =>
    .same "Minerals Regulation Commission Act No. 14 of 2024 Part VII s. 68 (1)-(7) (held owners/ZM/law/acts/zm_mrc_act14_2024.pdf, sha256 5093f9c5...; continuing Mines and Minerals Development Act No. 11 of 2015 s. 89 as amended by Act 18/2018 s. 2 & Act 29/2022 s. 2): copper incremental 4 %/6.5 %/8.5 %/10 % on norm value, cobalt & vanadium 8 %, other base metals 5 %, energy & industrial 5 % gross, gemstones 6 % gross, precious metals 6 % norm; unchanged in 2026 (ZRA 2026-Budget-Highlights.pdf & Minerals Regulation Commission (Amendment) Act No. 40 of 2026 amending Board composition ss. 2, 7 & Schedule para 3 (4) only) (A)" 
  | "3000 Skills Development Levy (0,5 % of gross emoluments)" =>
    .same "Skills Development Levy Act No. 46 of 2016 ss. 4 (1) (0.5 %) & 6 (1) (a)-(c) (public service/local authority, < K800 000 annual turnover, approved PBO exemptions), as amended by Acts 13/2017 s. 2 & 24/2020 s. 2 (held R4/fetch/zm11/sdl2016.pdf, zm_node7333, zm_node8676): no amendment in 2025-2026 Acts (ZambiaLII legislation index & 2026 Budget Highlights; unchanged in 2026) (A/B)"
  | "2200 NAPSA employer contribution (5 % up to the 2025 ceiling K34 164 a month)" => .replace [ZmGlobal.Y2026.napsa26]
  | "2200 National Health Insurance contribution, employer share (1 % of basic salary)" =>
    .same "National Health Insurance Act No. 2 of 2018 s. 15 & SI 63 of 2019 reg. 9 / Third Schedule (1 % employer): National Health Insurance (Amendment) Act No. 25 of 2026 (held owners/ZM/law/acts/zm_node13322, sha256 515459cd...) amends Board composition (ss. 2, 6) only; 1 % rate unchanged in 2026 (A/B)"
  | "1100 Presumptive tax on public service vehicles for the carriage of persons (Ninth Schedule Part I)" =>
    .replace [ZmGlobal.psvPresumptive26] -- Act No. 17 of 2025 ss. 7 (a) (s. 64A (1A)) & 16 (a) (in operation 1 Jan 2026): excludes PSVs >=50 seats from Part I presumptive tax; <50 seats bands unchanged (K1,296 to K10,368)
  | "5200 Motor vehicle licence tax ('road tax': private motor cars by net weight, motor-cycles; in fee units)" =>
    .same "Road Traffic Act 2002 s. 42 & Second Schedule as substituted by Road Traffic (Amendment) Act No. 49 of 2021 s. 2 (held owners/ZM/law/acts/zm_node9983, sha256 3a0cd37a...); Road Traffic (Amendment) Act No. 8 of 2022 (held zm_node10311) did not amend the Second Schedule; no 2023-2026 Road Traffic amendment Act on Parliament of Zambia Acts index or ZambiaLII (checked 2026-11-27); fee unit K0.40 per SI 25 of 2024, no later fee-unit SI (A)"
  | "5123 customs import duties" =>
    .replace [customsFamily [ZmGlobal.tariff26]] -- Customs and Excise (Amendment) (No. 2) Act No. 18 of 2025 ss. 11 & 14, Appendices I & IV (in operation 1 Jan 2026, held R4/zm/law/zm_cea18_2025.pdf): raises First Schedule MFN duty on Ch. 2 meat/poultry & Ch. 4 dairy to 40 %, Ch. 55 polyester & Ch. 72 steel bars to 25 %, frees 8419.89.00, and raises Fourth Schedule Part I Import Surtaxes to 10 %/20 %; base 37 WTO IDB lines unchanged in 2026
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (ZmGlobal.Y2026.Pit.k26.computeWith args c).toJson)
      ("ITA Cap. 323 Charging Schedule para 2 (1) individual bands (0 % to 61,200; 20 % to 85,200; 30 % to 110,400; 37 % above) not amended by Income Tax (Amendment) (No. 2) Act No. 17 of 2025 (assent 23.12.2025, in operation 1.1.2026) or Act No. 10 of 2025; Acts of 2026 Nos. 1-74 list no Income Tax, VAT, Customs and Excise or Property Transfer Tax amendment (Nos. 34, 35 not fetched) (research F: parliament.gov.zm Acts of 2025 via the Internet Archive 20260719/20260813: A); charge year = calendar 2026; 2026 employee NAPSA ceiling K37 236 a month = 4 x NAE K9 309.00 per Zambia Government Gazette No. 7861 of 31 Dec 2025, SI Supplement p. 916 (held verbatim excerpt world/B09-southern-africa/zm/law/s4.json); Act 72 of 2026 verified Uncommenced on ZambiaLII 2026-11-27"),
    families := familyYear,
    absent := [{ oecd := .wealth, why := "ZRA Tax Information (2026-10-23, held owners/ZM/law/zm_zra_tax_info_20261023.html) & PwC Zambia (24.7.2026): Zambia does not levy a net wealth tax in 2026 (as in 2025)." },
               { oecd := .estate, why := "ZM: no estate, inheritance or gift tax in 2026 (Estate Duty (Repeal) Act, 1996 Cap. 334, verified current on ZambiaLII 2026-11-27; no estate/inheritance/gift tax Act in 2025-2026 Acts; ZRA Tax Information 2026 lists none)." }],
    notes := ["Zambia 2026: kernel 2.10.0 dated model; family statuses in ZmGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => ZmGlobal.Y2026.exciseNotes26 g ++ flowNotes ZmGlobal.telecomFlowLevies g ++ recordLevyNotes ZmGlobal.insuranceDocLevies g ++ ZmGlobal.corporateNotes g ++ ZmGlobal.otherNotes26 g ++ ZmGlobal.socialNotes g ++ ZmGlobal.propertyNotes g ++ ZmGlobal.capitalNotes g ++ ZmGlobal.tariff26.unknown g }

/-- Council rates on a home (2 Dec 2026). Rating Act, 2018 (No. 21 of 2018; parliament.gov.zm, read 2 Dec 2026)
s. 19 (1): «a rating authority shall, by resolution and with the approval of the Tribunal, determine and levy an
ordinary rate on a rateable property»; s. 2: «"rateable value" means the price at which the rateable property is
likely to be realised if the property is sold on the open market at the time of valuation». The rate is each
council's: it is read from `localRates.propertyTax` (percent of the rateable value; on the line, in the household or
on the asset) and applied to the asset's assessed value (the valuation roll), else its market value. No council's
2026 rate was read on an official host, so there is no default: without the rate nothing is booked and the line is
listed. The exemptions of the Act are not applied. -/
def councilRates : LocalTax :=
  { key := "propertyTax", name := "Council rates (ordinary rate)", base := .assets [.home, .realEstate, .land],
    unit := .percent,
    statute := "Rating Act, 2018 (No. 21 of 2018) s. 19 (1) (ordinary rate set by the council), s. 2 (rateable value: open-market price)" }

def councilRates26 : Family := councilRates.family

def model : GlobalModel :=
  { ZmGlobal.model.forYear plan with
    families := (ZmGlobal.model.forYear plan).families ++ [councilRates26],
    unsupported := fun args g => (ZmGlobal.model.forYear plan).unsupported args g ++ councilRates.unknown g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (ZmGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end ZmGlobal.Y2026

namespace ZmGlobal
open TaxKernel TaxKernel.Global

/-- Zambia with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end ZmGlobal
