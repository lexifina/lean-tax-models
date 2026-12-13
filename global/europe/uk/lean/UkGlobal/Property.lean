import UkGlobal.Pit
import TaxKernel.Global2.InputVocab
import UkGlobal.CouncilTaxRates
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import UkGlobal.FamilyIds

/-!
# UK 2025: transfer duties on purchases (4400); council tax and business rates (4100)

Source: Finance Act 2003 s. 55, Sch. 4ZA, Sch. 6ZA at 2025-07-01 (legislation.gov.uk, `uk/law/fa2003_*_2025-07-01.html`); sha256 in `law/SHA256SUMS`.
* s. 55 Table A (residential): "So much as does not exceed £125,000 0%"; "£125,000 ... £250,000 2%"; "£250,000 ... £925,000 5%"; "£925,000 ... £1,500,000 10%"; "The remainder 12%"
* Table B (non-residential or mixed): "does not exceed £150,000 0%"; "£150,000 ... £250,000 2%"; "The remainder 5%"
* Sch. 4ZA (higher rates for additional dwellings): 5 %, 7 %, 10 %, 15 %, 17 % on the same slices (5 points more)
* Sch. 6ZA (first-time buyers): consideration "not more than £500,000": "So much as does not exceed £300,000 0%"; "Any remainder (so far as not exceeding £500,000) 5%"


## Council tax (Westminster) and business rates (England), 2025-26 (pass 3)
Sources (legislation.gov.uk point-in-time 2025-04-01 and GOV.UK; sha256 in `law/SHA256SUMS`):
* **LGFA 1992 s. 5 (1)** (`lgfa1992_s5_2025-04-01`): amounts for bands A-H "in the proportion 6: 7: 8: 9: 11: 13: 15:
  18"; **s. 5 (2)** bands for England: "Values not exceeding £40,000 A ... exceeding £40,000 but not exceeding £52,000
  B ... £68,000 C ... £88,000 D ... £120,000 E ... £160,000 F ... £320,000 G ... exceeding £320,000 H" (values at
  1 April 1991).
* **Westminster Band D 2025-26 = £1,019.00**: MHCLG official statistics "Council Tax levels set by local authorities
  in England 2025 to 2026" (revised), Table 9 "Area council tax for a dwelling occupied by two adults by band"
  (`ct_levels_2025-26_tables1-9.ods`): "Westminster ... 679.33 | 792.56 | 905.78 | 1,019.00 | 1,245.44 | 1,471.89 |
  1,698.33 | 2,038.00" (area average: Westminster incl. adult social care and the Queen's Park parish precept,
  Table 8a 528.62, plus the GLA precept). Secondary source (the council's s. 30 resolution not read): grade B.
* **LGFA 1988 Sch. 4ZA para. 1** (`lgfa1988_sch4za_2025-04-01`): chargeable amount per day "A multiplied by M over C";
  para. 10: A = rateable value, B = the non-domestic rating multiplier, D = the small business multiplier, C = days
  in the year, M "whichever of B or D is prescribed ... by the Treasury in regulations".
* **SI 2024/111** reg. 2 (point in time 2025-04-01): "M is prescribed as D for any chargeable day for which A is not
  more than £50,999, but (b) in any other case M is prescribed as B".
* **Multipliers 2025-26** (Sch. 7 paras. A4, A6; SI 2024/1321 sets C = 132 for the small business multiplier): the
  values are in the Secretary of State's notice (not read); Business Rates Information Letter 4/2024 (GOV.UK,
  `bril_4_2024`): "The small business multiplier will be frozen at 49.9p. The standard multiplier will be uprated
  in April in line with September's CPI figure (1.6%), increasing the multiplier from 54.6p to 55.5p." Grade B.
Base: council tax on a household's `home`, banded on its `assessed` value (the 1 April 1991 value); without it the
market value stands in. Business rates on a company's `realEstate`, on its `annualValue` (the rateable value);
without one no charge is made (flagged).


## FT review (2026-11-21): non-resident rates and the £40,000 de minimis
Sources (legislation.gov.uk point in time 2025-07-01; sha256 in `law/SHA256SUMS`):
* **FA 2003 s. 75ZA (1)** (`fa2003_s75za_2025-07-01`; inserted by FA 2021 Sch. 16 para. 2): "In its application for
  the purpose of determining the amount of tax chargeable in respect of a chargeable transaction that is a
  non-resident transaction, this Part has effect as if 2% were added to each rate specified in the rate-specifying
  provisions." **(2)**: "(a) in section 55(1B), Table A; (b) in Schedule 4ZA, in paragraph 1(2), Table A; ... (e) in
  Schedule 6ZA, in paragraph 4, Table A". 2 points on every slice of a table, the nil slice included, is 2 % of the
  whole consideration on top (`nonResidentBp := 200`); s. 55 Table B (non-residential) is not listed.
* **Sch. 9A para. 2 (1)** (`fa2003_sch9a_2025-07-01`): a non-resident transaction needs "(b) the main subject-matter
  of the transaction consists of— (i) a major interest in one or more dwellings" and "(d) the de minimis threshold is
  exceeded"; **para. 2 (3) (a)**: "the chargeable consideration for the transaction is £40,000 or more".
* **Sch. 4ZA para. 3 (1) (c), (2)** (`fa2003_sch4za_2025-07-01`): a single-dwelling purchase by an individual is a
  higher rates transaction only if "Conditions A to D are met"; "Condition A is that the chargeable consideration for
  the transaction is £40,000 or more."
The entity's `nonResident` flag stands for the Sch. 9A paras. 3-6 test (183 days); `additionalHome` for Conditions B-D.
-/

namespace UkGlobal.Property
open TaxKernel TaxKernel.Global

def d0 : TransferDuty :=
  { name := "Stamp duty land tax (residential)",   sched := Schedule.ofList [(0, 0), (125000, 200), (250000, 500), (925000, 1000), (1500000, 1200)],   kinds := [.home],   firstHomeCap := 500000,   firstHomeSched := Schedule.ofList [(0, 0), (300000, 500)],   additionalBp := 500, nonResidentBp := 200 }

-- provenance: property (well-formedness of the parameter record)
theorem d0_valid : TaxKernel.Global.TransferDuty.wf d0 = true := by decide

def d1 : TransferDuty :=
  { name := "Stamp duty land tax (non-residential)",   sched := Schedule.ofList [(0, 0), (150000, 200), (250000, 500)],   kinds := [.realEstate, .land] }

-- provenance: property (well-formedness of the parameter record)
theorem d1_valid : TaxKernel.Global.TransferDuty.wf d1 = true := by decide
/-- LGFA 1992 s. 5 (2): band upper limits (1.4.1991 values) for A-G; above G is H. -/
def ctBandLimits : List Int := [40000, 52000, 68000, 88000, 120000, 160000, 320000]
/-- LGFA 1992 s. 5 (1): ninths of Band D, bands A-H. -/
def ctRatios : List Int := [6, 7, 8, 9, 11, 13, 15, 18]
/-- The band index (0 = A ... 7 = H) of a 1991 value. -/
def ctBand (v : Int) : Nat := (ctBandLimits.filter (fun l => l < v)).length
/-- LGFA 1992 s.74(1)-(2): Scottish 1991-value band upper limits. -/
def scottishBandLimits : List Int := [27000, 35000, 45000, 58000, 80000, 106000, 212000]
/-- Scottish council-tax band index (A=0 to H=7). -/
def scottishBand (v : Int) : Nat := (scottishBandLimits.filter (fun l => l < v)).length
/-- LGFA 1992 s. 5(6) and s. 74(5): explicit valuation-list band A-H (index 0..7) shown on an asset record. -/
def parseBandIdx (s : String) : Option Nat :=
  match s with
  | "A" | "a" => some 0 | "B" | "b" => some 1 | "C" | "c" => some 2 | "D" | "d" => some 3
  | "E" | "e" => some 4 | "F" | "f" => some 5 | "G" | "g" => some 6 | "H" | "h" => some 7
  | _ => none
def assetBandIdx (g : CanonGlobal) (i : Nat) : Option Nat :=
  parseBandIdx (strField ((TaxKernel.K.«assets».arr g.raw).toList.getD i Lean.Json.null) "band")
/-- L057 (reviewer D9 2026-12-12): the UK nation a line's `region` names, read once (the rules tested the text, with its
spelling variants, rule by rule). `ofAsset`: the forms the council-tax and business-rate rules accept (the names, the
ONS codes S12… / W06… / N09…, a `Scotland:<authority>` key); `ofPurchase`: only the names the LBTT / LTT rules accept,
as they did (an ONS code on a purchase stays `englandOrUnstated`). Anything else is England or not stated (the
English rules, which read the ONS authority code where they need it). -/
inductive UkNation where
  | englandOrUnstated | scotland | wales | northernIreland
  deriving Repr, DecidableEq, Inhabited, BEq

def UkNation.ofAsset (r : String) : UkNation :=
  if r == "Scotland" || r == "scotland" || r.startsWith "Scotland:" || r.startsWith "S12" then .scotland
  else if r == "Wales" || r == "wales" || r.startsWith "W06" then .wales
  else if r == "Northern Ireland" || r == "northern ireland" || r.startsWith "N09" then .northernIreland
  else .englandOrUnstated

def UkNation.ofPurchase (r : String) : UkNation :=
  if r == "Scotland" || r == "scotland" then .scotland
  else if r == "Wales" || r == "wales" then .wales
  else .englandOrUnstated

-- provenance: regression (the readers on the forms the rules accepted)
#guard ["Scotland", "scotland", "Scotland:Glasgow City", "S12000049", "Wales", "wales", "W06000015", "Northern Ireland",
  "northern ireland", "N09000003", "E09000001", "", "London"].map UkNation.ofAsset ==
  [.scotland, .scotland, .scotland, .scotland, .wales, .wales, .wales, .northernIreland, .northernIreland, .northernIreland,
   .englandOrUnstated, .englandOrUnstated, .englandOrUnstated]
#guard ["Scotland", "scotland", "Wales", "wales", "S12000049", "W06000015", "Northern Ireland", ""].map UkNation.ofPurchase ==
  [.scotland, .scotland, .wales, .wales, .englandOrUnstated, .englandOrUnstated, .englandOrUnstated, .englandOrUnstated]

/-- LGFA 1992 s. 119(5): "This Act does not extend to Northern Ireland." -/
def isNorthernIrelandRegion (r : String) : Bool := UkNation.ofAsset r == .northernIreland
/-- LGFA 1992 s. 5(1A), (3): Wales has 9 valuation bands A-I (1.4.2003 values, S.I. 2003/3046) and Welsh precepts (unmodelled). -/
def isWalesRegion (r : String) : Bool := UkNation.ofAsset r == .wales
/-- LGFA 1992 s. 74(1)-(2), s. 119(4): Scottish council-tax region identifier. -/
def isScotlandRegion (r : String) : Bool := UkNation.ofAsset r == .scotland
/-- Westminster Band D fallback in pence (MHCLG Table 9) when the 2025 English authority code is absent. -/
def westminsterBandD : Int := 101900
/-- 2025-26 Band D base by English or mapped Scottish authority; LGFA 1992 ss. 5(1)-(2),(6), 74(1)-(2),(5). -/
def councilTaxByBand (v : Int) (bandOpt : Option Nat := none) (region : String := "") (year : Nat := 2025) : Int :=
  if year == 2025 && region.startsWith "Scotland:" then
    CouncilTaxRates.scotlandTaxByBand region (bandOpt.getD (scottishBand v))
  else
    let bandD := if year == 2025 then CouncilTaxRates.bandD region westminsterBandD else westminsterBandD
    divR .down (bandD * ctRatios.getD (bandOpt.getD (ctBand v)) 18) 900
def councilTax (v : Int) (region : String := "") (year : Nat := 2025) : Int :=
  councilTaxByBand v none region year
/-- 2025-26 multipliers, tenths of a penny per pound (BRIL 4/2024). -/
def standardMultiplier : Int := 555
def smallBusinessMultiplier : Int := 499
/-- SI 2024/111 reg. 2: M = D where A is not more than £50,999, else B. -/
def multiplierFor (rv : Int) : Int := if rv ≤ 50999 then smallBusinessMultiplier else standardMultiplier
/-- Sch. 4ZA para. 1 over a full year (A x M), whole pounds rounded down. -/
def businessRates (rv : Int) : Int := divR .down (pos rv * multiplierFor rv) 1000
/-- L057 (reviewer D10 2026-12-12): a `Scotland:<authority>` key of the year's council-tax table (2025, 2026; other years none),
read once for the rules below (they tested the line's region text inline). -/
def scotlandMapped (year : Nat) (region : String) : Bool :=
  region.startsWith "Scotland:" && (if year == 2026 then CouncilTaxRates.scotlandTaxByAuthority26 else if year == 2025 then CouncilTaxRates.scotlandTaxByAuthority else []).any (fun row => row.1 == region)

/-- LGFA 1992 s. 74(1)-(2): unmapped Scottish region gets no charge (marked unsupported), never £0 or Westminster. -/
def scotlandUnmapped25 (g : CanonGlobal) (region : String) : Bool :=
  isScotlandRegion region && !(g.year == 2025 && region.startsWith "Scotland:" && CouncilTaxRates.scotlandTaxByAuthority.any (fun row => row.1 == region))
/-- LGFA 1992 ss. 5(1A),(3), 74(1)-(2), 119(3)-(5): exclude NI, Wales, and unmapped Scottish dwellings from English fallback. -/
def councilTaxExcluded25 (g : CanonGlobal) (region : String) : Bool :=
  isNorthernIrelandRegion region || isWalesRegion region || scotlandUnmapped25 g region

def councilTaxCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.assets.zipIdx.filter fun (a, _) => a.kind == .home && !councilTaxExcluded25 g a.region).map fun (a, i) =>
    let bandOpt := assetBandIdx g i
    let byScottishAuthority := g.year == 2025 && scotlandMapped 2025 a.region
    let byArea := g.year == 2025 && CouncilTaxRates.isAreaBandD25 a.region
    let byAuthority := byArea || (g.year == 2025 && CouncilTaxRates.bandDByONS.any (fun row => row.1 == a.region))
    let label := if byScottishAuthority then "Council tax (Scotland authority)"
      else if byAuthority then "Council tax (England authority)" else "Council tax (Westminster)"
    charge .propertyRecurrent label a.statutoryValue (fun v => v) (fun v => councilTaxByBand v bandOpt a.region g.year)
      (event := s!"asset {i + 1}") (level := .local)
      (statute := if byScottishAuthority then
        "LGFA 1992 s.74(1)-(2),(5); Scottish Government, Council Tax by Band 2025-26, CTAS 2025"
        else if byArea then
          "LGFA 1992 ss. 1(2)(a), 5(1)-(2),(6), 30(1)-(2),(10)-(11), 31A, 36(1), 40; MHCLG 2025-26 Table 9 / CTR1 Line 17 area Band D council tax (incl. local and major precepts)"
        else if byAuthority then
          "LGFA 1992 ss. 5(1)-(2),(6), 30(1)-(2), 31A, 36(1); MHCLG 2025-26 Tables 8a/8c Band D authority amounts, excluding parish precepts"
        else "LGFA 1992 s. 5 (1), (2), (6); Westminster Band D 2025-26 £1,019.00 (MHCLG Table 9 fallback)")
/-- LGFA 1988 s. 151(3) (Part III does not extend to Scotland or Northern Ireland) and Sch. 4ZA para. 10(9)-(9A),
Sch. 7 Pt. A1 para. A1 (English non-domestic rating multipliers apply in relation to England only; Wales uses Sch. 7 Pt. 1). -/
def isNonEnglandBusinessRateRegion (region : String) : Bool :=
  isNorthernIrelandRegion region || isWalesRegion region || isScotlandRegion region

def businessRateCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company then [] else
  (g.assets.zipIdx.filter fun (a, _) => a.kind == .realEstate && 0 ≤ a.annualValue && !isNonEnglandBusinessRateRegion a.region).map fun (a, i) =>
    charge .propertyRecurrent "Non-domestic rates (England)" a.annualValue (fun v => v) (fun v => businessRates v)
      (event := s!"asset {i + 1}")
      (statute := "LGFA 1988 ss. 43, 151(3), Sch. 4ZA paras. 1, 10(9), Sch. 7 Pt. A1; SI 2024/111 reg. 2; multipliers 2025-26 55.5p / 49.9p (BRIL 4/2024)")

/-- FA 2003 Sch. 4ZA para. 3 (2) (Condition A) and Sch. 9A para. 2 (1) (d), (3) (a): neither the higher rates nor the
non-resident rates apply where the chargeable consideration is under £40,000. -/
def deMinimis (p : Purchase) : Purchase :=
  if p.price < 40000 then { p with additionalHome := false, nonResident := false } else p
/-- Residential SDLT on one purchase: s. 55 Table A, Sch. 4ZA, Sch. 6ZA, s. 75ZA, with the de minimis. -/
def sdlt (p : Purchase) : Int := d0.amount (deMinimis p)

/-! ## Devolved residential transfer taxes (2025)
LBTT: LBTT(S) Act 2013 ss. 24-26; SSI 2015/126 Schedule Table A (original bands restored after temporary
2020-21 variation), https://www.legislation.gov.uk/ssi/2015/126/schedule/made . Sch. 4A paras. 1, 3
(SSI 2018/221 Schedule, https://www.legislation.gov.uk/ssi/2018/221/schedule/made): qualifying first buyer,
first £175,000 relieved, no price cap; not where Sch. 2A applies. Sch. 2A paras. 2, 4: ADS on at least
£40,000; 8 % of full consideration from 5 December 2024 (SSI 2024/367 art. 2).
LTT: 2017 Act s. 24 and Sch. 5 para. 3 (£40,000 minimum higher-rate purchase); WSI 2018/128 Schedule Tables 1-2,
dated 2025-07-01: https://www.legislation.gov.uk/wsi/2018/128/schedule/2025-07-01 . Higher bands are a distinct
schedule, not a uniform uplift. The existing firstHome/additionalHome flags represent satisfied relief or
higher-rate conditions; linked purchases, leases, repayment conditions and multiple dwellings remain unsupported.
This addition is limited to 2025 residential purchases; other years and devolved non-residential taxes are unread.
-/
def lbttSched : Schedule := Schedule.ofList [(0, 0), (145000, 200), (250000, 500), (325000, 1000), (750000, 1200)]

-- provenance: property (well-formedness of the parameter record)
theorem lbttSched_valid : TaxKernel.Schedule.wf lbttSched = true := by decide
def lttSched : Schedule := Schedule.ofList [(0, 0), (225000, 600), (400000, 750), (750000, 1000), (1500000, 1200)]

-- provenance: property (well-formedness of the parameter record)
theorem lttSched_valid : TaxKernel.Schedule.wf lttSched = true := by decide
def lttHigherSched : Schedule := Schedule.ofList [(0, 500), (180000, 850), (250000, 1000), (400000, 1250), (750000, 1500), (1500000, 1700)]

-- provenance: property (well-formedness of the parameter record)
theorem lttHigherSched_valid : TaxKernel.Schedule.wf lttHigherSched = true := by decide
def lbtt (p : Purchase) : Int :=
  let ads := p.additionalHome && decide (40000 ≤ p.price)
  let relief := if p.firstHome && !ads then lbttSched.ticks (min (pos p.price) 175000) else 0
  divR .down (lbttSched.ticks (pos p.price) - relief + (if ads then 800 * pos p.price else 0)) BP
def ltt (p : Purchase) : Int :=
  (if p.additionalHome && decide (40000 ≤ p.price) then lttHigherSched else lttSched).tax {} (pos p.price)
def regionalHomeCharges25 (g : CanonGlobal) : List Charge :=
  (g.purchases.zipIdx.filter fun (p, _) => p.kind == .home && (UkNation.ofPurchase p.region != .englandOrUnstated)).map fun (p, i) =>
    let sc := UkNation.ofPurchase p.region == .scotland
    charge .transactions (if sc then "Land and buildings transaction tax" else "Land transaction tax")
      p.price id (fun _ => if sc then lbtt p else ltt p) (event := s!"purchase {i + 1}") (level := .state)
      (statute := if sc then "LBTT(S) Act 2013 ss. 24-26, Sch. 4A paras. 1, 3; SSI 2015/126 Sch. Table A; Sch. 2A paras. 2, 4, SSI 2024/367 art. 2 (8 % ADS)"
        else "LTT Act 2017 s. 24, Sch. 5 para. 3; WSI 2018/128 Sch. Tables 1-2 at 2025-07-01")
/-! model review, 2 Dec 2026 (CALC-UK-1). LBTT on a non-residential lease in Scotland, legislation.gov.uk texts read 2 Dec 2026.
LBTT(S) Act 2013 Sch. 19 para. 4: "Calculate the net present value (NPV) of the rent payable over the term of the
lease"; "For each tax band, multiply so much of the NPV as falls within the band by the tax rate for that band";
para. 6: NPV = the sum over the years i = 1 .. n of r_i / (1 + T)^i; para. 7 (1): the temporal discount rate "is 3.5%".
SSI 2015/126 Sch. Table C (as amended by SSI 2020/24): NPV up to £150,000 0 %, over £150,000 up to £2 million 1 %,
over £2 million 2 %. Consideration other than rent (para. 8) bears Table B (0 % to £150,000, 1 % to £250,000, 5 %
above; SSI 2018/372); para. 9 (2): where the relevant rent is at least £1,000 "the nil rate tax band does not apply
in relation to the consideration other than rent". Read from a purchases[] record with region Scotland that is not a
home: `leaseAnnualRent` (the same rent each year, VAT included), `leaseTermYears`, `price` = the premium (0 = none).
Not modelled: the three-yearly review returns (para. 10), variable rents, linked leases. -/
def lbttLeaseNpv (rent : Int) (years : Nat) : Int :=
  let r := (List.range years).foldl (fun (acc : Int × Int) _ =>
    let f := acc.1 * 1000 / 1035
    (f, acc.2 + pos rent * f)) ((1000000000000000 : Int), (0 : Int))
  r.2 / 1000000000000000
def lbttLeaseRentTax (npv : Int) : Int :=
  (pos (min npv 2000000 - 150000) + pos (npv - 2000000) * 2) / 100
def lbttLeasePremiumTax (premium rent : Int) : Int :=
  let nilBand : Int := if rent ≥ 1000 then 0 else 150000
  (pos (min premium 250000 - nilBand) + pos (premium - 250000) * 5) / 100
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard lbttLeaseRentTax (lbttLeaseNpv 100000 10) == 6816 ∧ lbttLeasePremiumTax 300000 50000 == 5000 ∧ lbttLeasePremiumTax 200000 0 == 500

def scotLeaseCharges (g : CanonGlobal) : List Charge :=
  let raw := TaxKernel.K.«purchases».arr g.raw
  (g.purchases.zipIdx.filter fun (p, i) =>
      (UkNation.ofPurchase p.region == .scotland) && p.kind != .home &&
      TaxKernel.K.«leaseAnnualRent».int (raw[i]?.getD Lean.Json.null) > 0 &&
      TaxKernel.K.«leaseTermYears».int (raw[i]?.getD Lean.Json.null) > 0).map fun (p, i) =>
    let j := raw[i]?.getD Lean.Json.null
    let rent := TaxKernel.K.«leaseAnnualRent».int j
    let npv := lbttLeaseNpv rent (TaxKernel.K.«leaseTermYears».nat j)
    charge .transactions "Land and buildings transaction tax (non-residential lease)" npv id
      (fun _ => lbttLeaseRentTax npv + lbttLeasePremiumTax (pos p.price) rent)
      (event := s!"purchase {i + 1}") (level := .state)
      (statute := "LBTT(S) Act 2013 Sch. 19 paras. 4, 6, 7 (1) (NPV of the rent at 3.5 %), 8, 9 (2); SSI 2015/126 Sch. Tables B and C (SSI 2018/372, SSI 2020/24)")

def transferCharges (g : CanonGlobal) : List Charge :=
  -- f29 correction (2026-11-26): LBTT and LTT also on the 2026 key (it charged SDLT on a Scottish or Welsh home).
  -- Revenue Scotland, https://revenue.scot/taxes/land-buildings-transaction-tax/residential-property (fetched
  -- 2026-11-26): "LBTT rates and bands for residential transactions as of 1 April 2021: Up to £145,000 0%; £145,001 to
  -- £250,000 2%; £250,001 to £325,000 5%; £325,001 to £750,000 10%; Over £750,000 12%"; first-time buyers' nil band
  -- £175,000. gov.wales/land-transaction-tax-rates-and-bands (fetched 2026-11-26, last updated 10 December 2024): main
  -- rates "on or after 10 October 2022" and higher rates "on or after 11 December 2024" are the current tables.
  -- The 8 % ADS (SSI 2024/367) was not re-read for 2026: no later instrument is cited on the Revenue Scotland page.
  -- FA 2003 s. 48(1)(a) (at 2025-07-01, current through 2026; Scotland Act 2012 s. 29(2), Wales Act 2014 s. 16(2)):
  -- "'chargeable interest' means— (a) an estate, interest, right or power in or over land in England or Northern Ireland".
  -- Neither residential (d0) nor non-residential (d1) SDLT applies to land in Scotland or Wales on 2025 or 2026 keys.
  let devolved := fun (p : Purchase) =>
    UkNation.ofPurchase p.region != .englandOrUnstated
  d0.charges ((g.purchases.filter fun p => !devolved p).map deMinimis)
    "FA 2003 ss. 48(1)(a), 55 Table A; Sch. 4ZA (+5 points from £40,000, para. 3 (2)); Sch. 6ZA (first-time buyers); s. 75ZA, Sch. 9A (non-resident +2 points from £40,000, para. 2 (3) (a))"
  ++ d1.charges (g.purchases.filter fun p => !devolved p) "FA 2003 ss. 48(1)(a), 55 Table B"
  ++ (if g.year == 2025 || g.year == 2026 then regionalHomeCharges25 g else [])
  ++ (if g.year == 2026 then scotLeaseCharges g else [])

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4400 transfer duties", id := some UkGlobal.FamilyIds.fam4400TransferDuties, covers := [.transactions],
     run := fun args g prev =>
       transferCharges g },
   { name := "4100 council tax and business rates", id := some UkGlobal.FamilyIds.fam4100CouncilTaxAndBusinessRates, covers := [.propertyRecurrent],
     run := fun args g prev =>
       councilTaxCharges g ++ businessRateCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["UK 4400: legislation.gov.uk 2025-07-01 (bands from 1 April 2025)", "UK 4100: England 2025-26 council tax Band D rates by ONS billing-authority code (MHCLG Tables 8a/8c; parish precepts excluded); Westminster Table 9 fallback where no code is supplied; band limits/ratios LGFA 1992 s. 5; business rates multipliers 2025-26 55.5p / 49.9p (BRIL 4/2024), SI 2024/111 threshold £50,999"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.purchases.any (fun p => (UkNation.ofPurchase p.region != .englandOrUnstated) && ((g.year != 2025 && g.year != 2026) || p.kind != .home)) then ["LBTT/LTT: only 2025 and 2026 residential purchases modelled; devolved non-residential transactions and other years remain unsupported"] else [])
  ++ (if (g.year == 2025 || g.year == 2026) && g.purchases.any (fun p => p.kind == .home && (UkNation.ofPurchase p.region != .englandOrUnstated)) then ["LBTT/LTT: firstHome and additionalHome represent the qualifying statutory conditions; linked transactions, leases, multiple-dwelling relief and repayment conditions not modelled"] else [])
  ++ (if g.entity != .company && g.assets.zipIdx.any (fun (a, i) => a.kind == .home && a.assessed < 0 && (assetBandIdx g i).isNone && !isNorthernIrelandRegion a.region && !isWalesRegion a.region) then ["4100 council tax: no 1991 value given: the market value stands in for the band"] else [])
  ++ (if g.entity != .company && g.assets.any (fun a => a.kind == .home && isNorthernIrelandRegion a.region) then ["4100 property tax: Council Tax does not extend to Northern Ireland (LGFA 1992 s. 119(5)); NI domestic rates (Rates (NI) Order 1977) not modelled"] else [])
  ++ (if g.entity != .company && g.assets.any (fun a => a.kind == .home && isWalesRegion a.region) then ["4100 council tax: Welsh billing authorities and 9-band A-I scale (LGFA 1992 s. 5(1A), (3)) not modelled"] else [])
  ++ (if g.entity != .company && g.assets.any (fun a => a.kind == .home && isScotlandRegion a.region && !(scotlandMapped g.year a.region)) then ["4100 council tax: Scottish authority not modelled (LGFA 1992 s. 74)"] else [])
  ++ (if g.entity != .company && g.assets.any (fun a => a.kind == .realEstate || a.kind == .land) then ["4100 council tax: let or empty dwellings (tenant liability, empty-home premiums) and discounts (single person s. 11, 25 %) not applied"] else [])
  ++ (if g.entity == .company && g.assets.any (fun a => a.kind == .realEstate && isNonEnglandBusinessRateRegion a.region) then ["4100 business rates: English non-domestic rating multipliers (LGFA 1988 ss. 43, 151(3), Sch. 4ZA para. 10(9), Sch. 7 Pt. A1) apply in England only; Scottish, Welsh (Sch. 4ZA para. 10(9A)), and Northern Ireland non-domestic rates not modelled"] else [])
  ++ (if g.entity == .company && g.assets.any (fun a => a.kind.isRealEstate && !isNonEnglandBusinessRateRegion a.region && a.annualValue < 0) then ["4100 business rates: no rateable value (annualValue) given: no charge made"] else [])
  ++ (if g.entity == .company && g.assets.any (fun a => a.kind.isRealEstate && !isNonEnglandBusinessRateRegion a.region) then ["4100 business rates: reliefs (small business rate relief SI 2023/1250, retail/hospitality/leisure, charitable, empty property) not applied"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard d0.amount { kind := .home, price := 200000 } == 1500
#guard d0.amount { kind := .home, price := 2000000 } == 153750
#guard d0.amount { kind := .home, price := 500000, firstHome := true } == 10000
#guard d0.amount { kind := .home, price := 500001, firstHome := true } == 15000
#guard d0.amount { kind := .home, price := 300000, additionalHome := true } == 20000
#guard d1.amount { kind := .realEstate, price := 200000 } == 1000
#guard d1.amount { kind := .realEstate, price := 2000000 } == 89500
-- MHCLG Table 9, Westminster: A 679.33, D 1,019.00, H 2,038.00 (pence dropped)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard councilTax 40000 == 679
#guard councilTax 40001 == 792
#guard councilTax 88000 == 1019
#guard councilTax 88001 == 1245
#guard councilTax 320000 == 1698
#guard councilTax 320001 == 2038
-- LGFA 1992 ss. 1(2)(a), 30(1)-(2),(10)-(11): MHCLG 2025-26 Table 9 area Band D (Common Council £1,274.07, Isles of Scilly £1,950.03)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard councilTax 88000 "E09000001" 2025 == 1274
#guard councilTax 88000 "E06000053" 2025 == 1950
#guard councilTax 88000 "E09000007" 2025 == 2106 -- Camden: CTR1 2025-26 Line 17 GBP 2106.69; LGFA 1992 s. 30(2)
#guard councilTax 88000 "E09000033" 2025 == 1019
#guard scottishBand 27000 == 0
#guard scottishBand 27001 == 1
#guard scottishBand 35000 == 1
#guard scottishBand 35001 == 2
#guard scottishBand 45000 == 2
#guard scottishBand 45001 == 3
#guard scottishBand 58000 == 3
#guard scottishBand 58001 == 4
#guard scottishBand 80000 == 4
#guard scottishBand 80001 == 5
#guard scottishBand 106000 == 5
#guard scottishBand 106001 == 6
#guard scottishBand 212000 == 6
#guard scottishBand 212001 == 7
#guard councilTax 88000 "E09000007" 2024 == 1019
-- SI 2024/111: small business multiplier up to £50,999; LGFA 1988 ss. 43, 151(3), Sch. 4ZA para. 10(9)-(9A): England only
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard businessRates 50999 == 25448
#guard businessRates 51000 == 28305
#guard businessRates 0 == 0
#guard (businessRateCharges { (default : CanonGlobal) with entity := .company, year := 2025, assets := [{ kind := .realEstate, value := 0, annualValue := 51000, region := "E09000001" }] }).map (·.due) == [28305]
#guard (businessRateCharges { (default : CanonGlobal) with entity := .company, year := 2025, assets := [{ kind := .realEstate, value := 0, annualValue := 51000 }] }).map (·.due) == [28305]
#guard (businessRateCharges { (default : CanonGlobal) with entity := .company, year := 2025, assets := [{ kind := .realEstate, value := 0, annualValue := 51000, region := "Scotland" }] }).length == 0
#guard (businessRateCharges { (default : CanonGlobal) with entity := .company, year := 2025, assets := [{ kind := .realEstate, value := 0, annualValue := 51000, region := "Wales" }] }).length == 0
#guard (businessRateCharges { (default : CanonGlobal) with entity := .company, year := 2025, assets := [{ kind := .realEstate, value := 0, annualValue := 51000, region := "Northern Ireland" }] }).length == 0
-- s. 75ZA: 2 points on every slice of s. 55 Table A (1,500 + 2 % of 200,000)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sdlt { kind := .home, price := 200000, nonResident := true } == 5500
-- s. 75ZA (2) (e): Sch. 6ZA Table A 2 % to 300,000 and 7 % to 500,000
#guard sdlt { kind := .home, price := 400000, firstHome := true, nonResident := true } == 13000
-- s. 75ZA (2) (b): Sch. 4ZA Table A 7 / 9 / 12 %
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sdlt { kind := .home, price := 300000, additionalHome := true, nonResident := true } == 26000
-- Sch. 4ZA para. 3 (2) and Sch. 9A para. 2 (3) (a): the £40,000 edges
#guard sdlt { kind := .home, price := 39999, additionalHome := true } == 0
#guard sdlt { kind := .home, price := 40000, additionalHome := true } == 2000
#guard sdlt { kind := .home, price := 39999, nonResident := true } == 0
#guard sdlt { kind := .home, price := 40000, nonResident := true } == 800
#guard sdlt { kind := .home, price := 39999, additionalHome := true, nonResident := true } == 0
-- s. 75ZA (2) does not list Table B: no non-resident rate on non-residential property
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard d1.amount { kind := .realEstate, price := 200000, nonResident := true } == 1000

-- Revenue Scotland published examples: £235,000 -> £1,800; £875,000 -> £63,350.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard lbtt { kind := .home, price := 235000 } == 1800
#guard lbtt { kind := .home, price := 875000 } == 63350
#guard lbtt { kind := .home, price := 235000, firstHome := true } == 1200
#guard lbtt { kind := .home, price := 39999, additionalHome := true } == 0
#guard lbtt { kind := .home, price := 40000, additionalHome := true } == 3200
-- WSI 2018/128 Sch. Tables 1-2, 2025: standard £300,000 -> £4,500; higher £300,000 -> £19,950.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ltt { kind := .home, price := 300000 } == 4500
#guard ltt { kind := .home, price := 300000, firstHome := true } == 4500
#guard ltt { kind := .home, price := 300000, additionalHome := true } == 19950
#guard ltt { kind := .home, price := 39999, additionalHome := true } == 0
#guard ltt { kind := .home, price := 40000, additionalHome := true } == 2000

-- FA 2003 s. 48(1)(a): SDLT (Table A and Table B) applies to land in England or Northern Ireland, not Scotland or Wales
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (transferCharges { (default : CanonGlobal) with year := 2025, purchases := [{ kind := .realEstate, price := 200000, region := "Scotland" }] }).length == 0
#guard (transferCharges { (default : CanonGlobal) with year := 2026, purchases := [{ kind := .realEstate, price := 200000, region := "Wales" }] }).length == 0
#guard (transferCharges { (default : CanonGlobal) with year := 2025, purchases := [{ kind := .realEstate, price := 200000 }] }).length == 1
#guard (transferCharges { (default : CanonGlobal) with year := 2026, purchases := [{ kind := .realEstate, price := 200000 }] }).length == 1

-- LGFA 1992 ss. 5(1A),(3),(6), 74(1)-(2),(5), 119(3)-(5): territorial scope and explicit valuation-list band
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (councilTaxCharges { (default : CanonGlobal) with year := 2025, assets := [{ kind := .home, value := 200000, region := "Northern Ireland" }] }).length == 0
#guard (councilTaxCharges { (default : CanonGlobal) with year := 2025, assets := [{ kind := .home, value := 200000, region := "N09000003" }] }).length == 0
#guard (councilTaxCharges { (default : CanonGlobal) with year := 2025, assets := [{ kind := .home, value := 200000, region := "Wales" }] }).length == 0
#guard (councilTaxCharges { (default : CanonGlobal) with year := 2025, assets := [{ kind := .home, value := 200000, region := "Scotland" }] }).length == 0
#guard (councilTaxCharges { (default : CanonGlobal) with year := 2025, assets := [{ kind := .home, value := 88000, region := "E09000001" }] }).length == 1
#guard (councilTaxCharges { (default : CanonGlobal) with year := 2025, assets := [{ kind := .home, value := 58000, region := "Scotland:City of Edinburgh" }] }).length == 1
#guard councilTaxByBand 450000 (parseBandIdx "D") "E09000001" 2025 == 1274

/-- L057 (reviewer D10 2026-12-12): a region the UK rules name: a nation form (`UkNation.ofAsset` / `ofPurchase`) or a key of the
council-tax tables (ONS authority codes 2025 / 2026, the 2025 area table, `Scotland:<authority>` 2025 / 2026). -/
def ukRegionDeclared (r : String) : Bool :=
  UkNation.ofAsset r != .englandOrUnstated || UkNation.ofPurchase r != .englandOrUnstated
    || CouncilTaxRates.bandDByONS.any (·.1 == r) || CouncilTaxRates.bandDByONS26.any (·.1 == r) || CouncilTaxRates.isAreaBandD25 r
    || CouncilTaxRates.scotlandTaxByAuthority.any (·.1 == r) || CouncilTaxRates.scotlandTaxByAuthority26.any (·.1 == r)

/-- L057 (reviewer D10): every `region` of the line the UK rules do not name, in `"assumedInputs"` (read as England / not
stated: the English defaults, never a rule by that place). -/
def placeNotes (g : CanonGlobal) : List String :=
  TaxKernel.Global.regionNotes "the UK places (nations, ONS authority codes and council-tax areas the council-tax, business-rate, LBTT and LTT rules name)" ukRegionDeclared g

-- provenance: regression (the 2025 Scottish key test equals the inline text test it replaced; an unnamed place is reported)
#guard ["Scotland:Glasgow City", "Scotland:Nowhere", "Scotland", "S12000049", ""].all (fun r =>
  scotlandMapped 2025 r == (r.startsWith "Scotland:" && CouncilTaxRates.scotlandTaxByAuthority.any (fun row => row.1 == r)))
#guard (placeNotes { (default : CanonGlobal) with company := { region := "elsewhere-D10" } }).length == 1
  && (placeNotes { (default : CanonGlobal) with company := { region := "Wales" } }).isEmpty

end UkGlobal.Property

-- B5 statute tests: begin (expected values from the anchored band limits (Anchors.lean) and the quoted provision; not the model's output)
-- provenance: statute (Local Government Finance Act 1992 s. 5 (2): England bands A "values not exceeding £40,000", B "exceeding £40,000 but not exceeding £52,000", C to £68,000, D to £88,000, E to £120,000, F to £160,000, G to £320,000, H "exceeding £320,000", via anchor anchor_UkGlobal_Property_ctBandLimits): band index (A = 0 ... H = 7) at each limit and £1 above
#guard UkGlobal.Property.ctBand 40000 == 0
#guard UkGlobal.Property.ctBand 40001 == 1
#guard UkGlobal.Property.ctBand 52000 == 1
#guard UkGlobal.Property.ctBand 52001 == 2
#guard UkGlobal.Property.ctBand 68001 == 3
#guard UkGlobal.Property.ctBand 88000 == 3
#guard UkGlobal.Property.ctBand 88001 == 4
#guard UkGlobal.Property.ctBand 120001 == 5
#guard UkGlobal.Property.ctBand 160001 == 6
#guard UkGlobal.Property.ctBand 320000 == 6
#guard UkGlobal.Property.ctBand 320001 == 7
-- B5 statute tests: end
