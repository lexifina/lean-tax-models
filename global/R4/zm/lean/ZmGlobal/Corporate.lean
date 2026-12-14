import R4Common
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Zambia 2025: corporate income tax (1200) and withholding (generated from `R4/specs/zm.json`)

Zambia Revenue Authority, 'Tax information' page (`global/R4/fetch/zm8/`, live copy of 2026-11-21 and an archived copy of 2025-05-16, SHA256SUMS); Income Tax (Amendment) Acts 2023-2025 (`world/B09-southern-africa/zm/law/`). The consolidated Income Tax, VAT and Customs and Excise Acts are not held. Pass 9: amendment Acts from parliament.gov.zm (/acts-of-parliament → /node/<n> → sites/default/files/documents/acts/*.pdf): Customs and Excise (Amendment) Acts No. 25 of 2022, No. 25 of 2023, No. 24 of 2024 (in operation 1 Jan 2025) and No. 11 of 2025 (published 19 Aug 2025); Income Tax (Amendment) Acts No. 17 of 2018, No. 15 of 2019, No. 43 of 2021, No. 24 of 2022, No. 22 of 2023, No. 22 of 2024 (1 Jan 2025) and No. 10 of 2025 (published 19 Aug 2025). Texts and SHA256SUMS in `R4/fetch/zm9/` (pdftotext -layout). The consolidated Acts (Cap. 322, Cap. 323) are not held: only rates whose figure and unit are printed in an amending Act are modelled.

ZRA, Tax information, Income Tax (worked example): a taxable income of K1 250 000 at the 30 % rate gives K375 000; the page adds that some sectors have other rates set in the Charging Schedule (agriculture 10 %). The Income Tax (Amendment) Act 2024 s. 15 amends paragraph 5 of the Charging Schedule for sector items (e.g. copper-cathode products 20 %), not the general rate. Grade B: guide, not the Act; the sentence is on the live page (2026), not in the 2025-05-16 capture.

Act No. 17 of 2018 s. 17 (c): "in paragraph 6 (1) ... by the deletion of item (b) and the substitution therefor of the following: (b) the rate of twenty percent for— (i) dividends payable to non-residents; and (ii) payments to non-resident contractors"; Act No. 15 of 2019 s. 11: "(x) tax required to be deducted from the payment of interest, except interest on Treasury Bills and Government bonds to a non-resident, shall be at the rate of twenty percent."; Act No. 43 of 2021: "(iii) by the renumbering of item (x) as item (ix)"; Act No. 10 of 2025 s. 4: "(ix) tax required to be deducted from the payment of interest to a non resident, shall be at the rate of twenty percent." Thirteenth pass (kernel 2.3.0 grade-C withholding): royalty 20 %: ITA Cap. 323 Charging Schedule para 7 (royalties to non-residents 20 %, final), per the ZRA leaflet 'Withholding Taxes' (2023, an archived copy 2023-08-04, `R4/fetch/p13/zm_wht_leaflet_2023.pdf`: royalties 15 % for residents, 20 % for non-residents, final for non-residents); amending Acts 2023-2025 held do not touch the item (official secondary, B)
-/

namespace ZmGlobal
open TaxKernel TaxKernel.Global

/-- Corporate income tax (2025 & 2026):
* Standard rate 30 % (ITA Cap. 323 Charging Schedule para 3).
* Loss offset capped at 50 % of same-source income (lossFull := 0, lossExcessBp := 5000): Income Tax (Amendment) Act No. 22 of 2024
  s. 3 (in operation 1 Jan 2025; held `world/B09-southern-africa/zm/law/ita_amend_22_2024.pdf`, sha256
  `9f0b2709b915ee4883871c1d63ded9208fc0ca81cef12910d8835065650126a2`), substituting ITA Cap. 323 s. 30 (1)-(2):
  "(1) A loss incurred by a person in a charge year from a source shall be deducted from fifty percent of the income of the person
  from the same source on which the loss was incurred." Unchanged for general companies in 2026 (Act No. 17 of 2025 s. 4 adds 70 %
  railway PPP SPV exception only).
* Interest limitation capped at 30 % of tax EBITDA (interestCapBp := 3000, interestSafe := 0): Income Tax (Amendment) Act No. 17 of 2018
  s. 2 (in operation 1 Jan 2019; held `R4/fetch/zm9/zm_act_7852.pdf`, sha256
  `cb11fb104992954ca0d74a9b029c2fedea3b944218ab4885536c9ee228f72f73`), substituting ITA Cap. 323 s. 29 (1) (a):
  "except that a deduction shall not be allowed on gross interest expense that exceeds thirty percent of the tax earnings before interest,
  tax, depreciation and amortisation;" (s. 29 (6) excludes Banking/Pension/Insurance institutions; Act No. 43 of 2021 s. 5 & Act No. 17
  of 2025 s. 3 amend carry-forward & add 2026 railway PPP SPV 70 % exception; general 30 % cap unchanged in 2025 & 2026). -/
def citR : CorpRegime :=
  { name := "Corporate income tax", sched := Schedule.flat 3000, lossFull := 0, lossExcessBp := 5000, interestCapBp := 3000, interestSafe := 0 }

-- provenance: property (well-formedness of the parameter record)
theorem citR_valid : TaxKernel.Global.CorpRegime.wf citR = true := by decide

def minT : R4.MinTax := { bp := 0, fixed := 0, floor := 0, cap := -1, onAssets := false }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard R4.corpTax citR minT { profit := 10000999, turnover := 100000000, lossesForward := 0 } 1 == 3000299
#guard R4.corpTax citR minT { profit := 0, turnover := 1000000000, lossesForward := 0 } 1 == 0
#guard R4.corpTax citR minT { profit := 5000000, turnover := 20000000, lossesForward := 30000000 } 1 == 750000
#guard R4.corpTax citR minT { profit := 5000000, turnover := 20000000, lossesForward := 1000000 } 1 == 1200000
#guard R4.corpTax citR minT { profit := 1000000, turnover := 400000000, lossesForward := 0 } 1 == 300000
#guard R4.corpTax citR minT { profit := 1000000, interestExpense := 500000, ebitda := 1500000 } 1 == 315000
#guard R4.corpTax citR minT { profit := 1000000, interestExpense := 300000, ebitda := 1500000 } 1 == 300000
def whtR : Wht :=
  { name := "Withholding tax on payments to non-residents",
    rules := [{ kind := .dividend, rateBp := 2000, statute := "Charging Schedule para 6 (1) (b) (i) (Act 17/2018): 20 %" },
              { kind := .services, rateBp := 2000, statute := "Charging Schedule para 6 (1) (b) (ii) (Act 17/2018): non-resident contractors 20 %" },
              { kind := .interest, rateBp := 2000, statute := "Charging Schedule para 7 item (ix) (Acts 15/2019, 43/2021, 10/2025): 20 %" },
              { kind := .royalty, rateBp := 2000, statute := "ITA Cap. 323 Charging Schedule para 7 item (v) as inserted by Income Tax (Amendment) Act No. 10 of 2012 p. 7 (held owners/ZM/law/acts/zm_node3182_ita_2012.pdf, sha256 0b4beba7...): royalties to non-residents 20 % final (unchanged 2013-2026; corroborated by ZRA WHT leaflet 2023)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem whtR_valid : TaxKernel.Global.Wht.wf whtR = true := by decide
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard whtR.amount { kind := .dividend, amount := 1000000 } == 200000
#guard whtR.amount { kind := .services, amount := 1000000 } == 200000
#guard whtR.amount { kind := .interest, amount := 1000000 } == 200000
#guard whtR.amount { kind := .royalty, amount := 1000000 } == 200000
/- Small-business Turnover Tax (ITA Cap. 323 s. 64A & Ninth Schedule Part II) when `company.turnoverRegime = true`
and annual turnover does not exceed K5,000,000:
* 2025 (Act No. 22 of 2024 ss. 8, 14 (b), held `R4/fetch/zm9/zm_act_12097.txt` lines 266-270): 0 % on first K12,000,
  5 % on excess up to K5,000,000.
* 2026 (Act No. 17 of 2025 ss. 7 (b), 16 (b), held `R4/zm/law/zm_ita17_2025.pdf.txt` lines 228-232; corroborated by
  ZRA June 2026 `Turnover-Tax.pdf` p. 3 worked example `K6,000 - K2,500 = K3,500 x 5% = K175`): 0 % on first K30,000,
  5 % on excess up to K5,000,000.
* Companies with turnover > K5,000,000 (or `turnoverRegime` absent/false) are assessed under ordinary 30 % CIT. -/
/-- Company sectors from `company.sector` (canonical string or array of strings; absent => `[]`). -/
def companySectorList (g : CanonGlobal) : List String :=
  match (g.raw.getObjValD TaxKernel.K.«company».name).getObjVal? TaxKernel.K.«sector».name with
  | .ok (.str s) => if s.isEmpty then [] else [s]
  | .ok (.arr a) => a.toList.filterMap fun x => match x with | .str s => if s.isEmpty then none else some s | _ => none
  | _ => []

/-- Corporate sector & special-purpose regimes (2025 & 2026):
* Farming / agro-processing (`"agriculture"`): 10 % (ITA Cap. 323 Charging Schedule para 5 (b), Act No. 27 of 2011 p. 9,
  held `owners/ZM/law/acts/zm_node3420_ita27_2011.pdf`, & Act No. 10 of 2012 p. 6, `zm_node3182_ita_2012.pdf`; unchanged 2025 & 2026).
* Non-traditional exports (`"nonTraditionalExports"` / `"nonTraditionalAgroExports"`): ITA Cap. 323 Charging Schedule para 5 (c)
  as substituted by Income Tax (Amendment) Act No. 22 of 2024 s. 15 (a) (i) (in operation 1 Jan 2025; held `R4/fetch/zm9/zm_act_12097.pdf`,
  sha256 `9f0b2709b915ee4883871c1d63ded9208fc0ca81cef12910d8835065650126a2`, p. 367; unchanged in 2026 per Act No. 17 of 2025 s. 17):
  `"(c) the maximum rate of tax on income the Commissioner-General determines as originating from the export of non-traditional
  products is twenty percent, except that where the Commissioner-General determines income as originating from the export of
  non-traditional products from farming or agro-processing, the maximum rate of tax on that income is ten percent;"`
* Manufacture of products made out of copper cathodes (`"copperCathodeManufacturing"` / `"copperCathodeProducts"`): ITA Cap. 323
  Charging Schedule para 5 (f) as substituted by Act No. 22 of 2024 s. 15 (a) (iii) (p. 368; unchanged 2026 per Act No. 17 of 2025 s. 17):
  `"(f) the maximum rate of tax on income received by a company, from the manufacture of products made out of copper cathodes,
  is twenty percent per annum;"`
* Public-Private Partnership SPV (`"pppSpv"` with `1 ≤ company.pppProfitYear ≤ 5`): ITA Cap. 323 Charging Schedule para 5 (l)
  as substituted by Act No. 22 of 2024 s. 15 (a) (iv) (p. 368; unchanged 2026 per Act No. 17 of 2025 s. 17):
  `"(l) the maximum rate of tax charged on the income received by a special purpose vehicle undertaking a public-private partnership
  project under the Public-Private Partnership Act, 2023 shall be fifteen percent from the first year that a public-private partnership
  project makes profit for a period of five years;"`
* Railway-sector PPP SPV (2026 ONLY — `"railwayPppSpv"`, in operation 1 Jan 2026 per Income Tax (Amendment) (No. 2) Act No. 17 of 2025
  s. 1 (2), held `R4/zm/law/zm_ita17_2025.pdf`, sha256 `e8f7f240fb849438829eaf5495c86d758691e5877eb4eae02553a89d497d4d64`):
  - s. 29 (1C) (Act 17/2025 s. 3 (a), p. 269): `"a deduction shall not be allowed on gross interest expense that exceeds seventy
    percent of the tax earnings before interest, tax, depreciation and amortisation"` (`interestCapBp := 7000`);
  - s. 30 (1A) (Act 17/2025 s. 4 (a), p. 270): `"a loss incurred by a special purpose vehicle in the railway sector in a charge year
    from a source shall be deducted from seventy percent of the income of that special purpose vehicle from the same source"` (`lossExcessBp := 7000`);
  - Charging Schedule para 5 (m) (Act 17/2025 s. 17 (b), pp. 275-276): `"despite paragraph (l)"`, rate by `company.pppOperationYear`:
    0 % for years 1-5 (`(i)`), 10 % for years 6-15 (`(ii)`), 12 % for years 16-25 (`(iii)`), 30 % for years 26-28 / beyond (`(iv)`).
* Electronic communications network or service licensee (`"telecom"`): 35 % (ITA Cap. 323 Charging Schedule para 3 (1) (c) as
  substituted by Income Tax (Amendment) Act No. 24 of 2022 s. 13 (c) (i), held `R4/fetch/zm9/zm_act_10830.pdf`, sha256
  `e86eebd91b5ae7cc4987f897afb5106402cae55ad65f750c74b93f61cf6540f8`, p. 538:
  `"(c) on the income of electronic communications network or service licensee, at the rate of thirty five per centum per annum;"`;
  unchanged by Acts 22/2023, 22/2024, 10/2025, 17/2025). -/
def citAgri : CorpRegime :=
  { citR with name := "Corporate income tax (farming / agro-processing, 10 %)", sched := Schedule.flat 1000 }

-- provenance: property (well-formedness of the parameter record)
theorem citAgri_valid : TaxKernel.Global.CorpRegime.wf citAgri = true := by decide

def citCopperCathode : CorpRegime :=
  { citR with name := "Corporate income tax (copper-cathode product manufacture, 20 %)", sched := Schedule.flat 2000 }

-- provenance: property (well-formedness of the parameter record)
theorem citCopperCathode_valid : TaxKernel.Global.CorpRegime.wf citCopperCathode = true := by decide

def citNonTradExport : CorpRegime :=
  { citR with name := "Corporate income tax (non-traditional product exports, 20 %)", sched := Schedule.flat 2000 }

-- provenance: property (well-formedness of the parameter record)
theorem citNonTradExport_valid : TaxKernel.Global.CorpRegime.wf citNonTradExport = true := by decide

def citPppSpv : CorpRegime :=
  { citR with name := "Corporate income tax (PPP SPV, first 5 profitable years, 15 %)", sched := Schedule.flat 1500 }

-- provenance: property (well-formedness of the parameter record)
theorem citPppSpv_valid : TaxKernel.Global.CorpRegime.wf citPppSpv = true := by decide

def citRailwayPpp26 (rateBp : Int) (lbl : String) : CorpRegime :=
  { citR with name := s!"Corporate income tax (railway PPP SPV, {lbl})", sched := Schedule.flat rateBp,
              lossExcessBp := 7000, interestCapBp := 7000 }

def citGemstone : CorpRegime :=
  { citR with name := "Corporate income tax (value addition to gemstones — lapidary & jewellery, 25 %)", sched := Schedule.flat 2500 }

-- provenance: property (well-formedness of the parameter record)
theorem citGemstone_valid : TaxKernel.Global.CorpRegime.wf citGemstone = true := by decide

def citCornStarchMfez : CorpRegime :=
  { citR with name := "Corporate income tax (ZDA-approved corn starch agro-processing in MFEZ/industrial park, 0 %, 2023-2032)", sched := Schedule.flat 0 }

-- provenance: property (well-formedness of the parameter record)
theorem citCornStarchMfez_valid : TaxKernel.Global.CorpRegime.wf citCornStarchMfez = true := by decide

def isCornStarchMfez (g : CanonGlobal) : Bool :=
  let tags := companySectorList g ++ g.company.flags
  tags.contains "cornStarchMfez" || tags.contains "cornStarchIndustrialPark"

/-- ZDA-approved MFEZ / Industrial Park export-manufacturing CIT holiday & 10-year 0 % dividend WHT (2025 & 2026):
ITA Cap. 323 Charging Schedule para 5 (i) & para 6 (1) (e), inserted by Income Tax (Amendment) Act No. 43 of 2021
s. 14 (e) (iii) & (f) (held `R4/fetch/zm9/zm_act_9980.pdf`, sha256
`63634f4422d67e262fb6bbc2e1861f15386759536ed223634394ad0bb42cf33d`, pp. 547-548; unchanged across Acts 24/2022,
22/2023, 22/2024, 10/2025 & 17/2025):
* para 5 (i): `"on the income earned from exports of a business enterprise approved by the Zambia Development Agency
  and carrying on manufacturing activities in a multi-facility economic zone or an industrial park, tax shall be
  charged at— (i) zero percent for a period of ten years starting from the year of commencement of works; (ii) half
  of the standard income tax rate on the business enterprise's profits earned in year eleven to thirteen after the
  commencement of works; and (iii) three quarters of the standard income tax rate on business enterprise's profits
  earned in year fourteen and fifteen after the commencement of works."` (0 % yrs 1-10, 15 % yrs 11-13, 22.5 % yrs 14-15).
* para 6 (1) (e): `"the rate of zero percent per annum— (i) for dividends paid by a company operating in a
  multi-facility economic zone or industrial park under the Zambia Development Agency Act, 2006, on profits made on
  exports; and (ii) for a period of ten years from the time of commencement of works"`. -/
def mfezCommencementYear (g : CanonGlobal) : Int :=
  let coRaw := g.raw.getObjValD TaxKernel.K.«company».name
  let y1 := TaxKernel.K.«mfezYear».int coRaw 0
  if y1 > 0 then y1 else
  let y2 := TaxKernel.K.«commencementYear».int coRaw 0
  if y2 > 0 then y2 else TaxKernel.K.«operationYear».int coRaw 0

def isMfezExportCompany (g : CanonGlobal) : Bool :=
  let tags := companySectorList g ++ g.company.flags
  tags.contains "mfezExport" || tags.contains "industrialParkExport"

def isMfezExportWhtExempt (g : CanonGlobal) : Bool :=
  let yr := mfezCommencementYear g
  isMfezExportCompany g && 1 ≤ yr && yr ≤ 10

def citMfezExport (rateBp : Int) (lbl : String) : CorpRegime :=
  { citR with name := s!"Corporate income tax (ZDA MFEZ/industrial-park export manufacturing, {lbl})", sched := Schedule.flat rateBp }

def citCottonZero (lbl : String) : CorpRegime :=
  { citR with name := s!"Corporate income tax ({lbl}, 0 %)", sched := Schedule.flat 0 }

/-- Non-resident WHT adjusted for ZDA-approved corn starch agro-processing in MFEZ/industrial park
(ITA Cap. 323 Charging Schedule para 6 (1) (f), inserted by Income Tax (Amendment) Act No. 24 of 2022 s. 13 (e),
held `R4/fetch/zm9/zm_act_10830.pdf`, sha256 `e86eebd91b5ae7cc4987f897afb5106402cae55ad65f750c74b93f61cf6540f8`, p. 539;
unchanged in 2025 & 2026):
`"(f) the rate of zero percent per annum for dividends paid by agro processing business approved by the Zambia
Development Agency and carrying on manufacturing of corn starch in a multi facility economic zone or an industrial
park for the 2023 to 2032 charge years."` Other non-resident WHT (interest/royalties/services) remains 20 %. -/
def whtCornStarchMfez : Wht :=
  { whtR with
    rules := whtR.rules.map fun r =>
      if r.kind == .dividend then
        { r with rateBp := 0,
                 statute := "ITA Cap. 323 Charging Schedule para 6 (1) (f) (Act No. 24 of 2022 s. 13 (e), 2023-2032): 0 % WHT on dividends paid by ZDA-approved corn starch MFEZ/industrial-park agro-processing business" }
      else r }

-- provenance: property (well-formedness of the parameter record)
theorem whtCornStarchMfez_valid : TaxKernel.Global.Wht.wf whtCornStarchMfez = true := by decide

/-- Non-resident WHT adjusted for ZDA-approved MFEZ/industrial-park export manufacturing during years 1-10
(ITA Cap. 323 Charging Schedule para 6 (1) (e), inserted by Act No. 43 of 2021 s. 14 (f), held `R4/fetch/zm9/zm_act_9980.pdf`,
sha256 `63634f4422d67e262fb6bbc2e1861f15386759536ed223634394ad0bb42cf33d`, pp. 547-548; unchanged 2025 & 2026). -/
def whtMfezExport : Wht :=
  { whtR with
    rules := whtR.rules.map fun r =>
      if r.kind == .dividend then
        { r with rateBp := 0,
                 statute := "ITA Cap. 323 Charging Schedule para 6 (1) (e) (Act No. 43 of 2021 s. 14 (f); unchanged 2025 & 2026): 0 % WHT on dividends paid on export profits during years 1-10 from commencement of works in MFEZ/industrial park" }
      else r }

-- provenance: property (well-formedness of the parameter record)
theorem whtMfezExport_valid : TaxKernel.Global.Wht.wf whtMfezExport = true := by decide

/-- Non-resident WHT adjusted for a company carrying on mining operations (0 % WHT on dividends; other non-resident WHT remains 20 %):
ITA Cap. 323 Charging Schedule para 6 (1) (c), as substituted by Income Tax (Amendment) Act No. 1 of 2009 s. 17 (e)
(held `owners/ZM/law/acts/zm_node3686_ita1_2009.pdf`, sha256 `2564a498f774c20a2466c103ee8c03c4ed2540d7eafc00445fe75440ed0652d0`,
p. 11: `"(c) at the rate of zero per centum per annum for any dividends paid by any person carrying on mining operations."`;
unchanged 2025 & 2026 across Acts 2011-2025; corroborated by ZRA WHT leaflet 2023 `R4/fetch/p13/zm_wht_leaflet_2023.pdf` p. 2).
Does NOT apply to mineral processing alone (`mineralProcessing`). -/
def isMiningOperations (g : CanonGlobal) : Bool :=
  let tags := companySectorList g ++ g.company.flags
  tags.any (["mining", "miningOperations", "artisanalMining", "smallScaleMining"].contains ·)

def whtMining : Wht :=
  { whtR with
    rules := whtR.rules.map fun r =>
      if r.kind == .dividend then
        { r with rateBp := 0,
                 statute := "ITA Cap. 323 Charging Schedule para 6 (1) (c) (Act No. 1 of 2009 s. 17 (e), held owners/ZM/law/acts/zm_node3686_ita1_2009.pdf; unchanged 2025 & 2026; corroborated by ZRA WHT leaflet 2023 p. 2): 0 % WHT on dividends paid by any person carrying on mining operations" }
      else r }

-- provenance: property (well-formedness of the parameter record)
theorem whtMining_valid : TaxKernel.Global.Wht.wf whtMining = true := by decide

/-- Whether `company.paymentsAbroad[i]` qualifies for 0 % s. 82A WHT on interest from listed Zambian green bonds with maturity >= 3 years:
ITA Cap. 323 Charging Schedule para 7 item (xi) [to 18 Aug 2025] / item (xii) [from 19 Aug 2025 & 2026 per Act No. 10 of 2025 s. 4 (a) (iii)],
inserted by Income Tax (Amendment) Act No. 24 of 2022 s. 13 (f) (iii) (held `R4/fetch/zm9/zm_act_10830.pdf`, sha256 `e86eebd9...`, p. 540).
Requires ALL three statutory conditions: green bond, listed on a Zambian securities exchange, and maturity >= 3 years. -/
def paymentIsListedGreenBond3Yr (g : CanonGlobal) (i : Nat) : Bool :=
  let ps := TaxKernel.K.«paymentsAbroad».arr (g.raw.getObjValD TaxKernel.K.«company».name)
  if h : i < ps.size then
    let pj := ps[i]
    let inst := TaxKernel.K.«instrument».str pj ""
    let isGb := TaxKernel.K.«greenBond».bool pj false || inst == "greenBond" || inst == "green_bond"
    let isListed := TaxKernel.K.«listedOnZambianExchange».bool pj false || TaxKernel.K.«listed».bool pj false
    let mat := TaxKernel.K.«maturityYears».int pj 0
    isGb && isListed && 3 ≤ mat
  else false

def companyWhtCharges (is2026 : Bool) (w : Wht) (g : CanonGlobal) : List Charge :=
  let gbSt :=
    if is2026 then
      "ITA Cap. 323 s. 82A (1) (b) & Charging Schedule para 7 (xii) (Act No. 24 of 2022 s. 13 (f) (iii) & Act No. 10 of 2025 s. 4 (a) (iii); unchanged 2026 per Act 17/2025): 0 % WHT on interest from green bonds listed on a Zambian securities exchange with maturity >= 3 years"
    else
      "ITA Cap. 323 s. 82A (1) (b) & Charging Schedule para 7 (xi)/(xii) (Act No. 24 of 2022 s. 13 (f) (iii) & Act No. 10 of 2025 s. 4 (a) (iii)): 0 % WHT on interest from green bonds listed on a Zambian securities exchange with maturity >= 3 years"
  g.company.paymentsAbroad.zipIdx.map fun (p, i) =>
    if p.kind == .interest && paymentIsListedGreenBond3Yr g i then
      charge (if p.toCompany then .cit else .pit) w.name p.amount id (fun _ => 0)
        (event := s!"payment {i + 1} ({p.kind.name})") (bearer := .withheld) (statute := gbSt)
    else
      w.chargeOf p i

def citTelecom : CorpRegime :=
  { citR with name := "Corporate income tax (electronic communications licensee, 35 %)", sched := Schedule.flat 3500 }

-- provenance: property (well-formedness of the parameter record)
theorem citTelecom_valid : TaxKernel.Global.CorpRegime.wf citTelecom = true := by decide

/-- ITA Cap. 323 s. 29 (6) (enacted by Income Tax (Amendment) Act No. 17 of 2018 s. 2 (b), held `R4/fetch/zm9/zm_act_7852.pdf`,
sha256 `cb11fb104992954ca0d74a9b029c2fedea3b944218ab4885536c9ee228f72f73`, p. 320; unchanged in 2025 & 2026):
`"(6) This section does not apply to an institution registered under the Banking and Financial Services Act, 2017, the Pension Scheme
Regulation Act, or the Insurance Act, 1997."` Canonical `company.sector` values `"bank"`, `"insurer"`, `"pension"`, and
`"pensionFund"` are excluded from the 30 % tax EBITDA interest limitation (`interestCapBp := -1`) while remaining subject to 30 % CIT
(Charging Schedule para 3 (1) (b), Act No. 43 of 2021 s. 13 (c)) and the 50 % loss carry-forward cap (s. 30 (1)).
* Cotton seed/ginning (0 % first 5 charge years) & cotton spinning/thread weaving (0 % first 10 charge years): ITA Cap. 323
  Charging Schedule para 5 (m)-(n) [2025] / renumbered para 5 (n)-(o) [2026 by Act No. 17 of 2025 s. 17 (c), held
  `R4/zm/law/zm_ita17_2025.pdf`, sha256 `e8f7f240fb849438829eaf5495c86d758691e5877eb4eae02553a89d497d4d64`, p. 276],
  inserted by Income Tax (Amendment) Act No. 22 of 2023 s. 11 (b) (ii) (held `world/B09-southern-africa/zm/law/ita_amend_22_2023.pdf`,
  sha256 `d56e7afe1374549d16d57c5f578a247a5d76b28381dde085caf470924e0a2a79`, p. 405; unchanged 2025 & 2026).
* Rural enterprise 1/5 tax reduction for first 5 charge years: ITA Cap. 323 s. 2 (1) (`"rural enterprise"` excludes mining
  operations and mineral processing) & Charging Schedule para 5 (a) (`"one-seventh"` replaced by `"one-fifth"` by Income Tax
  (Amendment) Act No. 22 of 2023 ss. 2 (b) & 11 (b) (i), held `ita_amend_22_2023.pdf`, pp. 401 & 405; unchanged 2025 & 2026). -/
def companyBusinessYear (g : CanonGlobal) : Int :=
  let coRaw := g.raw.getObjValD TaxKernel.K.«company».name
  let y1 := TaxKernel.K.«businessYear».int coRaw 0
  if y1 > 0 then y1 else TaxKernel.K.«operationYear».int coRaw 0

def pickCorpRegime (is2026 : Bool) (g : CanonGlobal) : CorpRegime × String :=
  let secs := companySectorList g
  let tags := secs ++ g.company.flags
  let coRaw := g.raw.getObjValD TaxKernel.K.«company».name
  let profYr := TaxKernel.K.«pppProfitYear».int coRaw 0
  let opYr := TaxKernel.K.«pppOperationYear».int coRaw 0
  let mfezYr := mfezCommencementYear g
  let bizYr := companyBusinessYear g
  let (baseBp, baseReg, baseSt) :=
    if is2026 && tags.contains "railwayPppSpv" then
      -- Act No. 17 of 2025 ss. 3 (a) (s. 29 (1C) 70 % EBITDA ILR), 4 (a) (s. 30 (1A) 70 % loss cap), 17 (b) (Charging Schedule para 5 (m))
      let (bp, lbl, sub) :=
        if 1 ≤ opYr && opYr ≤ 5 then (0, "0 %, years 1-5", "para 5 (m) (i): 0 % years 1-5")
        else if 6 ≤ opYr && opYr ≤ 15 then (1000, "10 %, years 6-15", "para 5 (m) (ii): 10 % years 6-15")
        else if 16 ≤ opYr && opYr ≤ 25 then (1200, "12 %, years 16-25", "para 5 (m) (iii): 12 % years 16-25")
        else (3000, "30 %, year 26+ / standard", "para 5 (m) (iv) / para 3 (1) (b): 30 %")
      (bp, citRailwayPpp26 bp lbl,
       s!"Income Tax Act Cap. 323 s. 29 (1C) (70 % EBITDA ILR), s. 30 (1A) (70 % loss cap) & Charging Schedule {sub} (Act No. 17 of 2025 ss. 3 (a), 4 (a), 17 (b), in operation 1 Jan 2026): railway-sector PPP SPV")
    else if isCornStarchMfez g then
      -- Act No. 24 of 2022 s. 13 (d) (ii) (Charging Schedule para 5 (j) (i)): 0 % for 2023-2032 charge years (both 2025 & 2026)
      (0, citCornStarchMfez, "Income Tax Act Cap. 323 s. 14 (1) (a) & Charging Schedule para 5 (j) (i) (Act No. 24 of 2022 s. 13 (d) (ii); unchanged 2025 & 2026): ZDA-approved corn starch agro-processing in MFEZ/industrial park, 0 % (2023-2032)")
    else if isMfezExportCompany g && 1 ≤ mfezYr && mfezYr ≤ 15 then
      -- Act No. 43 of 2021 s. 14 (e) (iii) (Charging Schedule para 5 (i)); unchanged 2025 & 2026
      let (bp, lbl, sub) :=
        if mfezYr ≤ 10 then (0, "0 %, years 1-10", "para 5 (i) (i): 0 % years 1-10")
        else if mfezYr ≤ 13 then (1500, "15 % (half standard), years 11-13", "para 5 (i) (ii): half standard rate (15 %) years 11-13")
        else (2250, "22.5 % (three-quarters standard), years 14-15", "para 5 (i) (iii): three-quarters standard rate (22.5 %) years 14-15")
      (bp, citMfezExport bp lbl,
       s!"Income Tax Act Cap. 323 s. 14 (1) (a) & Charging Schedule {sub} (Act No. 43 of 2021 s. 14 (e) (iii); unchanged 2025 & 2026): ZDA-approved MFEZ/industrial-park export manufacturing")
    else if (tags.contains "cottonSeed" || tags.contains "cottonGinning") && 1 ≤ bizYr && bizYr ≤ 5 then
      -- Act No. 22 of 2023 s. 11 (b) (ii) (Charging Schedule para 5 (m) [2025] / para 5 (n) [2026 per Act 17/2025 s. 17 (c)])
      let itemLbl := if is2026 then "para 5 (n)" else "para 5 (m)"
      (0, citCottonZero "cotton seed production / cotton ginning, first 5 charge years",
       s!"Income Tax Act Cap. 323 s. 14 (1) (a) & Charging Schedule {itemLbl} (Act No. 22 of 2023 s. 11 (b) (ii); renumbered 2026 by Act No. 17 of 2025 s. 17 (c)): 0 % on cotton seed production / cotton ginning for first 5 charge years")
    else if (tags.contains "cottonSpinning" || tags.contains "threadWeaving") && 1 ≤ bizYr && bizYr ≤ 10 then
      -- Act No. 22 of 2023 s. 11 (b) (ii) (Charging Schedule para 5 (n) [2025] / para 5 (o) [2026 per Act 17/2025 s. 17 (c)])
      let itemLbl := if is2026 then "para 5 (o)" else "para 5 (n)"
      (0, citCottonZero "cotton spinning / thread weaving, first 10 charge years",
       s!"Income Tax Act Cap. 323 s. 14 (1) (a) & Charging Schedule {itemLbl} (Act No. 22 of 2023 s. 11 (b) (ii); renumbered 2026 by Act No. 17 of 2025 s. 17 (c)): 0 % on cotton spinning and thread weaving for first 10 charge years")
    else if (tags.contains "pppSpv" || (!is2026 && tags.contains "railwayPppSpv")) && 1 ≤ profYr && profYr ≤ 5 then
      -- Act No. 22 of 2024 s. 15 (a) (iv) (Charging Schedule para 5 (l)); unchanged in 2026 per Act No. 17 of 2025 s. 17
      (1500, citPppSpv, "Income Tax Act Cap. 323 s. 14 (1) (a), s. 41 & Charging Schedule para 5 (l) (Act No. 22 of 2024 s. 15 (a) (iv); unchanged 2026): PPP SPV under PPP Act 2023, 15 % for first 5 profitable years")
    else if secs.contains "agriculture" || tags.contains "nonTraditionalAgroExports" then
      (1000, citAgri, "Income Tax Act Cap. 323 s. 14 (1) (a), s. 41 & Charging Schedule para 5 (b)-(c) (Act No. 27 of 2011 p. 9, Act No. 10 of 2012 p. 6 & Act No. 22 of 2024 s. 15 (a) (i); unchanged 2025 & 2026): farming / agro-processing (incl. non-traditional agro-exports) 10 %")
    else if tags.contains "copperCathodeManufacturing" || tags.contains "copperCathodeProducts" then
      -- Act No. 22 of 2024 s. 15 (a) (iii) (Charging Schedule para 5 (f)); unchanged in 2026 per Act No. 17 of 2025 s. 17
      (2000, citCopperCathode, "Income Tax Act Cap. 323 s. 14 (1) (a), s. 41 & Charging Schedule para 5 (f) (Act No. 22 of 2024 s. 15 (a) (iii); unchanged 2026): manufacture of products made out of copper cathodes 20 %")
    else if tags.contains "nonTraditionalExports" then
      -- Act No. 22 of 2024 s. 15 (a) (i) (Charging Schedule para 5 (c)); unchanged in 2026 per Act No. 17 of 2025 s. 17
      (2000, citNonTradExport, "Income Tax Act Cap. 323 s. 14 (1) (a), s. 41 & Charging Schedule para 5 (c) (Act No. 22 of 2024 s. 15 (a) (i); unchanged 2026): Commissioner-General-determined non-traditional product exports 20 %")
    else if tags.contains "gemstoneValueAddition" || tags.contains "lapidary" || tags.contains "jewellery" then
      -- Act No. 24 of 2022 s. 13 (d) (ii) (Charging Schedule para 5 (k)); unchanged 2025 & 2026
      (2500, citGemstone, "Income Tax Act Cap. 323 s. 14 (1) (a), s. 41 & Charging Schedule para 5 (k) (Act No. 24 of 2022 s. 13 (d) (ii); unchanged 2025 & 2026): value addition to gemstones through lapidary and jewellery facilities 25 %")
    else if secs.contains "telecom" then
      (3500, citTelecom, "Income Tax Act Cap. 323 s. 14 (1) (a), s. 41 & Charging Schedule para 3 (1) (c) (Act No. 24 of 2022 s. 13 (c) (i); unchanged 2025 & 2026): electronic communications licensee 35 %")
    else
      (3000, citR, "Income Tax Act Cap. 323 s. 14 (1) (a) (territorial source rule), s. 41 (Act 1/2009 s. 6: PBO donations <=15 %) & Charging Schedule para 3 (company rate 30 %); unchanged 2025 & 2026")
  -- ITA Cap. 323 s. 2 (1) & Charging Schedule para 5 (a) (Act No. 22 of 2023 ss. 2 (b) & 11 (b) (i)): 1/5 reduction for rural enterprise in first 5 charge years (excluding mining/mineral processing)
  let isRuralFlag := TaxKernel.K.«ruralEnterprise».bool coRaw false || tags.contains "ruralEnterprise"
  let isMiningExcl := tags.any (["mining", "mineralProcessing", "artisanalMining", "smallScaleMining"].contains ·)
  let (reg1, st1) :=
    if isRuralFlag && !isMiningExcl && 1 ≤ bizYr && bizYr ≤ 5 && baseBp > 0 then
      let redBp := baseBp - (baseBp / 5)
      ({ baseReg with sched := Schedule.flat redBp },
       baseSt ++ "; ITA Cap. 323 s. 2 (1) & Charging Schedule para 5 (a) (Act No. 22 of 2023 ss. 2 (b) & 11 (b) (i); unchanged 2025 & 2026): rural enterprise one-fifth tax reduction for first 5 charge years (excludes mining/mineral processing)")
    else
      (baseReg, baseSt)
  if secs.contains "bank" || secs.contains "insurer" || secs.contains "pension" || secs.contains "pensionFund" then
    ({ reg1 with interestCapBp := -1 },
     st1 ++ "; ITA Cap. 323 s. 29 (6) (Act No. 17 of 2018 s. 2 (b)): bank/insurer/pension scheme institution excluded from 30 % EBITDA interest limitation")
  else
    (reg1, st1)

/-- Corporate Turnover Tax excluded activities (ITA Cap. 323 s. 64A (2) as amended by Act No. 22 of 2024 s. 8 [2025],
held `R4/fetch/zm9/zm_act_12097.pdf`, sha256 `9f0b2709b915ee4883871c1d63ded9208fc0ca81cef12910d8835065650126a2`, and
substituted by Act No. 17 of 2025 s. 7 (b) [2026], held `R4/zm/law/zm_ita17_2025.pdf`, sha256
`e8f7f240fb849438829eaf5495c86d758691e5877eb4eae02553a89d497d4d64`):
`"except that this subsection shall not apply to income earned by a business from the provision of consultancy services
or from mining operations."` -/
def companyActivity (g : CanonGlobal) : String :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let a := TaxKernel.K.«businessActivity».str co ""
  if !a.isEmpty then a else TaxKernel.K.«businessActivity».str g.raw ""

def isArtisanalMiningCompany (g : CanonGlobal) : Bool :=
  let tags := companySectorList g ++ g.company.flags ++ [companyActivity g]
  tags.contains "artisanalMining" || tags.contains "smallScaleMining"

/-- Presumptive Tax on Artisanal and Small-Scale Mining (ITA Cap. 323 s. 64A (2A) (b) & Ninth Schedule Part IV):
* Enacted by Income Tax (Amendment) Act No. 24 of 2022 ss. 4 & 12 (b) (held `R4/fetch/zm9/zm_act_10830.pdf`, sha256
  `e86eebd91b5ae7cc4987f897afb5106402cae55ad65f750c74b93f61cf6540f8`, pp. 534 & 537; unchanged for 2025):
  `"(b) a holder of a mining licence to carry out artisanal mining or small scale mining, with an annual turnover of
  eight hundred thousand Kwacha or less, to pay tax on turnover as set out in Part IV of the Ninth Schedule."`
  Ninth Schedule Part IV: `"Tax rate: 4 percent | Tax base: gross turnover less mineral royalty paid"`.
* 2026 threshold raised to K5,000,000 by Income Tax (Amendment) (No. 2) Act No. 17 of 2025 s. 7 (c) (in operation
  1 Jan 2026; held `R4/zm/law/zm_ita17_2025.pdf`, sha256 `e8f7f240fb849438829eaf5495c86d758691e5877eb4eae02553a89d497d4d64`,
  p. 271; corroborated by ZRA 2026 Budget Highlights §1.1.5):
  `"(b) a holder of a mining licence carrying out artisanal mining or small-scale mining, with an annual turnover of
  five million kwacha or less, to pay tax on turnover as set out in Part IV of the Ninth Schedule."`
* Leaves ordinary 30 % CIT ON when turnover is omitted (`0` without `turnoverRegime = true`) or exceeds the annual cap. -/
def isArtisanalMiningEligible (is2026 : Bool) (g : CanonGlobal) : Bool :=
  let cap := if is2026 then 5000000 else 800000
  let tr := TaxKernel.K.«turnoverRegime».bool (g.raw.getObjValD TaxKernel.K.«company».name) false
  isArtisanalMiningCompany g &&
  ((0 < g.company.turnover && g.company.turnover ≤ cap) ||
   (tr && 0 ≤ g.company.turnover && g.company.turnover ≤ cap))

def artisanalMiningCharge (is2026 : Bool) (g : CanonGlobal) : Charge :=
  let royalty := pos (TaxKernel.K.«mineralRoyaltyPaid».int (g.raw.getObjValD TaxKernel.K.«company».name) 0)
  let base := pos (g.company.turnover - royalty)
  let due := divR .down (400 * base) 10000
  let st :=
    if is2026 then
      "Income Tax Act Cap. 323 s. 64A (2A) (b) & Ninth Schedule Part IV (Act No. 24 of 2022 ss. 4, 12 (b) as amended by Act No. 17 of 2025 s. 7 (c), in operation 1 Jan 2026): 4 % on gross turnover less mineral royalty paid for artisanal/small-scale mining up to K5 000 000"
    else
      "Income Tax Act Cap. 323 s. 64A (2A) (b) & Ninth Schedule Part IV (Act No. 24 of 2022 ss. 4, 12 (b), unchanged for 2025): 4 % on gross turnover less mineral royalty paid for artisanal/small-scale mining up to K800 000"
  flatCharge .cit "Presumptive Tax on Artisanal and Small-Scale Mining (4 % of gross turnover less mineral royalty paid)" due
    (base := base) (bearer := .entity) (statute := st)

def isTurnoverExcluded (g : CanonGlobal) : Bool :=
  let secs := companySectorList g
  let act := companyActivity g
  let excl := ["mining", "artisanalMining", "smallScaleMining", "consultancy", "profession", "professional"]
  secs.any (excl.contains ·) || excl.contains act || isArtisanalMiningCompany g

/-- Voluntary VAT registration vs Turnover Tax eligibility (ITA Cap. 323 s. 64A (2)):
* 2025: under s. 64A (2) prior to Act No. 17 of 2025 (confirmed by ZRA *2026 Budget Highlights* §1.3.3, held
  `owners/ZM/law/zra/2026-Budget-Highlights.pdf`, sha256 `d921802b...`, pp. 5-6: `"Under the current law, persons on
  voluntary VAT are required to be registered for Income Tax, even if they fall below the Income Tax registration
  threshold"`), a business on voluntary VAT (`voluntaryVat` true/flag, `K400 000 < turnover <= K800 000`) is excluded
  from Turnover Tax and assessed under ordinary CIT.
* 2026: Income Tax (Amendment) (No. 2) Act No. 17 of 2025 s. 7 (b) (in operation 1 Jan 2026; held
  `R4/zm/law/zm_ita17_2025.pdf`, sha256 `e8f7f240fb849438829eaf5495c86d758691e5877eb4eae02553a89d497d4d64`, p. 271;
  ZRA *2026 Budget Highlights* §1.3.3) replaced s. 64A (2) removing the voluntary-VAT exclusion so voluntary-VAT
  taxpayers with turnover <= K5 000 000 may register for Turnover Tax. -/
def isVoluntaryVatCompany (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let vol := TaxKernel.K.«voluntaryVat».bool co false || g.company.flags.contains "voluntaryVat"
  vol && 400000 < g.company.turnover && g.company.turnover ≤ 800000

def isTurnoverEligible (is2026 : Bool) (g : CanonGlobal) : Bool :=
  -- ITA Cap. 323 s. 64A (2) (Act No. 22 of 2024 s. 8 [2025] & Act No. 17 of 2025 s. 7 (b) [2026]): excludes consultancy, mining, and (in 2025 only) voluntary-VAT taxpayers
  TaxKernel.K.«turnoverRegime».bool (g.raw.getObjValD TaxKernel.K.«company».name) false &&
  !isTurnoverExcluded g &&
  (is2026 || !isVoluntaryVatCompany g) &&
  0 ≤ g.company.turnover && g.company.turnover ≤ 5000000

-- Guard checks: voluntary VAT excludes Turnover Tax in 2025, allowed in 2026 (Act No. 17 of 2025 s. 7 (b))
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard isTurnoverEligible false { id := "tv1", entity := .company, household := { id := "tv1" }, company := { turnover := 600000, flags := ["voluntaryVat"] }, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("turnoverRegime", Lean.Json.bool true)])] } == false
#guard isTurnoverEligible true  { id := "tv2", entity := .company, household := { id := "tv2" }, company := { turnover := 600000, flags := ["voluntaryVat"] }, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("turnoverRegime", Lean.Json.bool true)])] } == true
#guard isTurnoverEligible false { id := "tv3", entity := .company, household := { id := "tv3" }, company := { turnover := 600000 }, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("turnoverRegime", Lean.Json.bool true)])] } == true
#guard isTurnoverEligible false { id := "tv4", entity := .company, household := { id := "tv4" }, company := { turnover := 1200000, flags := ["voluntaryVat"] }, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("turnoverRegime", Lean.Json.bool true)])] } == true

def turnoverTaxCharge (exemptThr : Int) (yrStatute : String) (g : CanonGlobal) : Charge :=
  let base := pos (g.company.turnover - exemptThr)
  let due := divR .down (500 * base) 10000
  flatCharge .cit "Turnover Tax (5 % on gross turnover above exempt threshold, up to K5 000 000)" due
    (base := g.company.turnover) (bearer := .entity) (statute := yrStatute)

/-- Corporate charitable donations to approved/Government-owned Public Benefit Organisations (ITA Cap. 323 s. 41 (1) & (4),
Act No. 1 of 2009 s. 6, held `owners/ZM/law/acts/zm_node3686_ita1_2009.pdf`): allowed before s. 30 loss carry-forward,
capped at 15 % of assessable income (`company.charitableDonations`, neutral 0). Unchanged in 2025 & 2026. 
* Foreign-source business profit exclusion (ITA Cap. 323 s. 14 (1) (a), held `owners/ZM/law/zm_ita_cap323.pdf` lines 1183-1193):
Zambia taxes business profit only from a source within or deemed within the Republic (only foreign interest and dividends
are taxed on residents under s. 14 (1) (b)). `company.foreignSourceProfit` (neutral 0) is excluded before charitable cap & CIT. -/
def foreignProfitExcl (g : CanonGlobal) : Int :=
  pos (TaxKernel.K.«foreignSourceProfit».int (g.raw.getObjValD TaxKernel.K.«company».name) 0)

/- Fixer 3, 2 Dec 2026 (X-b6ba2a7a): `company.profit` in schema global/2.0 is the accounts profit, already net of the
donations paid (the shared company concepts, `donParts`: income before the donation = profit + donations). ITA s. 41 (1),
(4): the deduction « shall not exceed fifteen per centum of the assessable income of a person for that charge year »,
measured before the s. 41 deduction. So nothing is deducted a second time: only the part of the donations above 15 % of
(profit + donations) is added back. The value returned is the further deduction (never positive): minus that excess. -/
def charitableDed (g : CanonGlobal) (zmProfit : Int) : Int :=
  let don := pos (TaxKernel.K.«charitableDonations».int (g.raw.getObjValD TaxKernel.K.«company».name) 0)
  if don ≤ 0 then 0 else min don (divR .down (1500 * pos (zmProfit + don)) 10000) - don

/-- Approved collective investment scheme & private fund exemption (ITA Cap. 323 Second Schedule Part III para 5 (1) (l)-(m)):
* 2025 (Income Tax (Amendment) Act No. 22 of 2024 s. 13, in operation 1 Jan 2025; held `R4/fetch/zm9/zm_act_12097.pdf`,
  sha256 `9f0b2709b915ee4883871c1d63ded9208fc0ca81cef12910d8835065650126a2`, p. 366):
  `"(l) approved collective investment scheme and private fund to the extent to which the income is distributed to participants
  in the collective investment scheme and private fund, respectively;"`
* 2026 (Income Tax (Amendment) (No. 2) Act No. 17 of 2025 s. 15, in operation 1 Jan 2026; held `R4/zm/law/zm_ita17_2025.pdf`,
  pp. 273-274; corroborated by ZRA 2026 Budget Highlights §1.3.8):
  `"(l) approved collective investment scheme to the extent to which the income is distributed to participants in the collective
  investment scheme; (m) private fund;"` (private funds fully exempt on both distributed and retained income from 1 Jan 2026).
* Triggered when `entityKind == "fund"` or `"fund"`/`"privateFund"` is in `company.flags`:
  - `privateFundFullExempt && isPrivateFund`: 100 % of `pos zmProfit` exempt (2026 para 5 (1) (m));
  - otherwise, when `company.distributedBp` is provided: `divR .down (pos zmProfit * min 10000 (pos distBp)) 10000` exempt
    (para 5 (1) (l)); undistributed income (or lines without `distributedBp`) remains subject to ordinary CIT. -/
def isFundEntity (g : CanonGlobal) : Bool :=
  TaxKernel.K.«entityKind».str g.raw "" == "fund" || g.company.flags.contains "fund" || g.company.flags.contains "privateFund"

def isPrivateFund (g : CanonGlobal) : Bool :=
  g.company.flags.contains "privateFund"

def fundExemptAmt (privateFundFullExempt : Bool) (g : CanonGlobal) (zmProfit : Int) : Int × String :=
  if !isFundEntity g || zmProfit ≤ 0 then (0, "")
  else if privateFundFullExempt && isPrivateFund g then
    (zmProfit, "; ITA Cap. 323 Second Schedule Part III para 5 (1) (m) (Act No. 17 of 2025 s. 15 (b), in operation 1 Jan 2026): private fund income fully exempt")
  else
    let co := g.raw.getObjValD TaxKernel.K.«company».name
    match co.getObjVal? TaxKernel.K.«distributedBp».name with
    | .ok _ =>
      let dbp := min 10000 (pos (TaxKernel.K.«distributedBp».int co 0))
      if dbp ≤ 0 then (0, "")
      else
        (divR .down (zmProfit * dbp) 10000,
         "; ITA Cap. 323 Second Schedule Part III para 5 (1) (l) (Act No. 22 of 2024 s. 13 & Act No. 17 of 2025 s. 15 (a)): approved collective investment scheme / fund income exempt to the extent distributed to participants")
    | .error _ => (0, "")

/-- Exempt organisations under ITA Cap. 323 s. 15 & Second Schedule Part III (2025 & 2026):
* Held primary Acts:
  - `owners/ZM/law/zm_ita_cap323.pdf` (sha256 `ee9fc06fdd8bf7f88c345fbb26cb6cf7439731ae65114fe8af18d71aa0d950c2`,
    Second Schedule Part III para 5 (1)): `"5. (1) The income is exempt from tax of any- (a) local authority; ...
    (c) registered trade unions; ... (f) approved fund or medical aid society; ... (j) political party registered as a
    statutory society under the Societies Act."`
  - Income Tax (Amendment) Act No. 1 of 2009 s. 14 (a) (ii) (`owners/ZM/law/acts/zm_node3686_ita1_2009.pdf`, sha256
    `2564a498f774c20a2466c103ee8c03c4ed2540d7eafc00445fe75440ed0652d0`): inserts `"(k) statutory body;"` (note: rental
    income of a statutory body remains taxable under para 6B per Act No. 43 of 2021 s. 11 (b)).
  - Income Tax (Amendment) Act No. 43 of 2021 s. 11 (a) (`R4/fetch/zm9/zm_act_9980.pdf`, sha256
    `63634f4422d67e262fb6bbc2e1861f15386759536ed223634394ad0bb42cf33d`): inserts `"(m) income real estate investment trust
    approved by the Securities and Exchange Commission;"` (renumbered as `(n)` from 1 Jan 2026 by Income Tax (Amendment)
    (No. 2) Act No. 17 of 2025 s. 15 (c), held `R4/zm/law/zm_ita17_2025.pdf`, sha256
    `e8f7f240fb849438829eaf5495c86d758691e5877eb4eae02553a89d497d4d64`).
  - Income Tax (Amendment) Act No. 17 of 2018 s. 13 (a)-(b) (`R4/fetch/zm9/zm_act_7852.pdf`, sha256
    `cb11fb104992954ca0d74a9b029c2fedea3b944218ab4885536c9ee228f72f73`, p. 324), substituting para 6 (1)-(2):
    `"(1) There is exempt from tax the income of a public benefit organisation established for the promotion of religion or
    education, or for the relief of poverty or other distress, if— (a) in relation to the people of the Republic, the income
    may not be expended for any other purpose; and (b) the Minister has approved the exemption from tax the income of that
    public benefit organisation."` Under para 6 (2), profit from an unrelated/commercial business (`"unrelatedBusiness"` /
    `"commercialBusiness"` flag) is not exempt and remains subject to ordinary CIT.
* Non-resident WHT (`whtR.charges g.company`) still applies on cross-border payments made by an exempt organisation. -/
def citEntityTags (g : CanonGlobal) : List String :=
  let ek := TaxKernel.K.«entityKind».str g.raw ""
  (if ek.isEmpty then [] else [ek]) ++ g.company.flags ++ companySectorList g

def citExemptOrgStatute (is2026 : Bool) (g : CanonGlobal) : Option String :=
  let tags := citEntityTags g
  let has (xs : List String) : Bool := tags.any (xs.contains ·)
  if has ["localAuthority"] then
    some "Income Tax Act Cap. 323 s. 15 & Second Schedule Part III para 5 (1) (a): local authority exempt from income tax"
  else if has ["tradeUnion"] then
    some "Income Tax Act Cap. 323 s. 15 & Second Schedule Part III para 5 (1) (c): registered trade union exempt from income tax"
  else if has ["agriculturalSociety", "miningSociety", "commercialSociety", "tradeAssociation", "nonProfitSociety"] &&
          !has ["forProfit", "privatePecuniaryGain", "commercialBusiness"] then
    -- ITA Cap. 323 s. 15 & Second Schedule Part III para 5 (1) (d) (held owners/ZM/law/zm_ita_cap323.pdf; unchanged 2025 & 2026)
    some "Income Tax Act Cap. 323 s. 15 & Second Schedule Part III para 5 (1) (d): non-profit agricultural, mining, commercial or similar society exempt from income tax"
  else if has ["socialWelfareClub", "recreationClub", "civicClub", "nonProfitClub"] &&
          !has ["distributesToMembers", "forProfit", "commercialBusiness"] then
    -- ITA Cap. 323 s. 15 & Second Schedule Part III para 5 (1) (e) (held owners/ZM/law/zm_ita_cap323.pdf; unchanged 2025 & 2026)
    some "Income Tax Act Cap. 323 s. 15 & Second Schedule Part III para 5 (1) (e): social welfare, civic, pleasure or recreation club/association (non-distributing) exempt from income tax"
  else if has ["approvedFund", "medicalAidSociety"] then
    some "Income Tax Act Cap. 323 s. 15 & Second Schedule Part III para 5 (1) (f): approved fund or medical aid society exempt from income tax"
  else if has ["employeesSavingsScheme", "approvedEmployeesSavingsFund"] then
    -- ITA Cap. 323 s. 15 & Second Schedule Part III para 5 (1) (h) (held owners/ZM/law/zm_ita_cap323.pdf; unchanged 2025 & 2026)
    some "Income Tax Act Cap. 323 s. 15 & Second Schedule Part III para 5 (1) (h): Commissioner-General-approved employees' savings scheme or fund exempt from income tax"
  else if has ["politicalParty"] then
    some "Income Tax Act Cap. 323 s. 15 & Second Schedule Part III para 5 (1) (j): registered political party exempt from income tax"
  else if has ["statutoryBody"] then
    some "Income Tax Act Cap. 323 s. 15 & Second Schedule Part III para 5 (1) (k) (Act No. 1 of 2009 s. 14 (a) (ii)): statutory body exempt from income tax (rent remains taxable under para 6B)"
  else if has ["reit", "incomeReit"] then
    some (if is2026 then
      "Income Tax Act Cap. 323 s. 15 & Second Schedule Part III para 5 (1) (n) (Act No. 43 of 2021 s. 11 (a); renumbered by Act No. 17 of 2025 s. 15 (c)): SEC-approved income REIT exempt from income tax"
    else
      "Income Tax Act Cap. 323 s. 15 & Second Schedule Part III para 5 (1) (m) (Act No. 43 of 2021 s. 11 (a)): SEC-approved income REIT exempt from income tax")
  else if has ["approvedPensionScheme", "pensionScheme"] then
    -- ITA Cap. 323 s. 15 & Second Schedule Part III para 5 (1) (n) [2025] / (o) [2026] (Act No. 24 of 2022 s. 8 (a), held R4/fetch/zm9/zm_act_10830.pdf p. 535; renumbered (o) by Act No. 17 of 2025 s. 15 (c), held R4/zm/law/zm_ita17_2025.pdf p. 274)
    some (if is2026 then
      "Income Tax Act Cap. 323 s. 15 & Second Schedule Part III para 5 (1) (o) (Act No. 24 of 2022 s. 8 (a); renumbered by Act No. 17 of 2025 s. 15 (c)): pension scheme approved under the Pension Scheme Regulation Act, 1996 exempt from income tax"
    else
      "Income Tax Act Cap. 323 s. 15 & Second Schedule Part III para 5 (1) (n) (Act No. 24 of 2022 s. 8 (a)): pension scheme approved under the Pension Scheme Regulation Act, 1996 exempt from income tax")
  else if has ["pbo", "publicBenefitOrganisation", "approvedPbo", "charity"] &&
          !has ["unrelatedBusiness", "commercialBusiness"] then
    some "Income Tax Act Cap. 323 s. 15 & Second Schedule Part III para 6 (1)-(2) (Act No. 17 of 2018 s. 13): Minister-approved Public Benefit Organisation exempt from income tax (excluding unrelated commercial business)"
  else
    none

/-- Company tax residency (`company.taxResident`, alias `company.resident`, fallback top-level `taxResident`, default `true`).
Under ITA Cap. 323 s. 14 (1) (b) only a resident person (s. 2 (1) includes a company) is taxed on foreign-source dividends
and interest and eligible for foreign tax credit under ss. 75 (2) & 76 (1). -/
def companyIsResident (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  match co.getObjVal? TaxKernel.K.«taxResident».name with
  | .ok (.bool b) => b
  | _ =>
    match co.getObjVal? TaxKernel.K.«resident».name with
    | .ok (.bool b) => b
    | _ =>
      match g.raw.getObjVal? TaxKernel.K.«taxResident».name with
      | .ok (.bool b) => b
      | _ => true

/-- Non-resident shipowner, charterer or air transport operator reciprocal exemption (2025 & 2026):
ITA Cap. 323 s. 15 & Second Schedule Part III para 5 (4) (held `owners/ZM/law/zm_ita_cap323.pdf`, sha256
`ee9fc06fdd8bf7f88c345fbb26cb6cf7439731ae65114fe8af18d71aa0d950c2`; unchanged across held 2009-2025 Acts):
`"The income of a non-resident person derived from the carrying on of the business of shipowner, charterer or air
transport operator shall be exempt from tax where the country in which such non-resident person is resident extends a
similar exemption to shipowners, charterers and air transport operators who are not resident in such country but who are
resident in the Republic."`
Applies only when `!companyIsResident g`, business is shipping/chartering/air transport, AND reciprocity is explicitly
signalled (`company.reciprocalExemption = true` or flag `"reciprocalExemption"` / `"reciprocalShippingExemption"`). -/
def nonResShippingExemptStatute (g : CanonGlobal) : Option String :=
  if companyIsResident g then none else
  let tags := citEntityTags g
  let isCarrier := tags.any (["shipping", "shipowner", "charterer", "airTransport", "internationalTransport"].contains ·)
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let recip := TaxKernel.K.«reciprocalExemption».bool co false ||
               tags.any (["reciprocalExemption", "reciprocalShippingExemption"].contains ·)
  if isCarrier && recip then
    some "Income Tax Act Cap. 323 s. 15 & Second Schedule Part III para 5 (4): non-resident shipowner, charterer or air transport operator exempt from income tax under reciprocal exemption"
  else none

/-- Corporate ordinary foreign tax credit on foreign-source dividends & interest (2025 & 2026):
ITA Cap. 323 ss. 75 (2) (DTA relief) & 76 (1), (3) (unilateral relief) (held `owners/ZM/law/zm_ita_cap323.pdf`,
sha256 `ee9fc06fdd8bf7f88c345fbb26cb6cf7439731ae65114fe8af18d71aa0d950c2`; unchanged across held 2018-2025 Acts):
`"the Zambian tax for that charge year in respect of the foreign income is reduced by the amount of foreign tax,
but that reduction shall not exceed the amount of the foreign income included in the income liable to tax under this Act,
multiplied by the Zambian tax before the reduction, divided by the sum of the income assessable under this Act and the
income which the Commissioner-General is prohibited from including in an assessment under the provisos to subsection (1)
of section sixty-three."`
* Applies only to resident companies on foreign-source dividends (`company.foreignDividendsReceived`) and foreign-source
  interest (`company.foreignInterestReceived`) taxable under s. 14 (1) (b) when `company.foreignTaxPaid > 0`, or on
  foreign `.dividend`/`.interest` records in `incomes[]` with `withheld > 0`.
* Capped at `floor(foreignInc * (citBefore + domDivWht) / (assessable + domDivs))` and at `citBefore` (non-refundable;
  s. 76 (3) excludes domestic s. 63 (1) (i) dividends from refund). Zero-key clean when no foreign tax paid. -/
def coForeignTaxCredit (g : CanonGlobal) (reg : CorpRegime) (co' : Company) : Int × String :=
  if !companyIsResident g then (0, "") else
  let coRaw := g.raw.getObjValD TaxKernel.K.«company».name
  let fDiv := pos (TaxKernel.K.«foreignDividendsReceived».int coRaw 0)
  let fInt := pos (TaxKernel.K.«foreignInterestReceived».int coRaw 0)
  let coFTax := pos (TaxKernel.K.«foreignTaxPaid».int coRaw 0)
  let rawIncs := TaxKernel.K.«incomes».arr g.raw
  -- Note: kernel parseGlobal omits `g.incomes` on company-only JSON lines without `household`, so parse from `g.raw` when present
  let (recFInc, recFTax) :=
    if !rawIncs.isEmpty then
      let qual := rawIncs.toList.filter fun rj =>
        let k := TaxKernel.K.«kind».str rj ""
        let isF := TaxKernel.K.«foreign».bool rj false ||
          match rj.getObjVal? TaxKernel.K.«payerResident».name with | .ok (.bool false) => true | _ => false
        isF && (k == "dividend" || k == "interest") && TaxKernel.K.«amount».int rj 0 > 0 && TaxKernel.K.«withheld».int rj 0 > 0
      (isum (qual.map fun rj => pos (TaxKernel.K.«amount».int rj 0)),
       isum (qual.map fun rj => pos (TaxKernel.K.«withheld».int rj 0)))
    else
      let qual := g.incomes.filter fun x =>
        x.foreign && (x.kind == .dividend || x.kind == .interest) && x.amount > 0 && x.withheld > 0
      (isum (qual.map fun x => pos x.amount), isum (qual.map fun x => pos x.withheld))
  let (fIncRaw, fTax) :=
    if coFTax > 0 then (if fDiv + fInt > 0 then fDiv + fInt else recFInc, coFTax)
    else if recFTax > 0 then (recFInc, recFTax)
    else (0, 0)
  if fIncRaw ≤ 0 || fTax ≤ 0 then (0, "") else
  let assessable := R4.taxableStep reg 1 co'
  let citBefore := R4.corpTax reg minT co' 1
  if assessable ≤ 0 || citBefore ≤ 0 then (0, "") else
  let fInc := min fIncRaw assessable
  let rawDivs := max (pos g.company.dividendsReceived) (pos (TaxKernel.K.«dividendsReceived».int coRaw 0))
  let domDivs := pos (rawDivs - fDiv)
  let domDivWht := divR .down (1500 * domDivs) 10000
  let denom := assessable + domDivs
  let zmTaxTotal := citBefore + domDivWht
  -- ITA Cap. 323 ss. 75 (2) & 76 (1), (3): ordinary credit capped at foreignInc * zmTaxTotal / (assessable + s. 63 (1) (i) dividends) and at CIT due
  let statCap := if denom ≤ 0 then 0 else divR .down (fInc * zmTaxTotal) denom
  let cr := min fTax (min statCap citBefore)
  if cr ≤ 0 then (0, "") else
  (cr, "; ITA Cap. 323 ss. 75 (2) & 76 (1) (held owners/ZM/law/zm_ita_cap323.pdf): ordinary foreign tax credit on foreign-source dividends/interest")

/-- Corporate & statutory-body Rental Income Tax (ITA Cap. 323 s. 2 (1), s. 14 (1) (a), Charging Schedule para 5 (e)
& Second Schedule Part III para 6B):
* 2025: Income Tax (Amendment) Act No. 22 of 2024 s. 15 (a) (ii) (in operation 1 Jan 2025; held `R4/fetch/zm9/zm_act_12097.pdf`,
  sha256 `9f0b2709b915ee4883871c1d63ded9208fc0ca81cef12910d8835065650126a2`, p. 368; graduated bands confirmed by ZRA Rental
  Income Tax 2025 brochure `owners/ZM/law/zra/Rental-Income-Tax-2025.pdf`, sha256 `3c5dba31...`):
  `"(e) the maximum rate of tax for the turnover received by a person or partnership from the letting of property shall be—
  (i) zero percent per annum on turnover as does not exceed twelve thousand kwacha;
  (ii) four percent per annum on turnover between twelve thousand and eight hundred thousand kwacha;
  (iii) sixteen percent per annum on turnover as exceeds eight hundred thousand kwacha;"`
* 2026: Income Tax (Amendment) (No. 2) Act No. 17 of 2025 s. 17 (a) (in operation 1 Jan 2026; held `R4/zm/law/zm_ita17_2025.pdf`,
  sha256 `e8f7f240fb849438829eaf5495c86d758691e5877eb4eae02553a89d497d4d64`, p. 274):
  exempt band raised to `K30,000` (`0 % <= K30,000`, `4 % K30,000-K800,000`, `16 % > K800,000`).
* Statutory body rental carve-out (both 2025 & 2026): Second Schedule Part III para 6B, substituted by Income Tax (Amendment)
  Act No. 43 of 2021 s. 11 (b) (held `R4/fetch/zm9/zm_act_9980.pdf`, sha256
  `63634f4422d67e262fb6bbc2e1861f15386759536ed223634394ad0bb42cf33d`, p. 544):
  `"6B. Despite paragraph 5 (1) or any other provision of this Act, any rent received by a statutory body referred to in that
  paragraph is subject to tax at the rates set out in the Charging Schedule."`
* Territorial source (ITA s. 14 (1) (a)): only domestic (`!foreign`, `payerResident != false`) property rental turnover is
  taxed; other para 5 (1) / para 6 (1) exempt organisations (local authorities, REITs, approved PBOs) remain exempt on rent. -/
def coRentalSched25 : Schedule :=
  Schedule.ofList [(0, 0), (12000, 400), (800000, 1600)]

-- provenance: property (well-formedness of the parameter record)
theorem coRentalSched25_valid : TaxKernel.Schedule.wf coRentalSched25 = true := by decide

def coRentalSched26 : Schedule :=
  Schedule.ofList [(0, 0), (30000, 400), (800000, 1600)]

-- provenance: property (well-formedness of the parameter record)
theorem coRentalSched26_valid : TaxKernel.Schedule.wf coRentalSched26 = true := by decide

def companyDomesticRent (g : CanonGlobal) : Int :=
  let coRaw := g.raw.getObjValD TaxKernel.K.«company».name
  let aggRent := pos (TaxKernel.K.«rentalIncome».int coRaw 0)
  let rawIncs := TaxKernel.K.«incomes».arr g.raw
  let recRent :=
    if !rawIncs.isEmpty then
      isum (rawIncs.toList.map fun rj =>
        let k := TaxKernel.K.«kind».str rj ""
        let isF := TaxKernel.K.«foreign».bool rj false ||
          match rj.getObjVal? TaxKernel.K.«payerResident».name with | .ok (.bool false) => true | _ => false
        if !isF && k == "rent" then pos (TaxKernel.K.«amount».int rj 0) else 0)
    else
      isum ((g.incomes.filter fun x => !x.foreign && x.kind == .rent).map fun x => pos x.amount)
  aggRent + recRent

def companyRentalCharges (is2026 : Bool) (g : CanonGlobal) (isExempt : Bool) : List Charge :=
  let rent := companyDomesticRent g
  if rent ≤ 0 then []
  else if isExempt && !(citEntityTags g).contains "statutoryBody" then []
  else
    let due := (if is2026 then coRentalSched26 else coRentalSched25).tax Rule.unitDown rent
    let stBase :=
      if is2026 then
        "Income Tax Act Cap. 323 s. 14 (1) (a) & Charging Schedule para 5 (e) (Act No. 17 of 2025 s. 17 (a), in operation 1 Jan 2026): standalone Rental Income Tax (0 % <= K30 000, 4 % K30 000-K800 000, 16 % > K800 000)"
      else
        "Income Tax Act Cap. 323 s. 14 (1) (a) & Charging Schedule para 5 (e) (Act No. 22 of 2024 s. 15 (a) (ii), in operation 1 Jan 2025): standalone Rental Income Tax (0 % <= K12 000, 4 % K12 000-K800 000, 16 % > K800 000)"
    let (nm, st) :=
      if isExempt then
        ("Rental Income Tax (statutory body, Second Schedule Part III para 6B & Charging Schedule para 5 (e))",
         "Income Tax Act Cap. 323 Second Schedule Part III para 6B (Act No. 43 of 2021 s. 11 (b)): statutory body rent remains taxable; " ++ stBase)
      else
        ("Rental Income Tax (Charging Schedule para 5 (e))", stBase)
    [flatCharge .cit nm due (base := rent) (bearer := .entity) (statute := st)]

/-- Per-employee amount of the s. 43D deduction (2026: Act No. 17 of 2025 s. 5, "two thousand five hundred Kwacha"). -/
def disabledEmpPerEmp (is2026 : Bool) : Int := if is2026 then 2500 else 2000

/-- Corporate deduction for full-time employment of persons with disabilities (ITA Cap. 323 s. 43D (1)-(2)):
* ITA Cap. 323 s. 43D (1) (held `owners/ZM/law/zm_ita_cap323.pdf`, sha256 `ee9fc06f...`):
  `"A deduction shall be allowed in ascertaining the gains or profits of a business in respect of each handicapped person who
  has been employed full-time by such business for the whole or substantial part of the charge year for which the deduction
  is claimed."`
* 2025 amount (`K2,000` per qualifying employee): official ZRA 2026 Budget Highlights §1.1.7 (held
  `owners/ZM/law/zra/2026-Budget-Highlights.pdf`, sha256 `d921802bd4ce207a11b069df742152718f649539b7e137f2eba92bfeb45e2bd1`:
  `"Increase the allowable income tax deduction for companies that employ Persons with Disabilities to K2,500 from K2,000 per
  annum. Currently, an employer who employs a person with a disability on a full-time basis is entitled to an allowance of
  K2,000 per employee as a credit against the employer's taxable income."`).
* 2026 amount (`K2,500` per qualifying employee): Income Tax (Amendment) (No. 2) Act No. 17 of 2025 s. 5 (in operation 1 Jan
  2026; held `R4/zm/law/zm_ita17_2025.pdf`, sha256 `e8f7f240fb849438829eaf5495c86d758691e5877eb4eae02553a89d497d4d64`, p. 270):
  `"(2) The amount of the deduction referred to under subsection (1) shall be two thousand five hundred Kwacha."`
* Applied to ordinary CIT business profit (`company.disabledEmployees` count, default 0); not applicable to Turnover Tax,
  Artisanal Mining Presumptive Tax, or exempt organisations. -/
def disabledEmpDed (is2026 : Bool) (g : CanonGlobal) (zmProfit : Int) : Int × String :=
  let n := pos (TaxKernel.K.«disabledEmployees».int (g.raw.getObjValD TaxKernel.K.«company».name) 0)
  if n ≤ 0 || zmProfit ≤ 0 then (0, "") else
  let perEmp := disabledEmpPerEmp is2026
  let ded := min zmProfit (n * perEmp)
  let st :=
    if is2026 then
      "; ITA Cap. 323 s. 43D (1)-(2) (Act No. 17 of 2025 s. 5, in operation 1 Jan 2026): K2 500 deduction per full-time employee with a disability"
    else
      "; ITA Cap. 323 s. 43D (1)-(2) (Act No. 20 of 2020 s. 43D (2), ZRA Practice Note No. 1/2021 p. 11 & ZRA 2026 Budget Highlights §1.1.7): K2 000 deduction per full-time employee with a disability"
  (ded, st)

/-- Skills Development Levy Act No. 46 of 2016 s. 6 (1) (b) turnover limit ("below eight hundred thousand kwacha"). -/
def sdlDedTurnoverLimit : Int := 800000

/-- Corporate deduction for Skills Development Levy payable or paid (2025 & 2026):
ITA Cap. 323 s. 43E, repealed and replaced by Income Tax (Amendment) Act No. 22 of 2024 s. 5 (assent 20 Dec 2024,
in operation 1 Jan 2025; held `R4/fetch/zm9/zm_act_12097.pdf`, sha256
`9f0b2709b915ee4883871c1d63ded9208fc0ca81cef12910d8835065650126a2`, p. 363; unchanged in 2026 by Acts 10 & 17 of 2025):
`"43E. A deduction shall be allowed in ascertaining the gains or profits of a business of any levy payable or paid for a
charge year in accordance with the provisions of the Skills Development Levy Act, 2016."`
Reads explicit `company.skillsDevelopmentLevy` (alias `company.skillsDevelopmentLevyPaid`, neutral 0). Under Skills
Development Levy Act No. 46 of 2016 s. 6 (1) (b), employers with annual turnover `< K800 000` are exempt from SDL, so
no deduction applies when `0 < company.turnover < 800 000`. -/
def sdlDed (g : CanonGlobal) (zmProfit : Int) : Int × String :=
  if zmProfit ≤ 0 then (0, "") else
  if 0 < g.company.turnover && g.company.turnover < sdlDedTurnoverLimit then (0, "") else
  let coRaw := g.raw.getObjValD TaxKernel.K.«company».name
  let s1 := pos (TaxKernel.K.«skillsDevelopmentLevy».int coRaw 0)
  let s2 := pos (TaxKernel.K.«skillsDevelopmentLevyPaid».int coRaw 0)
  let amt := if s1 > 0 then s1 else s2
  if amt ≤ 0 then (0, "") else
  let ded := min zmProfit amt
  (ded, "; ITA Cap. 323 s. 43E (Act No. 22 of 2024 s. 5, unchanged 2026): deduction for Skills Development Levy payable/paid under Act No. 46 of 2016")

/-- Corporate deduction for Mineral Royalty payable and paid (2025 & 2026):
ITA Cap. 323 s. 43B, inserted by Income Tax (Amendment) Act No. 43 of 2021 s. 6 (s. 7 deleted s. 44 (p); held
`R4/fetch/zm9/zm_act_9980.pdf`, sha256 `63634f4422d67e262fb6bbc2e1861f15386759536ed223634394ad0bb42cf33d`, p. 541;
unchanged for 2025 & 2026 by Acts 22/2024, 10/2025 & 17/2025):
`"43B. A deduction shall be allowed in ascertaining gains or profits of a business of any mineral royalty payable and
paid for a charge year in pursuance of the provisions of the Mines and Minerals Development Act, 2015."`
Reads explicit `company.mineralRoyaltyPaid` (alias `company.mineralRoyalty`, neutral 0) on the ordinary CIT branch
(artisanal/small-scale mining presumptive tax takes its own branch and deducts `mineralRoyaltyPaid` there). -/
def mineralRoyaltyDed (g : CanonGlobal) (zmProfit : Int) : Int × String :=
  if zmProfit ≤ 0 then (0, "") else
  let coRaw := g.raw.getObjValD TaxKernel.K.«company».name
  let m1 := pos (TaxKernel.K.«mineralRoyaltyPaid».int coRaw 0)
  let m2 := pos (TaxKernel.K.«mineralRoyalty».int coRaw 0)
  let amt := if m1 > 0 then m1 else m2
  if amt ≤ 0 then (0, "") else
  let ded := min zmProfit amt
  (ded, "; ITA Cap. 323 s. 43B (Act No. 43 of 2021 s. 6, unchanged 2025/2026): deduction for mineral royalty payable and paid under the Mines and Minerals Development Act, 2015")

/-- Employer deduction for contributions to an approved fund (2025 & 2026):
* ITA Cap. 323 s. 37 (1), substituted by Income Tax (Amendment) Act No. 22 of 2024 s. 4 (assent 20 Dec 2024, in operation
  1 Jan 2025; held `R4/fetch/zm9/zm_act_12097.pdf`, sha256
  `9f0b2709b915ee4883871c1d63ded9208fc0ca81cef12910d8835065650126a2`, p. 363; unchanged for 2026 by Acts 10 & 17 of 2025):
  `"(1) A deduction shall be allowed in ascertaining the gains or profits of an employer for a charge year of any amount
  paid during the charge year by the employer by way of contribution to an approved fund."` (s. 2 defines `"approved fund"`
  as a pension scheme registered under the Pension Scheme Regulation Act, Cap. 255).
* ITA Cap. 323 s. 37 (2)-(3) (repealed and replaced by Income Tax (Amendment) Act No. 16 of 2017 s. 5; held
  `owners/ZM/law/zm_ita_amend_16_2017.pdf`, pp. 666-667): excludes contributions in arrear (`approvedFundArrears`) unless
  approved as a special lump sum contribution (`approvedFundSpecialLumpSum`), and caps current contributions at
  `20 %` of taxable emoluments paid by the employer (`company.taxableEmoluments`, else `company.payroll`; aggregate cap
  modelled, per-employee split not modelled). -/
def employerApprovedFundDed (g : CanonGlobal) (zmProfit : Int) : Int × String :=
  if zmProfit ≤ 0 then (0, "") else
  let coRaw := g.raw.getObjValD TaxKernel.K.«company».name
  let a1 := pos (TaxKernel.K.«approvedFundContributions».int coRaw 0)
  let a2 := pos (TaxKernel.K.«employerPensionContributions@amount».int coRaw 0)
  let amt := if a1 > 0 then a1 else a2
  if amt ≤ 0 then (0, "") else
  let isSpecial := TaxKernel.K.«approvedFundSpecialLumpSum».bool coRaw false
  let isArrears := TaxKernel.K.«approvedFundArrears».bool coRaw false
  if isArrears && !isSpecial then (0, "") else
  let ded :=
    if isSpecial then min zmProfit amt
    else
      let e1 := pos (TaxKernel.K.«taxableEmoluments».int coRaw 0)
      let emol := if e1 > 0 then e1 else pos g.company.payroll
      if emol ≤ 0 then 0
      else min zmProfit (min amt ((emol * 20) / 100))
  if ded ≤ 0 then (0, "") else
  (ded, "; ITA Cap. 323 s. 37 (1)-(3) (Act No. 16 of 2017 s. 5 & Act No. 22 of 2024 s. 4, unchanged 2026): employer approved-fund contribution deduction (20 % emoluments cap on current contributions)")

/-- Local Content Allowance (2 % deduction on prescribed locally grown agricultural inputs, 2025 & 2026):
* Primary statutory provision — ITA Cap. 323 s. 34B (1)-(3), inserted by Income Tax (Amendment) Act No. 20 of 2020
  (in operation 1 Jan 2021) and implemented by The Income Tax (Local Content Allowance) Regulations, S.I. No. 120 of 2020
  reg. 2 (verbatim statutory text reproduced in official ZRA Practice Note No. 1/2021, pp. 10 & 25, held
  `owners/ZM/law/zra/Practice-Note-1-2021.pdf`, sha256 `e445f5da9d0e715dbb5641023b446cf6ac365831dd13c7fc645550d633282892`):
  `"34B (1) Despite Section 29, where a person carrying on agro-processing or manufacturing incurs in a charge year,
  expenditure, other than expenditure of a capital nature on the growing or purchase of a prescribed agriculture product,
  a local content allowance of two per cent of the expenditure shall be deducted in ascertaining the gains or profits of
  that business for the charge year."`
  `"(2) The prescribed agriculture product referred to in subsection (1) shall be grown within the Republic."`
  `"(3) For purposes of this section, the local content allowance shall be claimed in each year that the expenditure is
  incurred but not exceeding three charge years."`
* Prescribed agricultural products in force for 2025 (and unchanged in 2026 pending a gazetted S.I. amending the Schedule
  to S.I. No. 120 of 2020): cassava, pineapple, mango (S.I. No. 120 of 2020), extended to tomatoes, sorghum, and millet
  (confirmed in official ZRA 2026 Budget Highlights §1.1.2, held `owners/ZM/law/zra/2026-Budget-Highlights.pdf`, sha256
  `d921802bd4ce207a11b069df742152718f649539b7e137f2eba92bfeb45e2bd1`, p. 3: `"Currently, there is a 2 percent local
  content allowance on income earned from value addition to tomatoes, pineapples, cassava, mango, sorghum, and millet."`).
  Proposed 2026 extension to milk, raw hides and skins is not wired pending the gazetted S.I.
* Conditions strictly enforced:
  1. Agro-processing or manufacturing business (`sector`/`businessActivity`/`flags`).
  2. Revenue (non-capital) expenditure (`company.localContentExpenditure` / `prescribedAgroExpenditure`, default 0;
     `localContentCapitalExpenditure = true` excluded).
  3. Prescribed product (`localContentProduct`, if supplied, must be in cassava/pineapple/mango/tomatoes/sorghum/millet)
     and grown within Zambia (`localContentGrownInZambia` / `grownInZambia`, default true; `false` excluded).
  4. Maximum 3 charge years (`localContentClaimYear` / `localContentYearsClaimed`, default 0 = year 1; `> 3` excluded). -/
def isLocalContentSector (g : CanonGlobal) : Bool :=
  let tags := companySectorList g ++ g.company.flags ++ [companyActivity g]
  let okTags := ["agroProcessing", "agro-processing", "agro_processing", "manufacturing", "manufacture", "agroManufacturing"]
  tags.any (fun t => okTags.contains t)

def localContentDed (g : CanonGlobal) (zmProfit : Int) : Int × String :=
  if zmProfit ≤ 0 || !isLocalContentSector g then (0, "") else
  let coRaw := g.raw.getObjValD TaxKernel.K.«company».name
  let e1 := pos (TaxKernel.K.«localContentExpenditure».int coRaw 0)
  let e2 := pos (TaxKernel.K.«prescribedAgroExpenditure».int coRaw 0)
  let exp := if e1 > 0 then e1 else e2
  if exp ≤ 0 then (0, "") else
  if TaxKernel.K.«localContentCapitalExpenditure».bool coRaw false then (0, "") else
  let grownZm : Bool :=
    match coRaw.getObjVal? TaxKernel.K.«localContentGrownInZambia».name with
    | .ok (.bool b) => b
    | _ =>
      match coRaw.getObjVal? TaxKernel.K.«grownInZambia».name with
      | .ok (.bool b) => b
      | _ => true
  if !grownZm then (0, "") else
  let yr1 := pos (TaxKernel.K.«localContentClaimYear».int coRaw 0)
  let yr2 := pos (TaxKernel.K.«localContentYearsClaimed».int coRaw 0)
  let yr := if yr1 > 0 then yr1 else yr2
  if yr > 3 then (0, "") else
  let prod := (TaxKernel.K.«localContentProduct».str coRaw "").toLower
  let prescribed := ["cassava", "pineapple", "pineapples", "mango", "mangoes", "tomato", "tomatoes", "sorghum", "millet"]
  if prod != "" && !prescribed.contains prod then (0, "") else
  let ded := min zmProfit (divR .down (200 * exp) 10000)
  if ded ≤ 0 then (0, "") else
  (ded, "; ITA Cap. 323 s. 34B (1)-(3) (Act No. 20 of 2020 & S.I. No. 120 of 2020 reg. 2, unchanged 2025/2026): 2 % local content allowance on prescribed locally grown agricultural inputs (max 3 charge years)")

/-- Development allowance, ITA Cap. 323 s. 34A (1)-(2), applicable to both 2025 and 2026.
Held official parliamentary consolidation (archive capture 17 Apr 2016),
owners/ZM/law/zm_ita_cap323.pdf, sha256
ee9fc06fdd8bf7f88c345fbb26cb6cf7439731ae65114fe8af18d71aa0d950c2, URL
http://www.parliament.gov.zm:80/sites/default/files/documents/acts/Income%20Tax%20Act.pdf:
"Where a person incurs expenditure on the growing of tea, coffee, or banana plant or citrus fruit trees,
or other similar plants or trees, an allowance ... of ten per centum of such expenditure shall be
deducted in ascertaining the gains or profits of that business for the charge year."
The Income Tax (Amendment) Act No. 20 of 2020 (effective 1 Jan 2021), amending s. 34A (2),
is reproduced verbatim in official ZRA Practice Note No. 1/2021 p. 10,
owners/ZM/law/zra/Practice-Note-1-2021.pdf, sha256
e445f5da9d0e715dbb5641023b446cf6ac365831dd13c7fc645550d633282892, URL
https://www.zra.org.zm/wp-content/uploads/2021/02/Practice-Note-No.-1-of-2021..pdf:
"The development allowance referred to in subsection (1) may, in the case of a person growing for first
time plants or trees referred to therein, be carried forward to the following charge years up to the first year
of production, but in no case shall the development allowance in respect of more than five consecutive years
be carried forward."
The same official note expressly includes rose flowers in the eligible crops.
Conditions: eligible crop and growing expenditure (inputs developmentCrop, developmentExpenditure);
current expenditure deduction (modelled at 10%, independent of first-time status);
carry-forward of already-computed allowances (input developmentAllowanceForward), only for a first-time
grower in the first production year (input flags), representing 1-5 consecutive allowance years
(input developmentAllowanceYears, modelled). Other similar plants/trees and multi-year state accumulation
are not modelled. No deduction is inferred from an unspecified crop or an unspecified carry-forward window. -/
def developmentAllowanceDed (g : CanonGlobal) (zmProfit : Int) : Int × String :=
  if zmProfit ≤ 0 then (0, "") else
  let coRaw := g.raw.getObjValD TaxKernel.K.«company».name
  let crop := (TaxKernel.K.«developmentCrop».str coRaw "").toLower
  let crops := ["tea", "coffee", "banana", "bananas", "citrus", "orange", "oranges", "lemon", "lemons", "rose", "roses", "roseflowers"]
  if !crops.contains crop then (0, "") else
  let exp := pos (TaxKernel.K.«developmentExpenditure».int coRaw 0)
  -- ITA Cap. 323 s. 34A (1): "ten per centum of such expenditure" (2025 and 2026).
  let current := divR .down (1000 * exp) BP
  let years := TaxKernel.K.«developmentAllowanceYears».int coRaw 0
  let carryEligible := TaxKernel.K.«firstTimeGrower».bool coRaw false &&
    TaxKernel.K.«firstProductionYear».bool coRaw false && years ≥ 1 && years ≤ 5
  -- ITA Cap. 323 s. 34A (2), Act No. 20 of 2020: "more than five consecutive years".
  let carried := if carryEligible then pos (TaxKernel.K.«developmentAllowanceForward».int coRaw 0) else 0
  let ded := min zmProfit (current + carried)
  if ded ≤ 0 then (0, "") else
  (ded, "; ITA Cap. 323 s. 34A (1)-(2) (Act No. 20 of 2020, effective 1 Jan 2021; unchanged 2025/2026): 10 % development allowance, first-time growing carry-forward up to first production and five consecutive allowance years")

/-- Disallowed interest carry-forward under ITA Cap. 323 s. 29 (4) & (4A) (2025 vs 2026):
* 2025: Income Tax (Amendment) Act No. 43 of 2021 s. 5 (a)-(b) (held `R4/fetch/zm9/zm_act_9980.pdf`, sha256
  `63634f4422d67e262fb6bbc2e1861f15386759536ed223634394ad0bb42cf33d`, p. 540):
  `"(4) Interest on which a deduction is not allowed under this section may be treated as incurred during the next charge year
  and carried forward for five years, except that interest may be carried forward for ten years by a person carrying on a
  mining operation or generating electricity."`
  `"(4A) The interest referred to in subsection (4) shall not exceed thirty percent of the tax earnings before interest, tax,
  depreciation and amortisation."`
* 2026: Income Tax (Amendment) (No. 2) Act No. 17 of 2025 s. 3 (b) (in operation 1 Jan 2026; held `R4/zm/law/zm_ita17_2025.pdf`,
  sha256 `e8f7f240fb849438829eaf5495c86d758691e5877eb4eae02553a89d497d4d64`, p. 270):
  `"(4) Interest on which a deduction is not allowed under this section may be treated as incurred during the next charge year
  and carried forward."` (5-year / 10-year time limitation removed from 1 Jan 2026; 30 % / 70 % EBITDA cap retained).
* Reads `company.disallowedInterestForward` (or alias `company.interestCarryForward`) and optional
  `company.disallowedInterestAgeYears` (default 0 = within window). Deducted only up to unused current-year EBITDA interest
  headroom `pos (cap - pos co.interestExpense)` while preserving tax EBITDA. Zero-key clean when absent. -/
def isLongInterestCarrySector (g : CanonGlobal) : Bool :=
  let secs := companySectorList g
  let act := companyActivity g
  let longTags := ["mining", "electricity", "electricityGeneration", "power", "powerGeneration"]
  secs.any (fun s => longTags.contains s) || g.company.flags.any (fun s => longTags.contains s) || longTags.contains act

def disallowedInterestCfDed (is2026 : Bool) (g : CanonGlobal) (reg : CorpRegime) (coBase : Company) : Int × Int × String :=
  if reg.interestCapBp < 0 then (0, 0, "") else
  let coRaw := g.raw.getObjValD TaxKernel.K.«company».name
  let cf1 := pos (TaxKernel.K.«disallowedInterestForward».int coRaw 0)
  let cf2 := pos (TaxKernel.K.«interestCarryForward».int coRaw 0)
  let cf := if cf1 > 0 then cf1 else cf2
  if cf ≤ 0 then (0, 0, "") else
  let age := pos (TaxKernel.K.«disallowedInterestAgeYears».int coRaw 0)
  let maxYrs := if isLongInterestCarrySector g then 10 else 5
  if !is2026 && age > maxYrs then (0, 0, "") else
  let ebitdaBase := CorpRegime.ebitdaOf coBase
  let cap := divR .down (reg.interestCapBp * pos ebitdaBase) BP
  let headroom := pos (cap - pos coBase.interestExpense)
  let ded := min cf headroom
  if ded ≤ 0 then (0, 0, "") else
  let st :=
    if is2026 then
      "; ITA Cap. 323 s. 29 (4) & (4A) (Act No. 17 of 2025 s. 3 (b), in operation 1 Jan 2026): disallowed interest carried forward without time limit within EBITDA interest cap"
    else
      s!"; ITA Cap. 323 s. 29 (4) & (4A) (Act No. 43 of 2021 s. 5 (a)-(b)): disallowed interest carried forward ({maxYrs}-year limit) within 30 % EBITDA cap"
  (ded, ebitdaBase, st)

/-- Loss carry-forward time-limits (2025 and 2026), ITA Cap. 323 s. 30 (3) (a)-(b).
Income Tax (Amendment) Act No. 6 of 2015 s. 4 repeals/replaces section 30, effective 1 July 2015.
Official National Assembly PDF, p. 144, held jobs/ownzm/ita_node4887.pdf, SHA256
9c85c2ac1bc1617d892fe6dd7e59ef58e2efeab5d49bd95f4c78e6401458f323, URL
https://www.parliament.gov.zm/sites/default/files/documents/amendment_act/The%20Income%20Tax%20%28Amendment%29%20%20Act%20No.%206%20of%202015.pdf:
"(3) Subject to subsection (1) and (2), a loss incurred by a person —
(a) carrying on a mining operation or hydro and thermo power generation, shall not be
carried forward beyond ten subsequent charge years after the charge year in which the loss is incurred; and
(b) in any other case shall not be carried forward beyond five subsequent years after the charge year
in which the loss was incurred."
Income Tax (Amendment) (No. 2) Act No. 19 of 2015 s. 4, effective 1 Jan 2016, p. 446, held
jobs/ownzm/ita_node4886.pdf, SHA256
f9a2774a901ad8b3135b25c0cb0aaf368404f5ec44123f46f69e5b2ea4c80dde, URL
https://www.parliament.gov.zm/sites/default/files/documents/amendment_act/The%20Income%20Tax%20%28Amendment%29%29%20Act%20No.%2019%20of%202015.pdf:
"Section thirty of the principal Act is amended in paragraph (a) of subsection (3) by the deletion
of the words 'hydro and thermo power' and the substitution therefor of the word 'electricity'."
Thus ten subsequent years for mining and electricity generation, five for other sources in both keys.
The ordinary loss-offset amount restriction is handled by citR (Act No. 22 of 2024 s. 3: 50%).
2026 railway PPP SPV exception: s. 30 (3A), inserted by Act No. 17 of 2025 s. 4 (c), effective
1 Jan 2026, twelve subsequent years (held R4/zm/law/zm_ita17_2025.pdf, SHA256
e8f7f240fb849438829eaf5495c86d758691e5877eb4eae02553a89d497d4d64).
Conditions: mining operation/generation/railway SPV (sector/flag/activity inputs, classified below);
eligible same-source lossesForward and lossAgeYears (inputs, neutral age 0 = within statutory window);
expiry and ordinary tax above the expiry boundary (modelled). Source apportionment and historical
loss creation are supplied in the eligible-loss input, not calculated by this time-window function. -/
def isPowerGenLossSector (g : CanonGlobal) : Bool :=
  let tags := companySectorList g ++ g.company.flags ++ [companyActivity g]
  let pTags := ["hydro", "hydroPower", "thermal", "thermalPower", "power", "powerGeneration", "electricityGeneration"]
  tags.any (fun t => pTags.contains t)

def effectiveLossesForward (is2026 : Bool) (g : CanonGlobal) : Int × String :=
  let lf := g.company.lossesForward
  if lf ≤ 0 then (lf, "") else
  let age := pos (TaxKernel.K.«lossAgeYears».int (g.raw.getObjValD TaxKernel.K.«company».name) 0)
  if age ≤ 0 then (lf, "") else
  let tags := companySectorList g ++ g.company.flags
  let (maxYrs, basis) :=
    if is2026 && tags.contains "railwayPppSpv" then
      (12, "ITA Cap. 323 s. 30 (3A) (Act No. 17 of 2025 s. 4 (c), 2026): 12-year railway PPP SPV loss carry-forward limit")
    -- ITA Cap. 323 s. 30 (3) (a), Act No. 6 of 2015 s. 4: "ten subsequent charge years".
    else if isMiningOperations g ||
      ["mining", "miningOperations", "artisanalMining", "smallScaleMining"].contains (companyActivity g) then
      (10, "ITA Cap. 323 s. 30 (3) (a) (Act No. 6 of 2015 s. 4, unchanged 2025/2026): 10-year mining-operation loss carry-forward limit")
    else if isPowerGenLossSector g then
      (10, "ITA Cap. 323 s. 30 (3) (a) (Acts No. 6 of 2015 s. 4 and No. 19 of 2015 s. 4, unchanged 2025/2026): 10-year electricity-generation loss carry-forward limit")
    else
      -- ITA Cap. 323 s. 30 (3) (b), Act No. 6 of 2015 s. 4: "five subsequent years".
      (5, "ITA Cap. 323 s. 30 (3) (b) (Act No. 6 of 2015 s. 4, unchanged 2025/2026): 5-year general loss carry-forward limit")
  if age > maxYrs then (0, s!"; {basis} exceeded (age {age} > {maxYrs} yrs, loss expired)")
  else (lf, "")

/-- Special section 82A final withholding taxes on companies (2025 & 2026):
* Branch profits WHT 20 %: ITA Cap. 323 s. 82A (1) (h) (substituted by Income Tax (Amendment) Act No. 43 of 2021
  s. 10 (a), held `R4/fetch/zm9/zm_act_9980.pdf`, sha256 `63634f4422d67e262fb6bbc2e1861f15386759536ed223634394ad0bb42cf33d`)
  & Charging Schedule para 6A (rate raised from 15 % to 20 % by Income Tax (Amendment) Act No. 17 of 2018 s. 17 (d),
  held `R4/fetch/zm9/zm_act_7852.pdf`, sha256 `cb11fb104992954ca0d74a9b029c2fedea3b944218ab4885536c9ee228f72f73`, p. 326;
  unchanged 2025 & 2026): reads `company.repatriatedBranchProfits` (alias `company.branchProfits`, neutral 0).
* Commodity royalty WHT 15 % final: ITA Cap. 323 s. 82A (1) (i) (Act No. 43 of 2021 s. 10 (a)) & Charging Schedule
  para 7 (general 15 % s. 82A rate; corroborated by ZRA WHT leaflet 2023 `R4/fetch/p13/zm_wht_leaflet_2023.pdf`:
  `"deduct withholding tax at a rate of 15%. The tax deducted is a final Tax."`; unchanged 2025 & 2026): reads
  `company.commodityRoyaltyPaid` (neutral 0).
* Distributed income of an income REIT 15 % final: ITA Cap. 323 s. 82A (1) (j) (inserted as (k) by Act No. 43 of 2021
  s. 10 (a), renumbered (j) by Act No. 24 of 2022 s. 6 (b), held `R4/fetch/zm9/zm_act_10830.pdf`, sha256
  `e86eebd91b5ae7cc4987f897afb5106402cae55ad65f750c74b93f61cf6540f8`, p. 535), s. 82A (1D) (`"the gross rent collected
  by that income real estate investment trust minus twenty-five percent of gross collections"`), s. 63 (1) (x) (Act
  43/2021 s. 8: final tax) & Charging Schedule para 7 (15 %): triggered when entity has `"reit"` / `"incomeReit"` tag
  and `company.reitGrossRent` (alias `company.grossRentCollected`, neutral 0) > 0.
* Note: s. 82A (1) (j) 20 % reinsurance premium WHT enacted by Act 43/2021 was repealed by Act No. 24 of 2022 ss. 6 (a)
  & 13 (f) (ii), so no reinsurance WHT applies in 2025 or 2026. -/
def specialWhtCharges (g : CanonGlobal) : List Charge :=
  let coRaw := g.raw.getObjValD TaxKernel.K.«company».name
  let bp1 := pos (TaxKernel.K.«repatriatedBranchProfits».int coRaw 0)
  let bp2 := pos (TaxKernel.K.«branchProfits».int coRaw 0)
  let branchAmt := if bp1 > 0 then bp1 else bp2
  let branchCh :=
    if branchAmt > 0 then
      [flatCharge .incomeOther "Withholding tax on repatriated branch profits (20 %)" (divR .down (2000 * branchAmt) 10000)
        (base := branchAmt) (bearer := .entity)
        (statute := "Income Tax Act Cap. 323 s. 82A (1) (h) (Act No. 43 of 2021 s. 10 (a)) & Charging Schedule para 6A (Act No. 17 of 2018 s. 17 (d); unchanged 2025 & 2026): 20 % WHT on branch profits")]
    else []
  let commRoy := pos (TaxKernel.K.«commodityRoyaltyPaid».int coRaw 0)
  let commCh :=
    if commRoy > 0 then
      [flatCharge .incomeOther "Withholding tax on commodity royalty (15 % final)" (divR .down (1500 * commRoy) 10000)
        (base := commRoy) (bearer := .entity)
        (statute := "Income Tax Act Cap. 323 s. 82A (1) (i) (Act No. 43 of 2021 s. 10 (a)) & Charging Schedule para 7 (unchanged 2025 & 2026; ZRA WHT leaflet 2023): 15 % final WHT on commodity royalty")]
    else []
  let tags := citEntityTags g
  let isReit := tags.contains "reit" || tags.contains "incomeReit"
  let gr1 := pos (TaxKernel.K.«reitGrossRent».int coRaw 0)
  let gr2 := pos (TaxKernel.K.«grossRentCollected».int coRaw 0)
  let grossRent := if gr1 > 0 then gr1 else gr2
  let reitCh :=
    if isReit && grossRent > 0 then
      let distBase := grossRent - divR .down (2500 * grossRent) 10000
      [flatCharge .incomeOther "Withholding tax on distributed income of income REIT (15 % on gross rent minus 25 %)" (divR .down (1500 * distBase) 10000)
        (base := distBase) (bearer := .entity)
        (statute := "Income Tax Act Cap. 323 s. 82A (1) (j), s. 82A (1D), s. 63 (1) (x) (Act No. 43 of 2021 ss. 8, 10 (a)-(b) & Act No. 24 of 2022 s. 6 (b)) & Charging Schedule para 7 (unchanged 2025 & 2026): 15 % final WHT on distributed income of income REIT (gross rent less 25 %)")]
    else []
  branchCh ++ commCh ++ reitCh

/-- Advance Income Tax without a valid Tax Clearance Certificate (ITA Cap. 323 s. 81C (1), (1A) & Charging Schedule
para 6 (2), 2025 & 2026):
* **2025** (Income Tax (Amendment) Act No. 22 of 2024 ss. 10 & 15 (b), assent 20 Dec 2024, in operation 1 Jan 2025; held
  `R4/fetch/zm9/zm_act_12097.pdf`, sha256 `9f0b2709b915ee4883871c1d63ded9208fc0ca81cef12910d8835065650126a2`, pp. 365 & 368):
  - s. 81C (1A): `"Subject to subsection (3), a person or partnership shall pay advance income tax, at the rate specified
    in the Charging Schedule, where that person or partnership, without a tax clearance certificate, is— (a) exporting
    goods for commercial purposes at the port of entry; or (b) remitting a transaction above two thousand United States
    dollars or kwacha equivalent through a commercial bank."`
  - Charging Schedule para 6 (2): `"The tax required to be paid under section 81C shall be at the rate of fifteen percent
    of the value for any— (a) import or export for duty purposes of the goods; and (b) remittance."`
* **2026** (Income Tax (Amendment) (No. 2) Act No. 17 of 2025 s. 11, assent 23 Dec 2025, in operation 1 Jan 2026; held
  `R4/zm/law/zm_ita17_2025.pdf`, sha256 `e8f7f240fb849438829eaf5495c86d758691e5877eb4eae02553a89d497d4d64`, p. 273;
  corroborated by ZRA 2026 Budget Highlights §1.2.2):
  - s. 81C (1A) amended by deleting para (b) and substituting `"(c) remitting a transaction above two thousand United
    States Dollars or Kwacha equivalent."` — extending 15 % AIT on foreign remittances > USD 2,000 without a TCC from
    commercial banks only (2025) to all financial institutions and remittance platforms (2026).
  - Charging Schedule para 6 (2) rate unchanged at **15 %**.
* Conditions strictly enforced:
  1. Applies ONLY when the company has no valid Tax Clearance Certificate (`company.noTaxClearanceCertificate = true` or
     `company.hasTaxClearanceCertificate = false`; default `hasTaxClearanceCertificate = true` so ordinary compliant
     companies are untouched) and is not exempt under s. 81C (3) (`company.aitExempt = true` exempts).
  2. Commercial import/export value for duty purposes: `company.commercialImportValue` / `company.importValueForDuty`
     and `company.commercialExportValue` / `company.exportValueForDuty` (neutral 0).
  3. Remittance > USD 2,000 or Kwacha equivalent: `company.foreignRemittance` (alias `company.remittanceAmount`,
     neutral 0) AND explicit threshold trigger (`company.remittanceExceedsUsd2000 = true`, or `company.remittanceUsd > 2000`,
     or `company.fxRateZmwPerUsd > 0` with `remittance > 2000 * fxRate`). In 2025, applies ONLY to commercial bank
     remittances (`company.throughCommercialBank = true` or `company.remittanceChannel` in `["commercialBank", "bank"]`);
     in 2026, applies regardless of channel (commercial bank, non-bank financial institution, or remittance platform). -/
def advanceIncomeTaxCharges (is2026 : Bool) (g : CanonGlobal) : List Charge :=
  let coRaw := g.raw.getObjValD TaxKernel.K.«company».name
  let hasTcc : Bool :=
    match coRaw.getObjVal? TaxKernel.K.«hasTaxClearanceCertificate».name with
    | .ok (.bool b) => b
    | _ => !(TaxKernel.K.«noTaxClearanceCertificate».bool coRaw false)
  let aitExempt := TaxKernel.K.«aitExempt».bool coRaw false
  if hasTcc || aitExempt then [] else
  let imp1 := pos (TaxKernel.K.«commercialImportValue».int coRaw 0)
  let imp2 := pos (TaxKernel.K.«importValueForDuty».int coRaw 0)
  let impVal := if imp1 > 0 then imp1 else imp2
  let exp1 := pos (TaxKernel.K.«commercialExportValue».int coRaw 0)
  let exp2 := pos (TaxKernel.K.«exportValueForDuty».int coRaw 0)
  let expVal := if exp1 > 0 then exp1 else exp2
  let impCh :=
    if impVal > 0 then
      [flatCharge .incomeOther "Advance Income Tax on commercial import without Tax Clearance Certificate (15 %)"
        (divR .down (1500 * impVal) 10000) (base := impVal) (bearer := .entity)
        (statute := "Income Tax Act Cap. 323 s. 81C (1) & Charging Schedule para 6 (2) (a) (Act No. 22 of 2024 s. 15 (b), unchanged 2026): 15 % AIT on commercial import value for duty purposes without TCC")]
    else []
  let expCh :=
    if expVal > 0 then
      [flatCharge .incomeOther "Advance Income Tax on commercial export without Tax Clearance Certificate (15 %)"
        (divR .down (1500 * expVal) 10000) (base := expVal) (bearer := .entity)
        (statute := "Income Tax Act Cap. 323 s. 81C (1A) (a) & Charging Schedule para 6 (2) (a) (Act No. 22 of 2024 ss. 10, 15 (b), unchanged 2026): 15 % AIT on commercial export value for duty purposes without TCC")]
    else []
  let rem1 := pos (TaxKernel.K.«foreignRemittance».int coRaw 0)
  let rem2 := pos (TaxKernel.K.«remittanceAmount».int coRaw 0)
  let remVal := if rem1 > 0 then rem1 else rem2
  let fxRate := pos (TaxKernel.K.«fxRateZmwPerUsd».int coRaw 0)
  let exceedsThr :=
    TaxKernel.K.«remittanceExceedsUsd2000».bool coRaw false ||
    TaxKernel.K.«remittanceUsd».int coRaw 0 > 2000 ||
    (fxRate > 0 && remVal > 2000 * fxRate)
  let ch := TaxKernel.K.«remittanceChannel».str coRaw ""
  let isBankCh :=
    TaxKernel.K.«throughCommercialBank».bool coRaw false || ch == "commercialBank" || ch == "bank"
  let remEligible := remVal > 0 && exceedsThr && (is2026 || isBankCh)
  let remCh :=
    if remEligible then
      let st :=
        if is2026 then
          "Income Tax Act Cap. 323 s. 81C (1A) (c) & Charging Schedule para 6 (2) (b) (Act No. 22 of 2024 s. 15 (b); amended by Act No. 17 of 2025 s. 11, in operation 1 Jan 2026): 15 % AIT on remittance above USD 2 000 or Kwacha equivalent without TCC (any channel)"
        else
          "Income Tax Act Cap. 323 s. 81C (1A) (b) & Charging Schedule para 6 (2) (b) (Act No. 22 of 2024 ss. 10, 15 (b), in operation 1 Jan 2025): 15 % AIT on remittance above USD 2 000 or Kwacha equivalent through a commercial bank without TCC"
      [flatCharge .incomeOther "Advance Income Tax on remittance above USD 2,000 without Tax Clearance Certificate (15 %)"
        (divR .down (1500 * remVal) 10000) (base := remVal) (bearer := .entity) (statute := st)]
    else []
  impCh ++ expCh ++ remCh

def corporateFor (exemptThr : Int) (totStatute : String) (is2026 : Bool := false) : Family :=
  { name := "1200 Corporate income tax", covers := [.cit],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      let (mainCh, isExempt) :=
        match (citExemptOrgStatute is2026 g).orElse (fun _ => nonResShippingExemptStatute g) with
        | some exSt =>
          -- ITA Cap. 323 s. 15 & Second Schedule Part III para 5 (1), 5 (4) / para 6 (1)-(2): exempt entity 0 % CIT
          (flatCharge .cit "Corporate income tax (exempt organisation, Second Schedule Part III)" 0
            (base := pos g.company.profit) (bearer := .entity) (statute := exSt), true)
        | none =>
          if isArtisanalMiningEligible is2026 g then (artisanalMiningCharge is2026 g, false)
          else if isTurnoverEligible is2026 g then (turnoverTaxCharge exemptThr totStatute g, false)
          else
            let (reg, st) := pickCorpRegime is2026 g
            let fsp := foreignProfitExcl g
            let p1 := g.company.profit - fsp
            let (fundEx, fundSt) := fundExemptAmt is2026 g p1
            let p2 := p1 - fundEx
            let (disDed, disSt) := disabledEmpDed is2026 g p2
            let (sdlD, sdlSt) := sdlDed g (p2 - disDed)
            let (mrD, mrSt) := mineralRoyaltyDed g (p2 - disDed - sdlD)
            let (afD, afSt) := employerApprovedFundDed g (p2 - disDed - sdlD - mrD)
            let (lcD, lcSt) := localContentDed g (p2 - disDed - sdlD - mrD - afD)
            let (daD, daSt) := developmentAllowanceDed g (p2 - disDed - sdlD - mrD - afD - lcD) -- ITA s. 34A (1)-(2)
            let p3 := p2 - disDed - sdlD - mrD - afD - lcD - daD
            let coPreCf := if fsp > 0 || fundEx > 0 || disDed > 0 || sdlD > 0 || mrD > 0 || afD > 0 || lcD > 0 || daD > 0 then { g.company with profit := p3 } else g.company
            let (cfDed, ebitdaFix, cfSt) := disallowedInterestCfDed is2026 g reg coPreCf
            let p4 := p3 - cfDed
            let cd := charitableDed g p4
            let (effLoss, lossSt) := effectiveLossesForward is2026 g
            let co' :=
              if fsp > 0 || fundEx > 0 || disDed > 0 || sdlD > 0 || mrD > 0 || afD > 0 || lcD > 0 || daD > 0 || cfDed > 0 || cd != 0 || effLoss != g.company.lossesForward then
                { g.company with profit := p4 - cd, ebitda := if cfDed > 0 then ebitdaFix else g.company.ebitda,
                                 lossesForward := effLoss }
              else g.company
            let (ftc, ftcSt) := coForeignTaxCredit g reg co'
            (R4.citCharge reg minT co' (st ++ fundSt ++ disSt ++ sdlSt ++ mrSt ++ afSt ++ lcSt ++ daSt ++ cfSt ++ lossSt ++ ftcSt) (credit := ftc) (step := 1), false)
      let whtActive :=
        if isCornStarchMfez g then whtCornStarchMfez
        else if isMfezExportWhtExempt g then whtMfezExport
        else if isMiningOperations g then whtMining
        else whtR
      [mainCh] ++ companyRentalCharges is2026 g isExempt ++ companyWhtCharges is2026 whtActive g ++ specialWhtCharges g ++ advanceIncomeTaxCharges is2026 g }

def corporate : Family :=
  corporateFor 12000 "Income Tax Act Cap. 323 s. 64A & Ninth Schedule Part II (Act No. 22 of 2024 ss. 8, 14 (b), in operation 1 Jan 2025): 0 % up to K12 000, 5 % above K12 000 up to K5 000 000 (excludes consultancy & mining)" false

def corporate26 : Family :=
  corporateFor 30000 "Income Tax Act Cap. 323 s. 64A & Ninth Schedule Part II (Act No. 17 of 2025 ss. 7 (b), 16 (b), in operation 1 Jan 2026; ZRA Turnover Tax Guide June 2026 p. 3): 0 % up to K30 000, 5 % above K30 000 up to K5 000 000 (excludes consultancy & mining)" true

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporate.run [] { id := "tt25", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("turnoverRegime", Lean.Json.bool true)])], company := { profit := 100000, turnover := 1000000 } } []).map (·.due)) == [49400]
#guard ((corporate26.run [] { id := "tt26", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("turnoverRegime", Lean.Json.bool true)])], company := { profit := 100000, turnover := 1000000 } } []).map (·.due)) == [48500]
#guard ((corporate26.run [] { id := "tt26_ex", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("turnoverRegime", Lean.Json.bool true)])], company := { profit := 100000, turnover := 30000 } } []).map (·.due)) == [0]
#guard ((corporate26.run [] { id := "tt26_hi", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("turnoverRegime", Lean.Json.bool true)])], company := { profit := 1000000, turnover := 5000001 } } []).map (·.due)) == [300000]
-- guards changed 2 Dec (X-b6ba2a7a): profit is net of the donations; only the excess over 15 % of (profit + donations) is added back
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporate.run [] { id := "ch_co1", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("charitableDonations", Lean.Json.num 100000)])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [300000]
#guard ((corporate26.run [] { id := "ch_co2", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("charitableDonations", Lean.Json.num 250000)])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [318750]
#guard ((corporate26.run [] { id := "ch_coloss", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("charitableDonations", Lean.Json.num 100000)])], company := { profit := 1000000, turnover := 10000000, lossesForward := 1000000 } } []).map (·.due)) == [150000]
#guard ((corporate.run [] { id := "fsp25", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("foreignSourceProfit", Lean.Json.num 400000)])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [180000]
#guard ((corporate26.run [] { id := "fsp26", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("foreignSourceProfit", Lean.Json.num 1000000)])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [0]
#guard ((corporate.run [] { id := "sec_ag25", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "agriculture")])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [100000]
#guard ((corporate26.run [] { id := "sec_ag26", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.arr #[Lean.Json.str "agriculture"])])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [100000]
#guard ((corporate.run [] { id := "sec_tel25", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "telecom")])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [350000]
#guard ((corporate26.run [] { id := "sec_tel26", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "telecom")])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [350000]
#guard ((corporate26.run [] { id := "tt_mine", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("turnoverRegime", Lean.Json.bool true), ("sector", Lean.Json.str "mining")])], company := { profit := 1000000, turnover := 2000000 } } []).map (·.due)) == [300000]
#guard ((corporate.run [] { id := "tt_cons25", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("turnoverRegime", Lean.Json.bool true), ("sector", Lean.Json.str "consultancy")])], company := { profit := 1000000, turnover := 2000000 } } []).map (·.due)) == [300000]
#guard ((corporate26.run [] { id := "tt_cons26", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("turnoverRegime", Lean.Json.bool true), ("businessActivity", Lean.Json.str "profession")])], company := { profit := 1000000, turnover := 2000000 } } []).map (·.due)) == [300000]
#guard ((corporate.run [] { id := "tt_ret25", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("turnoverRegime", Lean.Json.bool true), ("sector", Lean.Json.str "retail")])], company := { profit := 1000000, turnover := 2000000 } } []).map (·.due)) == [99400]
#guard ((corporate26.run [] { id := "tt_ret26", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("turnoverRegime", Lean.Json.bool true), ("sector", Lean.Json.str "retail")])], company := { profit := 1000000, turnover := 2000000 } } []).map (·.due)) == [98500]
#guard ((corporate.run [] { id := "ilr_bank25", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "bank")])], company := { profit := 1000000, interestExpense := 500000, ebitda := 1500000 } } []).map (·.due)) == [300000]
#guard ((corporate.run [] { id := "ilr_pen25", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "pension")])], company := { profit := 1000000, interestExpense := 500000, ebitda := 1500000 } } []).map (·.due)) == [300000]
#guard ((corporate26.run [] { id := "ilr_pen26", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "pensionFund")])], company := { profit := 1000000, interestExpense := 500000, ebitda := 1500000, lossesForward := 1000000 } } []).map (·.due)) == [150000]
#guard ((corporate26.run [] { id := "ilr_ins26", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "insurer")])], company := { profit := 1000000, interestExpense := 500000, ebitda := 1500000 } } []).map (·.due)) == [300000]
#guard ((corporate26.run [] { id := "ilr_bank_loss26", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "bank")])], company := { profit := 1000000, interestExpense := 500000, ebitda := 1500000, lossesForward := 1000000 } } []).map (·.due)) == [150000]
#guard ((corporate26.run [] { id := "ilr_mfg26", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "manufacturing")])], company := { profit := 1000000, interestExpense := 500000, ebitda := 1500000 } } []).map (·.due)) == [315000]
#guard ((corporate.run [] { id := "fund25_dist60", entity := .company, household := default, raw := Lean.Json.mkObj [("entityKind", Lean.Json.str "fund"), ("company", Lean.Json.mkObj [("distributedBp", Lean.Json.num 6000)])], company := { profit := 1000000 } } []).map (·.due)) == [120000]
#guard ((corporate.run [] { id := "fund25_dist100", entity := .company, household := default, raw := Lean.Json.mkObj [("entityKind", Lean.Json.str "fund"), ("company", Lean.Json.mkObj [("distributedBp", Lean.Json.num 10000)])], company := { profit := 1000000 } } []).map (·.due)) == [0]
#guard ((corporate.run [] { id := "fund25_nodist", entity := .company, household := default, raw := Lean.Json.mkObj [("entityKind", Lean.Json.str "fund"), ("company", Lean.Json.mkObj [])], company := { profit := 1000000 } } []).map (·.due)) == [300000]
#guard ((corporate.run [] { id := "pfind25_ret", entity := .company, household := default, raw := Lean.Json.mkObj [("entityKind", Lean.Json.str "fund"), ("company", Lean.Json.mkObj [("distributedBp", Lean.Json.num 0)])], company := { profit := 1000000, flags := ["privateFund"] } } []).map (·.due)) == [300000]
#guard ((corporate26.run [] { id := "pfind26_ret", entity := .company, household := default, raw := Lean.Json.mkObj [("entityKind", Lean.Json.str "fund"), ("company", Lean.Json.mkObj [("distributedBp", Lean.Json.num 0)])], company := { profit := 1000000, flags := ["privateFund"] } } []).map (·.due)) == [0]
#guard ((corporate26.run [] { id := "fund26_dist75", entity := .company, household := default, raw := Lean.Json.mkObj [("entityKind", Lean.Json.str "fund"), ("company", Lean.Json.mkObj [("distributedBp", Lean.Json.num 7500)])], company := { profit := 1000000 } } []).map (·.due)) == [75000]
#guard ((corporate26.run [] { id := "co26_dist100", entity := .company, household := default, raw := Lean.Json.mkObj [("entityKind", Lean.Json.str "company"), ("company", Lean.Json.mkObj [("distributedBp", Lean.Json.num 10000)])], company := { profit := 1000000 } } []).map (·.due)) == [300000]
#guard ((corporate.run [] { id := "ex_la25", entity := .company, household := default, company := { profit := 1000000, flags := ["localAuthority"], paymentsAbroad := [{ kind := .dividend, amount := 1000000 }] } } []).map (·.due)) == [0, 200000]
#guard ((corporate26.run [] { id := "ex_la26", entity := .company, household := default, company := { profit := 1000000, flags := ["localAuthority"] } } []).map (·.due)) == [0]
#guard ((corporate.run [] { id := "ex_tu25", entity := .company, household := default, company := { profit := 1000000, flags := ["tradeUnion"] } } []).map (·.due)) == [0]
#guard ((corporate26.run [] { id := "ex_af26", entity := .company, household := default, company := { profit := 1000000, flags := ["approvedFund"] } } []).map (·.due)) == [0]
#guard ((corporate.run [] { id := "ex_sb25", entity := .company, household := default, company := { profit := 1000000, flags := ["statutoryBody"] } } []).map (·.due)) == [0]
#guard ((corporate.run [] { id := "ex_reit25", entity := .company, household := default, company := { profit := 1000000, flags := ["reit"] } } []).map (·.due)) == [0]
#guard ((corporate26.run [] { id := "ex_reit26", entity := .company, household := default, company := { profit := 1000000, flags := ["incomeReit"] } } []).map (·.due)) == [0]
#guard ((corporate.run [] { id := "ex_pbo25", entity := .company, household := default, company := { profit := 1000000, flags := ["pbo"] } } []).map (·.due)) == [0]
#guard ((corporate26.run [] { id := "ex_pbo26", entity := .company, household := default, raw := Lean.Json.mkObj [("entityKind", Lean.Json.str "charity")], company := { profit := 1000000 } } []).map (·.due)) == [0]
#guard ((corporate26.run [] { id := "ex_pbo_bus26", entity := .company, household := default, company := { profit := 1000000, flags := ["pbo", "unrelatedBusiness"] } } []).map (·.due)) == [300000]
-- ITA Cap. 323 ss. 75 (2) & 76 (1), (3): corporate ordinary foreign tax credit (2025 & 2026)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporate.run [] { id := "cftc25_full", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("foreignDividendsReceived", Lean.Json.num 200000), ("foreignTaxPaid", Lean.Json.num 40000)])], company := { profit := 1000000, dividendsReceived := 200000 } } []).map (·.due)) == [260000]
#guard ((corporate26.run [] { id := "cftc26_cap", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("foreignDividendsReceived", Lean.Json.num 200000), ("foreignTaxPaid", Lean.Json.num 80000)])], company := { profit := 1000000, dividendsReceived := 200000 } } []).map (·.due)) == [240000]
#guard ((corporate26.run [] { id := "cftc26_mix", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("dividendsReceived", Lean.Json.num 400000), ("foreignDividendsReceived", Lean.Json.num 200000), ("foreignTaxPaid", Lean.Json.num 70000)])], company := { profit := 800000, dividendsReceived := 200000 } } []).map (·.due)) == [186000]
#guard ((corporate.run [] { id := "cftc25_rec", entity := .company, household := default, incomes := [{ kind := .interest, amount := 100000, foreign := true, withheld := 15000 }], company := { profit := 1000000 } } []).map (·.due)) == [285000]
#guard ((corporate26.run [] { id := "cftc26_nr", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("taxResident", Lean.Json.bool false), ("foreignDividendsReceived", Lean.Json.num 200000), ("foreignTaxPaid", Lean.Json.num 40000)])], company := { profit := 1000000, dividendsReceived := 200000 } } []).map (·.due)) == [300000]
#guard ((corporate26.run [] { id := "cftc26_nofinc", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("foreignTaxPaid", Lean.Json.num 40000)])], company := { profit := 1000000 } } []).map (·.due)) == [300000]
#guard ((corporate26.run [] { id := "cftc26_loss", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("foreignDividendsReceived", Lean.Json.num 200000), ("foreignTaxPaid", Lean.Json.num 40000)])], company := { profit := 0, dividendsReceived := 200000 } } []).map (·.due)) == [0]
#guard ((corporate26.run [] { id := "cftc26_agri", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "agriculture"), ("foreignDividendsReceived", Lean.Json.num 200000), ("foreignTaxPaid", Lean.Json.num 40000)])], company := { profit := 1000000, dividendsReceived := 200000 } } []).map (·.due)) == [80000]
-- ITA Cap. 323 Charging Schedule para 5 (c), (f), (l) (Act 22/2024 s. 15) & 2026 railway PPP SPV para 5 (m), ss. 29 (1C), 30 (1A) (Act 17/2025 ss. 3, 4, 17)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporate.run [] { id := "cu25", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "copperCathodeManufacturing")])], company := { profit := 1000000, interestExpense := 500000, ebitda := 1500000 } } []).map (·.due)) == [210000]
#guard ((corporate26.run [] { id := "cu26", entity := .company, household := default, company := { profit := 1000000, flags := ["copperCathodeProducts"] } } []).map (·.due)) == [200000]
#guard ((corporate.run [] { id := "nte25", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "nonTraditionalExports")])], company := { profit := 1000000 } } []).map (·.due)) == [200000]
#guard ((corporate26.run [] { id := "nte_ag26", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.arr #[Lean.Json.str "agriculture", Lean.Json.str "nonTraditionalExports"])])], company := { profit := 1000000 } } []).map (·.due)) == [100000]
#guard ((corporate.run [] { id := "ppp25_y1", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("pppProfitYear", Lean.Json.num 1)])], company := { profit := 1000000, flags := ["pppSpv"] } } []).map (·.due)) == [150000]
#guard ((corporate26.run [] { id := "ppp26_y5", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("pppProfitYear", Lean.Json.num 5)])], company := { profit := 1000000, flags := ["pppSpv"] } } []).map (·.due)) == [150000]
#guard ((corporate26.run [] { id := "ppp26_y6", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("pppProfitYear", Lean.Json.num 6)])], company := { profit := 1000000, flags := ["pppSpv"] } } []).map (·.due)) == [300000]
#guard ((corporate26.run [] { id := "ppp26_noyr", entity := .company, household := default, company := { profit := 1000000, flags := ["pppSpv"] } } []).map (·.due)) == [300000]
#guard ((corporate.run [] { id := "rail25_no17", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("pppOperationYear", Lean.Json.num 3)])], company := { profit := 1000000, interestExpense := 1000000, ebitda := 1500000, flags := ["railwayPppSpv"] } } []).map (·.due)) == [465000]
#guard ((corporate26.run [] { id := "rail26_y5", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("pppOperationYear", Lean.Json.num 5)])], company := { profit := 1000000, flags := ["railwayPppSpv"] } } []).map (·.due)) == [0]
#guard ((corporate26.run [] { id := "rail26_y10_ilr", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("pppOperationYear", Lean.Json.num 10)])], company := { profit := 1000000, interestExpense := 1200000, ebitda := 1500000, flags := ["railwayPppSpv"] } } []).map (·.due)) == [115000]
#guard ((corporate26.run [] { id := "rail26_y10_loss", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("pppOperationYear", Lean.Json.num 10)])], company := { profit := 1000000, lossesForward := 1000000, flags := ["railwayPppSpv"] } } []).map (·.due)) == [30000]
#guard ((corporate26.run [] { id := "rail26_y20", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("pppOperationYear", Lean.Json.num 20)])], company := { profit := 1000000, flags := ["railwayPppSpv"] } } []).map (·.due)) == [120000]
#guard ((corporate26.run [] { id := "rail26_y26", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("pppOperationYear", Lean.Json.num 26)])], company := { profit := 1000000, flags := ["railwayPppSpv"] } } []).map (·.due)) == [300000]
-- ITA Cap. 323 s. 64A (2A) (b) & Ninth Schedule Part IV: Artisanal & Small-Scale Mining Presumptive Tax (4 % of turnover less mineral royalty paid; <= K800k in 2025, <= K5M in 2026)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporate.run [] { id := "asm25_in", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "artisanalMining"), ("mineralRoyaltyPaid", Lean.Json.num 50000)])], company := { profit := 200000, turnover := 800000 } } []).map (·.due)) == [30000]
#guard ((corporate.run [] { id := "asm25_hi", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "artisanalMining"), ("turnoverRegime", Lean.Json.bool true)])], company := { profit := 1000000, turnover := 800001 } } []).map (·.due)) == [300000]
#guard ((corporate26.run [] { id := "asm26_in", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "smallScaleMining"), ("mineralRoyaltyPaid", Lean.Json.num 200000)])], company := { profit := 1000000, turnover := 5000000 } } []).map (·.due)) == [192000]
#guard ((corporate26.run [] { id := "asm26_hi", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "smallScaleMining"), ("turnoverRegime", Lean.Json.bool true)])], company := { profit := 1000000, turnover := 5000001 } } []).map (·.due)) == [300000]
#guard ((corporate26.run [] { id := "asm26_no_to", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "artisanalMining")])], company := { profit := 1000000, turnover := 0 } } []).map (·.due)) == [300000]
-- ITA Cap. 323 Charging Schedule para 5 (e) & Second Schedule Part III para 6B: Corporate & statutory-body Rental Income Tax (2025 & 2026)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporate.run [] { id := "corent25_ex", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("rentalIncome", Lean.Json.num 12000)])], company := { profit := 0 } } []).map (·.due)) == [0, 0]
#guard ((corporate.run [] { id := "corent25_1m", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("rentalIncome", Lean.Json.num 1000000)])], company := { profit := 0 } } []).map (·.due)) == [0, 63520]
#guard ((corporate26.run [] { id := "corent26_ex", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("rentalIncome", Lean.Json.num 30000)])], company := { profit := 0 } } []).map (·.due)) == [0, 0]
#guard ((corporate26.run [] { id := "corent26_1m", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("rentalIncome", Lean.Json.num 1000000)])], company := { profit := 0 } } []).map (·.due)) == [0, 62800]
#guard ((corporate26.run [] { id := "corent26_mix", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("rentalIncome", Lean.Json.num 800000)])], company := { profit := 500000 } } []).map (·.due)) == [150000, 30800]
#guard ((corporate26.run [] { id := "corent26_for", entity := .company, household := default, raw := Lean.Json.mkObj [("incomes", Lean.Json.arr #[Lean.Json.mkObj [("kind", Lean.Json.str "rent"), ("amount", Lean.Json.num 1000000), ("foreign", Lean.Json.bool true)]])], company := { profit := 0 } } []).map (·.due)) == [0]
#guard ((corporate.run [] { id := "sb_rent25", entity := .company, household := default, raw := Lean.Json.mkObj [("entityKind", Lean.Json.str "statutoryBody"), ("company", Lean.Json.mkObj [("rentalIncome", Lean.Json.num 1000000)])], company := { profit := 2000000 } } []).map (·.due)) == [0, 63520]
#guard ((corporate26.run [] { id := "sb_rent26", entity := .company, household := default, raw := Lean.Json.mkObj [("entityKind", Lean.Json.str "statutoryBody"), ("company", Lean.Json.mkObj [("rentalIncome", Lean.Json.num 1000000)])], company := { profit := 2000000 } } []).map (·.due)) == [0, 62800]
#guard ((corporate26.run [] { id := "reit_rent26", entity := .company, household := default, raw := Lean.Json.mkObj [("entityKind", Lean.Json.str "reit"), ("company", Lean.Json.mkObj [("rentalIncome", Lean.Json.num 1000000)])], company := { profit := 2000000 } } []).map (·.due)) == [0]
#guard ((corporate26.run [] { id := "la_rent26", entity := .company, household := default, raw := Lean.Json.mkObj [("entityKind", Lean.Json.str "localAuthority"), ("company", Lean.Json.mkObj [("rentalIncome", Lean.Json.num 1000000)])], company := { profit := 2000000 } } []).map (·.due)) == [0]
-- ITA Cap. 323 s. 43D (1)-(2): Corporate deduction for employing persons with disabilities (2025: K2 000; 2026: K2 500 per employee)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporate.run [] { id := "dis25", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("disabledEmployees", Lean.Json.num 10)])], company := { profit := 1000000 } } []).map (·.due)) == [294000]
#guard ((corporate26.run [] { id := "dis26", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("disabledEmployees", Lean.Json.num 10)])], company := { profit := 1000000 } } []).map (·.due)) == [292500]
#guard ((corporate26.run [] { id := "dis26_tot", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("turnoverRegime", Lean.Json.bool true), ("disabledEmployees", Lean.Json.num 10)])], company := { profit := 100000, turnover := 1000000 } } []).map (·.due)) == [48500]
-- ITA Cap. 323 s. 81C (1), (1A) & Charging Schedule para 6 (2): Advance Income Tax 15 % without TCC (2025 Act 22/2024 ss. 10, 15 (b); 2026 Act 17/2025 s. 11)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporate.run [] { id := "ait25_tcc", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("commercialExportValue", Lean.Json.num 100000), ("foreignRemittance", Lean.Json.num 100000), ("remittanceUsd", Lean.Json.num 4000), ("throughCommercialBank", Lean.Json.bool true)])], company := { profit := 0 } } []).map (·.due)) == [0]
#guard ((corporate.run [] { id := "ait25_exp", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("hasTaxClearanceCertificate", Lean.Json.bool false), ("commercialExportValue", Lean.Json.num 200000)])], company := { profit := 0 } } []).map (·.due)) == [0, 30000]
#guard ((corporate.run [] { id := "ait25_imp", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("noTaxClearanceCertificate", Lean.Json.bool true), ("commercialImportValue", Lean.Json.num 400000)])], company := { profit := 0 } } []).map (·.due)) == [0, 60000]
#guard ((corporate.run [] { id := "ait25_bank", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("hasTaxClearanceCertificate", Lean.Json.bool false), ("foreignRemittance", Lean.Json.num 100000), ("remittanceUsd", Lean.Json.num 3500), ("remittanceChannel", Lean.Json.str "commercialBank")])], company := { profit := 0 } } []).map (·.due)) == [0, 15000]
#guard ((corporate.run [] { id := "ait25_le2k", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("hasTaxClearanceCertificate", Lean.Json.bool false), ("foreignRemittance", Lean.Json.num 50000), ("remittanceUsd", Lean.Json.num 2000), ("remittanceChannel", Lean.Json.str "commercialBank")])], company := { profit := 0 } } []).map (·.due)) == [0]
#guard ((corporate.run [] { id := "ait25_nonbank", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("hasTaxClearanceCertificate", Lean.Json.bool false), ("foreignRemittance", Lean.Json.num 100000), ("remittanceUsd", Lean.Json.num 3500), ("remittanceChannel", Lean.Json.str "nonBank")])], company := { profit := 0 } } []).map (·.due)) == [0]
#guard ((corporate26.run [] { id := "ait26_nonbank", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("hasTaxClearanceCertificate", Lean.Json.bool false), ("foreignRemittance", Lean.Json.num 100000), ("remittanceUsd", Lean.Json.num 3500), ("remittanceChannel", Lean.Json.str "nonBank")])], company := { profit := 0 } } []).map (·.due)) == [0, 15000]
#guard ((corporate26.run [] { id := "ait26_fx", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("hasTaxClearanceCertificate", Lean.Json.bool false), ("foreignRemittance", Lean.Json.num 60000), ("fxRateZmwPerUsd", Lean.Json.num 25)])], company := { profit := 0 } } []).map (·.due)) == [0, 9000]
#guard ((corporate26.run [] { id := "ait26_fx_le", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("hasTaxClearanceCertificate", Lean.Json.bool false), ("foreignRemittance", Lean.Json.num 50000), ("fxRateZmwPerUsd", Lean.Json.num 25)])], company := { profit := 0 } } []).map (·.due)) == [0]
#guard ((corporate26.run [] { id := "ait26_exempt", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("hasTaxClearanceCertificate", Lean.Json.bool false), ("aitExempt", Lean.Json.bool true), ("foreignRemittance", Lean.Json.num 100000), ("remittanceUsd", Lean.Json.num 3500)])], company := { profit := 0 } } []).map (·.due)) == [0]

def corporateNotes (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  ["sector & special CIT rates (2025 & 2026): ZDA-approved corn starch MFEZ/industrial-park agro-processing 0 % CIT & 0 % dividend WHT for 2023-2032 (Charging Schedule para 5 (j) (i) & para 6 (1) (f), Act 24/2022 s. 13 (d)-(e), via cornStarchMfez), agriculture / non-traditional agro-exports 10 % (para 5 (b)-(c)), copper-cathode product manufacture 20 % (para 5 (f)), non-traditional exports 20 % (para 5 (c)), gemstone value addition through lapidary/jewellery 25 % (para 5 (k), Act 24/2022 s. 13 (d) (ii)), general PPP SPV 15 % for first 5 profitable years (para 5 (l), company.pppProfitYear 1-5), 2026 railway PPP SPV 0 %/10 %/12 %/30 % by company.pppOperationYear (para 5 (m), Act 17/2025 s. 17 (b)), and telecom 35 % (para 3 (1) (c), Act 24/2022 s. 13 (c) (i)) modelled via company.sector / company.flags; other ZDA MFEZ/industrial-park holidays not modelled; small-business Turnover Tax (ITA s. 64A (2) & Ninth Schedule Part II: 0 % to K12 000 in 2025 / K30 000 in 2026, 5 % up to K5 000 000) modelled when company.turnoverRegime = true (mining and consultancy/profession excluded via company.sector / businessActivity); Artisanal and Small-Scale Mining Presumptive Tax (ITA s. 64A (2A) (b) & Ninth Schedule Part IV, Act 24/2022 & Act 17/2025 s. 7 (c): 4 % of gross turnover less mineralRoyaltyPaid up to K800 000 in 2025 / K5 000 000 in 2026) modelled for artisanalMining / smallScaleMining",
   "Income Tax (Amendment) Act No. 10 of 2025 (published 19 Aug 2025) adds s. 14A, a minimum alternative tax of 1 % of turnover (Charging Schedule para 8) credited against income tax for five years; not modelled (regulations under s. 14A (6), application to the 2025 charge year not established)",
   "30 % tax EBITDA interest limitation (ITA Cap. 323 s. 29 (1) (a), Act 17/2018 s. 2, Act 43/2021 s. 5, Act 17/2025 s. 3): bank, insurer, and pension scheme exclusions (s. 29 (6)) modelled via company.sector (2025 & 2026), 2026 railway PPP SPV 70 % cap (s. 29 (1C)) modelled via railwayPppSpv, and disallowed-interest carry-forward (s. 29 (4) & (4A): 2025 5-yr general / 10-yr mining & electricity vs 2026 unlimited within EBITDA headroom) modelled via company.disallowedInterestForward; non-bank BFSA institutions not modelled",
   "50 % loss carry-forward cap (ITA Cap. 323 s. 30 (1)-(2), Act 22/2024 s. 3; 2026 railway PPP SPV 70 % cap s. 30 (1A) modelled via railwayPppSpv) & carry-forward time-limits (s. 30 (3) (b) 5-yr general, s. 30 (3) (a) Acts 6/2015 s. 4 and 19/2015 s. 4 10-yr mining/electricity generation, 2026 s. 30 (3A) Act 17/2025 s. 4 (c) 12-yr railway PPP SPV) modelled via company.lossAgeYears; lossesForward must be eligible same-source tax losses, with source apportionment supplied in inputs",
   "exempt organisations (ITA Cap. 323 s. 15 & Second Schedule Part III para 5 (1) (a), (c), (d), (e), (f), (h), (j), (k), (l)-(o), para 5 (4), para 6 (1)-(2) & para 6B; Acts 1/2009, 17/2018, 43/2021, 24/2022, 22/2024, 17/2025): localAuthority, tradeUnion, non-profit agricultural/mining/commercial society (para 5 (1) (d)), non-distributing social/recreation club (para 5 (1) (e)), approvedFund/medicalAidSociety, approved employees' savings scheme (para 5 (1) (h)), politicalParty, statutoryBody (with para 6B rental income carve-out), SEC-approved income REIT, approved pension scheme (para 5 (1) (n)/(o)), approved PBO/charity (unrelatedBusiness/commercialBusiness taxable under para 6 (2)), collective investment scheme / private fund (2025 distributedBp, 2026 privateFund fully exempt), and non-resident reciprocal shipping/air transport (para 5 (4)) modelled for 2025 & 2026; co-operative society per-member gross-income threshold (para 5 (3)) and Ministerial development orders (para 5 (5)) not separately modelled",
   "corporate & statutory-body Rental Income Tax (ITA Cap. 323 Charging Schedule para 5 (e) & Second Schedule Part III para 6B; Act 43/2021 s. 11 (b), Act 22/2024 s. 15 (a) (ii) [2025: 0 % <= K12 000, 4 % to K800 000, 16 % above], Act 17/2025 s. 17 (a) [2026: 0 % <= K30 000]) modelled on domestic company.rentalIncome & incomes[] rent; ordinary CIT deductions modelled for 2025 & 2026: s. 43D disability employment (K2 000 / K2 500 per full-time employee, Act 17/2025 s. 5), s. 43E SDL (Act 22/2024 s. 5), s. 43B mineral royalty payable and paid (Act 43/2021 s. 6), and s. 37 (1)-(3) employer approved-fund contributions (Act 16/2017 s. 5 & Act 22/2024 s. 4; 20 % emoluments cap modelled in aggregate against company.taxableEmoluments / payroll, per-employee split not modelled), and s. 34B (1)-(3) 2 % Local Content Allowance on locally grown prescribed agricultural products (Act 20/2020 & S.I. 120/2020; cassava/pineapple/mango/tomatoes/sorghum/millet, max 3 yrs; proposed 2026 extension to milk & raw hides/skins not wired pending gazetted S.I.)",
   "ordinary foreign tax credit for resident companies (ITA Cap. 323 ss. 75 (2) & 76 (1), (3), held owners/ZM/law/zm_ita_cap323.pdf): modelled on foreign-source dividends/interest (company.foreignDividendsReceived / company.foreignInterestReceived + company.foreignTaxPaid, or foreign incomes[] with withheld > 0) for 2025 & 2026, capped at foreignInc * (CIT + s. 81 domDivWht) / (assessable + s. 63 (1) (i) domDivs) and non-refundable",
   "Advance Income Tax without Tax Clearance Certificate (ITA Cap. 323 s. 81C (1), (1A) & Charging Schedule para 6 (2); Act No. 22 of 2024 ss. 10, 15 (b) [2025] & Act No. 17 of 2025 s. 11 [2026]): 15 % on commercial import/export duty value and on remittances > USD 2 000 or Kwacha equivalent (2025 commercial banks only; 2026 all channels/platforms) modelled when hasTaxClearanceCertificate = false / noTaxClearanceCertificate = true (s. 81C (3) exemption via aitExempt = true)",
   "royalties (para 7 (v)) and management/consultancy fees (para 7 (iv)) to non-residents 20 % final (Act No. 10 of 2012 p. 7, A); non-resident contractors 20 % (para 6 (1) (b) (ii), Act 17/2018)"]

-- ITA Cap. 323 s. 29 (4) & (4A) disallowed interest carry-forward (2025 5yr/10yr vs 2026 unlimited, Act 43/2021 s. 5 & Act 17/2025 s. 3 (b))
-- 2025 ordinary company: EBITDA = 1,000,000 -> 30% cap = 300,000; current interest = 100,000 -> headroom = 200,000; cf = 250,000 (age 4 <= 5) -> ded = 200,000 -> profit 900,000 - 200,000 = 700,000 -> CIT 210,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporate.run [] { id := "cf25_ok", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("disallowedInterestForward", Lean.Json.num 250000), ("disallowedInterestAgeYears", Lean.Json.num 4)])], company := { profit := 900000, interestExpense := 100000, ebitda := 1000000 } } []).map (·.due)) == [210000]
-- 2025 ordinary company: age 6 > 5 -> expired -> ded = 0 -> CIT 30% of 900,000 = 270,000
#guard ((corporate.run [] { id := "cf25_exp", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("disallowedInterestForward", Lean.Json.num 250000), ("disallowedInterestAgeYears", Lean.Json.num 6)])], company := { profit := 900000, interestExpense := 100000, ebitda := 1000000 } } []).map (·.due)) == [270000]
-- 2025 mining company: age 8 <= 10 -> allowed (10-year exception under Act 43/2021 s. 5 (a)) -> ded = 200,000 -> CIT 210,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporate.run [] { id := "cf25_mine8", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "mining"), ("disallowedInterestForward", Lean.Json.num 250000), ("disallowedInterestAgeYears", Lean.Json.num 8)])], company := { profit := 900000, interestExpense := 100000, ebitda := 1000000 } } []).map (·.due)) == [210000]
-- 2025 mining company: age 11 > 10 -> expired -> CIT 270,000
#guard ((corporate.run [] { id := "cf25_mine11", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "mining"), ("disallowedInterestForward", Lean.Json.num 250000), ("disallowedInterestAgeYears", Lean.Json.num 11)])], company := { profit := 900000, interestExpense := 100000, ebitda := 1000000 } } []).map (·.due)) == [270000]
-- 2026 ordinary company: age 12 -> STILL allowed (time limit removed by Act 17/2025 s. 3 (b)) -> ded = 200,000 -> CIT 210,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporate26.run [] { id := "cf26_unlim", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("disallowedInterestForward", Lean.Json.num 250000), ("disallowedInterestAgeYears", Lean.Json.num 12)])], company := { profit := 900000, interestExpense := 100000, ebitda := 1000000 } } []).map (·.due)) == [210000]
-- 2026 company when current interest already exceeds 30% EBITDA cap (400,000 > 300,000): headroom = 0, current disallowed = 100,000 -> taxable 1,000,000 -> CIT 300,000
#guard ((corporate26.run [] { id := "cf26_nocap", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("disallowedInterestForward", Lean.Json.num 250000), ("disallowedInterestAgeYears", Lean.Json.num 2)])], company := { profit := 900000, interestExpense := 400000, ebitda := 1000000 } } []).map (·.due)) == [300000]
-- 2026 company with implicit EBITDA (ebitda = 0 -> profit 900,000 + interest 100,000 = 1,000,000): preserves ebitdaBase = 1,000,000 -> ded = 200,000 -> CIT 210,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporate26.run [] { id := "cf26_impebitda", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("interestCarryForward", Lean.Json.num 200000)])], company := { profit := 900000, interestExpense := 100000, ebitda := 0 } } []).map (·.due)) == [210000]

-- ITA Cap. 323 Charging Schedule para 5 (j)-(k) & para 6 (1) (f) (Act No. 24 of 2022 s. 13 (d)-(e), 2025 & 2026)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporate.run [] { id := "gem25", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "gemstoneValueAddition")])], company := { profit := 1000000 } } []).map (·.due)) == [250000]
#guard ((corporate26.run [] { id := "gem26", entity := .company, household := default, company := { profit := 1000000, flags := ["lapidary"] } } []).map (·.due)) == [250000]
#guard ((corporate.run [] { id := "cs25", entity := .company, household := default, company := { profit := 1000000, flags := ["cornStarchMfez"], paymentsAbroad := [{ kind := .dividend, amount := 500000 }, { kind := .interest, amount := 100000 }] } } []).map (·.due)) == [0, 0, 20000]
#guard ((corporate26.run [] { id := "cs26", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "cornStarchIndustrialPark")])], company := { profit := 1000000, paymentsAbroad := [{ kind := .dividend, amount := 500000 }] } } []).map (·.due)) == [0, 0]
-- ITA Cap. 323 s. 30 (2) proviso (i)-(ii) (Cap. 323 & Act 1/2009 s. 4 (b)) & 2026 s. 30 (3A) (Act 17/2025 s. 4 (c)): loss carry-forward time-limits
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporate.run [] { id := "loss25_ok", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("lossAgeYears", Lean.Json.num 5)])], company := { profit := 1000000, lossesForward := 1000000 } } []).map (·.due)) == [150000]
#guard ((corporate.run [] { id := "loss25_exp", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("lossAgeYears", Lean.Json.num 6)])], company := { profit := 1000000, lossesForward := 1000000 } } []).map (·.due)) == [300000]
#guard ((corporate26.run [] { id := "loss26_pwr10", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "hydroPower"), ("lossAgeYears", Lean.Json.num 10)])], company := { profit := 1000000, lossesForward := 1000000 } } []).map (·.due)) == [150000]
#guard ((corporate26.run [] { id := "loss26_pwr11", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "hydroPower"), ("lossAgeYears", Lean.Json.num 11)])], company := { profit := 1000000, lossesForward := 1000000 } } []).map (·.due)) == [300000]
#guard ((corporate26.run [] { id := "loss26_rail12", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("pppOperationYear", Lean.Json.num 10), ("lossAgeYears", Lean.Json.num 12)])], company := { profit := 1000000, lossesForward := 1000000, flags := ["railwayPppSpv"] } } []).map (·.due)) == [30000]
#guard ((corporate26.run [] { id := "loss26_rail13", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("pppOperationYear", Lean.Json.num 10), ("lossAgeYears", Lean.Json.num 13)])], company := { profit := 1000000, lossesForward := 1000000, flags := ["railwayPppSpv"] } } []).map (·.due)) == [100000]
#guard ((corporate.run [] { id := "loss25_rail10_exp", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("lossAgeYears", Lean.Json.num 10)])], company := { profit := 1000000, lossesForward := 1000000, flags := ["railwayPppSpv"] } } []).map (·.due)) == [300000]

-- Fix 69 guards: ITA Cap. 323 Second Schedule Part III para 5 (4) non-resident shipping/air transport reciprocal exemption & s. 43E SDL deduction (2025 & 2026)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporate.run [] { id := "shp25_ex", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("taxResident", Lean.Json.bool false), ("sector", Lean.Json.str "shipping"), ("reciprocalExemption", Lean.Json.bool true)])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [0]
#guard ((corporate26.run [] { id := "shp26_ex", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("taxResident", Lean.Json.bool false), ("sector", Lean.Json.str "airTransport"), ("reciprocalExemption", Lean.Json.bool true)])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [0]
#guard ((corporate.run [] { id := "shp25_norec", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("taxResident", Lean.Json.bool false), ("sector", Lean.Json.str "shipping")])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [300000]
#guard ((corporate.run [] { id := "shp25_res", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("taxResident", Lean.Json.bool true), ("sector", Lean.Json.str "shipping"), ("reciprocalExemption", Lean.Json.bool true)])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [300000]
#guard ((corporate.run [] { id := "sdl25_1", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("skillsDevelopmentLevy", Lean.Json.num 100000)])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [270000]
#guard ((corporate26.run [] { id := "sdl26_1", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("skillsDevelopmentLevy", Lean.Json.num 100000)])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [270000]
#guard ((corporate.run [] { id := "sdl25_small", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("skillsDevelopmentLevy", Lean.Json.num 100000)])], company := { profit := 200000, turnover := 500000 } } []).map (·.due)) == [60000]

-- Fix 71 guards: ITA Cap. 323 s. 43B mineral royalty deduction (Act 43/2021 s. 6) & s. 37 (1)-(3) employer approved-fund contribution deduction (Act 16/2017 s. 5 & Act 22/2024 s. 4), 2025 & 2026
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporate.run [] { id := "mr25_1", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "mining"), ("mineralRoyaltyPaid", Lean.Json.num 200000)])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [240000]
#guard ((corporate26.run [] { id := "mr26_1", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "mining"), ("mineralRoyalty", Lean.Json.num 250000)])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [225000]
#guard ((corporate.run [] { id := "mr25_cap", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("mineralRoyaltyPaid", Lean.Json.num 250000)])], company := { profit := 100000, turnover := 10000000 } } []).map (·.due)) == [0]
#guard ((corporate.run [] { id := "af25_ok", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("approvedFundContributions", Lean.Json.num 80000)])], company := { profit := 1000000, payroll := 500000, turnover := 10000000 } } []).map (·.due)) == [276000]
#guard ((corporate26.run [] { id := "af26_cap", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("employerPensionContributions", Lean.Json.num 150000)])], company := { profit := 1000000, payroll := 500000, turnover := 10000000 } } []).map (·.due)) == [270000]
#guard ((corporate.run [] { id := "af25_noemol", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("approvedFundContributions", Lean.Json.num 80000)])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [300000]
#guard ((corporate26.run [] { id := "af26_lump", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("approvedFundContributions", Lean.Json.num 80000), ("approvedFundSpecialLumpSum", Lean.Json.bool true)])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [276000]
#guard ((corporate.run [] { id := "af25_arr", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("approvedFundContributions", Lean.Json.num 80000), ("approvedFundArrears", Lean.Json.bool true)])], company := { profit := 1000000, payroll := 500000, turnover := 10000000 } } []).map (·.due)) == [300000]

-- Fix 79 guards: MFEZ/industrial-park export holiday (para 5 (i) & para 6 (1) (e)), cotton incentives (para 5 (m)-(n)/(n)-(o)), rural enterprise 1/5 reduction (para 5 (a)), & s. 82A branch profits / commodity royalty / income REIT WHT (2025 & 2026)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporate.run [] { id := "mfez25_y1", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "mfezExport"), ("mfezYear", Lean.Json.num 1)])], company := { profit := 1000000, paymentsAbroad := [{ kind := .dividend, amount := 500000 }, { kind := .interest, amount := 100000 }] } } []).map (·.due)) == [0, 0, 20000]
#guard ((corporate26.run [] { id := "mfez26_y11", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "mfezExport"), ("mfezYear", Lean.Json.num 11)])], company := { profit := 1000000, paymentsAbroad := [{ kind := .dividend, amount := 500000 }] } } []).map (·.due)) == [150000, 100000]
#guard ((corporate.run [] { id := "mfez25_y14", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "industrialParkExport"), ("mfezYear", Lean.Json.num 14)])], company := { profit := 1000000 } } []).map (·.due)) == [225000]
#guard ((corporate26.run [] { id := "mfez26_y16", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "mfezExport"), ("mfezYear", Lean.Json.num 16)])], company := { profit := 1000000 } } []).map (·.due)) == [300000]
#guard ((corporate.run [] { id := "cot25_seed5", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "cottonSeed"), ("businessYear", Lean.Json.num 5)])], company := { profit := 1000000 } } []).map (·.due)) == [0]
#guard ((corporate26.run [] { id := "cot26_gin6", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "cottonGinning"), ("businessYear", Lean.Json.num 6)])], company := { profit := 1000000 } } []).map (·.due)) == [300000]
#guard ((corporate26.run [] { id := "cot26_spin10", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "cottonSpinning"), ("businessYear", Lean.Json.num 10)])], company := { profit := 1000000 } } []).map (·.due)) == [0]
#guard ((corporate.run [] { id := "cot25_weav11", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "threadWeaving"), ("businessYear", Lean.Json.num 11)])], company := { profit := 1000000 } } []).map (·.due)) == [300000]
#guard ((corporate.run [] { id := "rur25_y3", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("ruralEnterprise", Lean.Json.bool true), ("businessYear", Lean.Json.num 3)])], company := { profit := 1000000 } } []).map (·.due)) == [240000]
#guard ((corporate26.run [] { id := "rur26_y6", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("ruralEnterprise", Lean.Json.bool true), ("businessYear", Lean.Json.num 6)])], company := { profit := 1000000 } } []).map (·.due)) == [300000]
#guard ((corporate26.run [] { id := "rur26_mine", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "mining"), ("ruralEnterprise", Lean.Json.bool true), ("businessYear", Lean.Json.num 2)])], company := { profit := 1000000 } } []).map (·.due)) == [300000]
#guard ((corporate.run [] { id := "bp25_wht", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("repatriatedBranchProfits", Lean.Json.num 500000)])], company := { profit := 1000000 } } []).map (·.due)) == [300000, 100000]
#guard ((corporate26.run [] { id := "cr26_wht", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("commodityRoyaltyPaid", Lean.Json.num 400000)])], company := { profit := 1000000 } } []).map (·.due)) == [300000, 60000]
#guard ((corporate26.run [] { id := "reit26_wht", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("reitGrossRent", Lean.Json.num 1000000)])], company := { profit := 1000000, flags := ["incomeReit"] } } []).map (·.due)) == [0, 112500]
-- Mining operations 0 % dividend WHT (Charging Schedule para 6 (1) (c), Act 1/2009 s. 17 (e); 2025 & 2026; mineralProcessing excluded)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporate.run [] { id := "min_div25", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "mining")])], company := { profit := 1000000, paymentsAbroad := [{ kind := .dividend, amount := 500000 }, { kind := .interest, amount := 500000 }] } } []).map (·.due)) == [300000, 0, 100000]
#guard ((corporate26.run [] { id := "min_div26", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "mining")])], company := { profit := 1000000, paymentsAbroad := [{ kind := .dividend, amount := 500000 }] } } []).map (·.due)) == [300000, 0]
#guard ((corporate26.run [] { id := "mp_div26", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "mineralProcessing")])], company := { profit := 1000000, paymentsAbroad := [{ kind := .dividend, amount := 500000 }] } } []).map (·.due)) == [300000, 100000]
-- Listed green bond (>= 3 yr maturity) 0 % s. 82A interest WHT (Charging Schedule para 7 (xi)/(xii), Act 24/2022 s. 13 (f) (iii) & Act 10/2025 s. 4 (a) (iii); 2025 & 2026)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporate.run [] { id := "gb25_ok", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("paymentsAbroad", Lean.Json.arr #[Lean.Json.mkObj [("kind", Lean.Json.str "interest"), ("amount", Lean.Json.num 500000), ("greenBond", Lean.Json.bool true), ("listed", Lean.Json.bool true), ("maturityYears", Lean.Json.num 3)]])])], company := { profit := 1000000, paymentsAbroad := [{ kind := .interest, amount := 500000 }] } } []).map (·.due)) == [300000, 0]
#guard ((corporate26.run [] { id := "gb26_ok", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("paymentsAbroad", Lean.Json.arr #[Lean.Json.mkObj [("kind", Lean.Json.str "interest"), ("amount", Lean.Json.num 500000), ("instrument", Lean.Json.str "greenBond"), ("listedOnZambianExchange", Lean.Json.bool true), ("maturityYears", Lean.Json.num 5)]])])], company := { profit := 1000000, paymentsAbroad := [{ kind := .interest, amount := 500000 }] } } []).map (·.due)) == [300000, 0]
#guard ((corporate26.run [] { id := "gb26_short", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("paymentsAbroad", Lean.Json.arr #[Lean.Json.mkObj [("kind", Lean.Json.str "interest"), ("amount", Lean.Json.num 500000), ("greenBond", Lean.Json.bool true), ("listed", Lean.Json.bool true), ("maturityYears", Lean.Json.num 2)]])])], company := { profit := 1000000, paymentsAbroad := [{ kind := .interest, amount := 500000 }] } } []).map (·.due)) == [300000, 100000]
#guard ((corporate26.run [] { id := "gb26_unlisted", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("paymentsAbroad", Lean.Json.arr #[Lean.Json.mkObj [("kind", Lean.Json.str "interest"), ("amount", Lean.Json.num 500000), ("greenBond", Lean.Json.bool true), ("listed", Lean.Json.bool false), ("maturityYears", Lean.Json.num 5)]])])], company := { profit := 1000000, paymentsAbroad := [{ kind := .interest, amount := 500000 }] } } []).map (·.due)) == [300000, 100000]

-- ITA Cap. 323 s. 15 & Second Schedule Part III para 5 (1) (d), (e), (h) & (n)/(o) exempt organisations (2025 & 2026)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporate.run [] { id := "ex5d", entity := .company, household := default, company := { profit := 500000, flags := ["agriculturalSociety"] } } []).map (·.due)) == [0]
#guard ((corporate26.run [] { id := "ex5d26", entity := .company, household := default, company := { profit := 500000, flags := ["commercialSociety", "privatePecuniaryGain"] } } []).map (·.due)) == [150000]
#guard ((corporate.run [] { id := "ex5e", entity := .company, household := default, company := { profit := 500000, flags := ["recreationClub"] } } []).map (·.due)) == [0]
#guard ((corporate26.run [] { id := "ex5e_dist", entity := .company, household := default, company := { profit := 500000, flags := ["recreationClub", "distributesToMembers"] } } []).map (·.due)) == [150000]
#guard ((corporate.run [] { id := "ex5h", entity := .company, household := default, company := { profit := 500000, flags := ["employeesSavingsScheme"] } } []).map (·.due)) == [0]
#guard ((corporate.run [] { id := "ex5n25", entity := .company, household := default, company := { profit := 500000, flags := ["approvedPensionScheme"] } } []).map (·.due)) == [0]
#guard ((corporate26.run [] { id := "ex5o26", entity := .company, household := default, company := { profit := 500000, flags := ["approvedPensionScheme"] } } []).map (·.due)) == [0]

-- ITA Cap. 323 s. 34B (1)-(3) & S.I. No. 120 of 2020 reg. 2: 2 % Local Content Allowance (2025 & 2026)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporate.run [] { id := "lc25_ok", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "agroProcessing"), ("localContentExpenditure", Lean.Json.num 500000), ("localContentProduct", Lean.Json.str "cassava")])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [297000]
#guard ((corporate26.run [] { id := "lc26_y3", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "manufacturing"), ("localContentExpenditure", Lean.Json.num 1000000), ("localContentProduct", Lean.Json.str "sorghum"), ("localContentClaimYear", Lean.Json.num 3)])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [294000]
#guard ((corporate.run [] { id := "lc25_y4", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "agroProcessing"), ("localContentExpenditure", Lean.Json.num 1000000), ("localContentProduct", Lean.Json.str "mango"), ("localContentClaimYear", Lean.Json.num 4)])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [300000]
#guard ((corporate26.run [] { id := "lc26_maize", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "agroProcessing"), ("localContentExpenditure", Lean.Json.num 1000000), ("localContentProduct", Lean.Json.str "maize")])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [300000]
#guard ((corporate26.run [] { id := "lc26_milk_unwired", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "agroProcessing"), ("localContentExpenditure", Lean.Json.num 1000000), ("localContentProduct", Lean.Json.str "milk")])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [300000]
#guard ((corporate.run [] { id := "lc25_imp", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "manufacturing"), ("localContentExpenditure", Lean.Json.num 1000000), ("localContentProduct", Lean.Json.str "pineapples"), ("grownInZambia", Lean.Json.bool false)])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [300000]
#guard ((corporate26.run [] { id := "lc26_cap", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "manufacturing"), ("localContentExpenditure", Lean.Json.num 1000000), ("localContentProduct", Lean.Json.str "tomatoes"), ("localContentCapitalExpenditure", Lean.Json.bool true)])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [300000]
#guard ((corporate.run [] { id := "lc25_ret", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "retail"), ("localContentExpenditure", Lean.Json.num 1000000), ("localContentProduct", Lean.Json.str "millet")])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [300000]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporate.run [] { id := "da2025_current", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "agriculture"), ("developmentCrop", Lean.Json.str "tea"), ("developmentExpenditure", Lean.Json.num 200000), ("developmentAllowanceForward", Lean.Json.num 0), ("firstTimeGrower", Lean.Json.bool false), ("firstProductionYear", Lean.Json.bool false), ("developmentAllowanceYears", Lean.Json.num 0)])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [98000]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporate.run [] { id := "da2025_zra_example", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "agriculture"), ("developmentCrop", Lean.Json.str "orange"), ("developmentExpenditure", Lean.Json.num 35000), ("developmentAllowanceForward", Lean.Json.num 18500), ("firstTimeGrower", Lean.Json.bool true), ("firstProductionYear", Lean.Json.bool true), ("developmentAllowanceYears", Lean.Json.num 5)])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [97800]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporate.run [] { id := "da2025_six_years", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "agriculture"), ("developmentCrop", Lean.Json.str "orange"), ("developmentExpenditure", Lean.Json.num 35000), ("developmentAllowanceForward", Lean.Json.num 18500), ("firstTimeGrower", Lean.Json.bool true), ("firstProductionYear", Lean.Json.bool true), ("developmentAllowanceYears", Lean.Json.num 6)])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [99650]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporate.run [] { id := "da2025_not_first", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "agriculture"), ("developmentCrop", Lean.Json.str "orange"), ("developmentExpenditure", Lean.Json.num 35000), ("developmentAllowanceForward", Lean.Json.num 18500), ("firstTimeGrower", Lean.Json.bool false), ("firstProductionYear", Lean.Json.bool true), ("developmentAllowanceYears", Lean.Json.num 5)])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [99650]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporate.run [] { id := "da2025_later_production", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "agriculture"), ("developmentCrop", Lean.Json.str "orange"), ("developmentExpenditure", Lean.Json.num 35000), ("developmentAllowanceForward", Lean.Json.num 18500), ("firstTimeGrower", Lean.Json.bool true), ("firstProductionYear", Lean.Json.bool false), ("developmentAllowanceYears", Lean.Json.num 5)])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [99650]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporate.run [] { id := "da2025_other_crop", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "agriculture"), ("developmentCrop", Lean.Json.str "maize"), ("developmentExpenditure", Lean.Json.num 35000), ("developmentAllowanceForward", Lean.Json.num 18500), ("firstTimeGrower", Lean.Json.bool true), ("firstProductionYear", Lean.Json.bool true), ("developmentAllowanceYears", Lean.Json.num 5)])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [100000]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporate26.run [] { id := "da2026_current", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "agriculture"), ("developmentCrop", Lean.Json.str "tea"), ("developmentExpenditure", Lean.Json.num 200000), ("developmentAllowanceForward", Lean.Json.num 0), ("firstTimeGrower", Lean.Json.bool false), ("firstProductionYear", Lean.Json.bool false), ("developmentAllowanceYears", Lean.Json.num 0)])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [98000]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporate26.run [] { id := "da2026_zra_example", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "agriculture"), ("developmentCrop", Lean.Json.str "orange"), ("developmentExpenditure", Lean.Json.num 35000), ("developmentAllowanceForward", Lean.Json.num 18500), ("firstTimeGrower", Lean.Json.bool true), ("firstProductionYear", Lean.Json.bool true), ("developmentAllowanceYears", Lean.Json.num 5)])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [97800]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporate26.run [] { id := "da2026_six_years", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "agriculture"), ("developmentCrop", Lean.Json.str "orange"), ("developmentExpenditure", Lean.Json.num 35000), ("developmentAllowanceForward", Lean.Json.num 18500), ("firstTimeGrower", Lean.Json.bool true), ("firstProductionYear", Lean.Json.bool true), ("developmentAllowanceYears", Lean.Json.num 6)])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [99650]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporate26.run [] { id := "da2026_not_first", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "agriculture"), ("developmentCrop", Lean.Json.str "orange"), ("developmentExpenditure", Lean.Json.num 35000), ("developmentAllowanceForward", Lean.Json.num 18500), ("firstTimeGrower", Lean.Json.bool false), ("firstProductionYear", Lean.Json.bool true), ("developmentAllowanceYears", Lean.Json.num 5)])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [99650]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporate26.run [] { id := "da2026_later_production", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "agriculture"), ("developmentCrop", Lean.Json.str "orange"), ("developmentExpenditure", Lean.Json.num 35000), ("developmentAllowanceForward", Lean.Json.num 18500), ("firstTimeGrower", Lean.Json.bool true), ("firstProductionYear", Lean.Json.bool false), ("developmentAllowanceYears", Lean.Json.num 5)])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [99650]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporate26.run [] { id := "da2026_other_crop", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "agriculture"), ("developmentCrop", Lean.Json.str "maize"), ("developmentExpenditure", Lean.Json.num 35000), ("developmentAllowanceForward", Lean.Json.num 18500), ("firstTimeGrower", Lean.Json.bool true), ("firstProductionYear", Lean.Json.bool true), ("developmentAllowanceYears", Lean.Json.num 5)])], company := { profit := 1000000, turnover := 10000000 } } []).map (·.due)) == [100000]

-- ITA s. 30 (3): both year keys, expiry leaves ordinary CIT payable.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporate.run [] { id := "cf_2025_mining_5", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "mining"), ("lossAgeYears", Lean.Json.num 5)])], company := { profit := 1000000, turnover := 100000000, lossesForward := 400000 } } []).map (·.due)) == [180000]
#guard ((corporate.run [] { id := "cf_2025_mining_6", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "mining"), ("lossAgeYears", Lean.Json.num 6)])], company := { profit := 1000000, turnover := 100000000, lossesForward := 400000 } } []).map (·.due)) == [180000]
#guard ((corporate.run [] { id := "cf_2025_mining_10", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "mining"), ("lossAgeYears", Lean.Json.num 10)])], company := { profit := 1000000, turnover := 100000000, lossesForward := 400000 } } []).map (·.due)) == [180000]
#guard ((corporate.run [] { id := "cf_2025_mining_11", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "mining"), ("lossAgeYears", Lean.Json.num 11)])], company := { profit := 1000000, turnover := 100000000, lossesForward := 400000 } } []).map (·.due)) == [300000]
#guard ((corporate.run [] { id := "cf_2025_consultancy_5", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "consultancy"), ("lossAgeYears", Lean.Json.num 5)])], company := { profit := 1000000, turnover := 100000000, lossesForward := 400000 } } []).map (·.due)) == [180000]
#guard ((corporate.run [] { id := "cf_2025_consultancy_6", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "consultancy"), ("lossAgeYears", Lean.Json.num 6)])], company := { profit := 1000000, turnover := 100000000, lossesForward := 400000 } } []).map (·.due)) == [300000]
#guard ((corporate26.run [] { id := "cf_2026_mining_5", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "mining"), ("lossAgeYears", Lean.Json.num 5)])], company := { profit := 1000000, turnover := 100000000, lossesForward := 400000 } } []).map (·.due)) == [180000]
#guard ((corporate26.run [] { id := "cf_2026_mining_6", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "mining"), ("lossAgeYears", Lean.Json.num 6)])], company := { profit := 1000000, turnover := 100000000, lossesForward := 400000 } } []).map (·.due)) == [180000]
#guard ((corporate26.run [] { id := "cf_2026_mining_10", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "mining"), ("lossAgeYears", Lean.Json.num 10)])], company := { profit := 1000000, turnover := 100000000, lossesForward := 400000 } } []).map (·.due)) == [180000]
#guard ((corporate26.run [] { id := "cf_2026_mining_11", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "mining"), ("lossAgeYears", Lean.Json.num 11)])], company := { profit := 1000000, turnover := 100000000, lossesForward := 400000 } } []).map (·.due)) == [300000]
#guard ((corporate26.run [] { id := "cf_2026_consultancy_5", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "consultancy"), ("lossAgeYears", Lean.Json.num 5)])], company := { profit := 1000000, turnover := 100000000, lossesForward := 400000 } } []).map (·.due)) == [180000]
#guard ((corporate26.run [] { id := "cf_2026_consultancy_6", entity := .company, household := default, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("sector", Lean.Json.str "consultancy"), ("lossAgeYears", Lean.Json.num 6)])], company := { profit := 1000000, turnover := 100000000, lossesForward := 400000 } } []).map (·.due)) == [300000]

end ZmGlobal

-- B7 statute tests: begin (kwacha, charge year 2026; expected values by arithmetic from the anchored Act No. 17 of 2025 amounts (ZmGlobal/Anchors.lean); not the model's output)
section B7Railway
private def b7g (s : String) : TaxKernel.Global.CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
private def b7rail (opYr : Nat) (profit losses : Nat) : TaxKernel.Global.CanonGlobal :=
  b7g s!"\{\"id\":\"z\",\"year\":2026,\"entity\":\"company\",\"company\":\{\"profit\":{profit},\"lossesForward\":{losses},\"sector\":\"railwayPppSpv\",\"pppOperationYear\":{opYr}}}"
/- Income Tax Act Cap. 323 as amended by Act No. 17 of 2025 (from 1 January 2026), railway-sector PPP SPV: Charging
   Schedule para 5 (m): 0 % in operation years 1-5, 10 % in years 6-15, 12 % in years 16-25; s. 30 (1A): losses set off
   against at most 70 % of the income. Profit 1 000 000: year 3 -> 0; year 10 -> 100 000; year 20 -> 120 000.
   Year 10 with 2 000 000 of losses brought forward: 1 000 000 - 700 000 = 300 000 taxable, 10 % = 30 000. -/
-- provenance: statute (Income Tax Act Cap. 323 s. 30 (1A), Charging Schedule para 5 (m) (Act No. 17 of 2025), via anchor anchor_ZmGlobal_citRailwayPpp26_loss)
#guard [(ZmGlobal.pickCorpRegime true (b7rail 3 1000000 0)).1.citTax (b7rail 3 1000000 0).company, (ZmGlobal.pickCorpRegime true (b7rail 10 1000000 0)).1.citTax (b7rail 10 1000000 0).company, (ZmGlobal.pickCorpRegime true (b7rail 20 1000000 0)).1.citTax (b7rail 20 1000000 0).company] == [0, 100000, 120000]
#guard (ZmGlobal.pickCorpRegime true (b7rail 10 1000000 2000000)).1.citTax (b7rail 10 1000000 2000000).company == 30000
end B7Railway
-- B7 statute tests: end

/- S1 13 Dec 2026: PwC Worldwide Tax Summaries, Zambia (last reviewed 25 Nov 2026; saved law/secondary/pwc-corporate-income-2026-11-25.txt,
pwc-corporate-deductions-2026-11-25.txt): "The standard CIT rate is 30% on taxable corporate income"; "Electronic communications networks or
service licences 35"; "Profits from public private partnership projects (PPPs) by SPVs for the first five years 15"; "Value addition to
gemstones through lapidary and jewellery facilities. 25"; "Deductibility of interest is capped at 30% of tax EBITDA"; "Losses ... can be
deducted against only 50% of the income". -/
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries Zambia Corporate, 2026)
#guard [ZmGlobal.citR.sched.rate 1000000, ZmGlobal.citR.interestCapBp, ZmGlobal.citR.lossExcessBp] == [3000, 3000, 5000]
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries Zambia Corporate, 2026)
#guard [ZmGlobal.citPppSpv.sched.rate 1000000, ZmGlobal.citGemstone.sched.rate 1000000, ZmGlobal.citTelecom.sched.rate 1000000] == [1500, 2500, 3500]
