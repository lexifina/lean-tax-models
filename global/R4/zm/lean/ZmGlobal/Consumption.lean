import ZmGlobal.Sub
import R4Common
import TaxKernel.Global2
import R4Common.K21
import R4Common.Dated
import TaxKernel.Keys
import TaxKernel.WellFormed

/-!
# Zambia 2025: VAT (5111) and excises (5121) (generated from `R4/specs/zm.json` by `R4/tools/gen_country.py`)

Zambia Revenue Authority, 'Tax information' page (`global/R4/fetch/zm8/`, live copy of 2026-11-21 and an archived copy of 2025-05-16, SHA256SUMS); Income Tax (Amendment) Acts 2023-2025 (`world/B09-southern-africa/zm/law/`). The consolidated Income Tax, VAT and Customs and Excise Acts are not held. Pass 9: amendment Acts from parliament.gov.zm (/acts-of-parliament → /node/<n> → sites/default/files/documents/acts/*.pdf): Customs and Excise (Amendment) Acts No. 25 of 2022, No. 25 of 2023, No. 24 of 2024 (in operation 1 Jan 2025) and No. 11 of 2025 (published 19 Aug 2025); Income Tax (Amendment) Acts No. 17 of 2018, No. 15 of 2019, No. 43 of 2021, No. 24 of 2022, No. 22 of 2023, No. 22 of 2024 (1 Jan 2025) and No. 10 of 2025 (published 19 Aug 2025). Texts and SHA256SUMS in `R4/fetch/zm9/` (pdftotext -layout). The consolidated Acts (Cap. 322, Cap. 323) are not held: only rates whose figure and unit are printed in an amending Act are modelled.

ZRA, Tax information, Value Added Tax: "STANDARD RATED SUPPLIES: These are supplies that attract VAT at the prescribed standard rate 16%. ZERO RATED SUPPLIES: These are supplies that attract VAT at 0%. EXEMPT SUPPLIES: These are supplies that do not attract any VAT at all." Grade B: the Act was not read.

Customs and Excise (Amendment) Act No. 24 of 2024 (in operation 1 Jan 2025), App. II: "(e) heading 9, by the deletion of subheading (3) and the substitution therefor of the following: ... (a) Petroleum spirit (Motor spirit) 2710.12.10 Decalitre K2.34/ltr ... (e) Automotive gas-Oils diesel 2710.19.10 Decalitre K0.75"; "(d) heading 7 ... headings 24.01 and 24.02, by the deletion of the figure 'K400' and the substitution therefor of the figure 'K452'"; "(c) heading 3 ... 2202.10.20, 2202.91.00 and 2202.99.00 by the deletion of the figure 'K0.30' and the substitution therefor of the figure 'K1.00'". Customs and Excise (Amendment) Act No. 11 of 2025 (19 Aug 2025), App. I: "(c) heading 4 ... opposite subheading 2203.00.90, by the deletion of the figure '60%' and the substitution therefor of the figure '50%'; (d) heading 5 ... opposite headings 22.04 and 22.05, by the deletion of the figure '60%' and the substitution therefor of the figure '80%'; (e) heading 6 ... opposite subheadings 2207.10.00, 2207.20.10, 2207.20.90 and Ex.22.08, by the deletion of the figure '60%' and the substitution therefor of the figure '80%'; (f) heading 7 ... 'K452' ... 'K750'".
-/

namespace ZmGlobal
open TaxKernel TaxKernel.Global

/-- Zambia 2025 VAT (16 % standard): Value Added Tax Act Cap. 331 & VAT (Exemption) Order (SI 68 of 2014 as amended)
& VAT (Zero-Rating) Order (SI 69 of 2014 as amended), reproduced verbatim in ZRA VAT Liability Guide (held
`owners/ZM/law/zra/VAT-Liability-Guide.pdf`, sha256 `6784997e07aad05d6205e613dba580ecdf44f1e236b624cb9af2e9fef785997a`):
* `.medicines` (.zero): Zero-Rating Order Group 5 (a) (`"Medical supplies and drugs"`);
* `.books` (.zero): Zero-Rating Order Group 6 (a)-(b) (`"books including electronic learning material; and school exercise books"`; newspapers standard-rated per Exemption Order Group 4);
* `.health` (.exempt): Exemption Order Group 2 (a) (health and medical services by registered doctors, opticians, dentists, hospitals, clinics);
* `.education` (.exempt): Exemption Order Group 3 (a)-(c) (nursery/pre-school, primary, secondary, post-secondary educational services);
* `.rent` (.exempt): Exemption Order Group 6 (a) (lease of land/residential dwelling; commercial property standard-rated 16 %, not distinguished by `Good.rent`);
* `.financial` (.exempt): Exemption Order Group 7 (b)-(c) (financial services fees/charges & credit);
* `.insurance` (.exempt): Exemption Order Group 7 (a) & Insurance Premium Levy Act No. 21 of 2015 s. 4 (2) (`"Value added tax is not payable on an insurance premium."`);
* `.water` (.exempt in 2025): mains water supply exempt in 2025 per ZRA 2026 Budget Highlights §2.1.2 (held `owners/ZM/law/zra/2026-Budget-Highlights.pdf`, sha256 `d921802b...`: `"Currently, mains water supply services are VAT exempt"`; zero-rated in 2026);
* `.food` & `.transport` stay `.standard` because only unprocessed staples (Group 16) and >=14-seat buses/rail/air/ferry (Group 5) are exempt while processed/restaurant food and taxis/freight are 16 %. -/
def vatX : Vat :=
  { name := "Value Added Tax", standard := 1600, reduced := 0, reduced2 := 0,
    threshold := 0,
    classOf := fun gd => match gd with
      | .medicines | .books => .zero
      | .health | .education | .rent | .financial | .insurance | .water => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vatX_valid : TaxKernel.Global.Vat.wf vatX = true := by decide

/-- Zambia VAT statutory & voluntary registration thresholds (2025 & 2026):
* Value Added Tax Act Cap. 331 s. 8 (1) (a) as substituted by Value Added Tax (Amendment) Act No. 27 of 2023 s. 3
  (held `R4/fetch/zm9/zm_act_11550.pdf`, sha256 `1e92fc88396fa1cb80fe2c9b3c03af840a5fdf9c4f0b1f6bd0aaadad43383cbd`):
  `"taxable supply of goods or services, other than zero-rated supply, made in the Republic in furtherance of a business
  by a registered supplier eligible for registration under section 28"`.
* Zambia Revenue Authority, *VAT Guide 2023* (held `owners/ZM/law/zra/VAT-Guide-2023.pdf`, sha256
  `15c90f92b578ae88c5d2dc4cd76839244cd60cb377640c5ec42e3a18337251f0`, pp. 15-16):
  - Statutory registration: `"A supplier must apply to register if the value of taxable supplies in the course of
    business exceeds or is likely to exceed the statutory registration threshold of K800,000.00 in an accounting year."`
  - Voluntary registration: `"A taxable supplier with annual turnover of less than the statutory registration threshold
    and has an annual turnover above K400,000 has an option to register under the voluntary registration upon meeting
    the prescribed conditions."`
* Unchanged in 2025 (VAT (Amendment) Act No. 23 of 2024, held `R4/fetch/zm9/zm_act_12087.pdf`, sha256 `582c1a17...`)
  and 2026 (VAT (Amendment) Act No. 19 of 2025, held `R4/zm/law/zm_vat19_2025.pdf`, sha256 `f82dc47c...`; ZRA *2026
  Budget Highlights* §2.0, held `owners/ZM/law/zra/2026-Budget-Highlights.pdf`, sha256 `d921802b...`).
* Safety invariant: when `company.turnover` is omitted (`<= 0`), ordinary VAT stays ON; when `0 < turnover <= K800 000`,
  company supplies bear 0 VAT unless voluntarily VAT-registered (`voluntaryVat`/`vatRegistered` true/flag) with
  `turnover > K400 000`. Above K800 000, statutory registration applies and ordinary VAT is always ON. -/
def zmVatThreshold : Int := 800000
def zmVoluntaryVatMin : Int := 400000

private def coBoolOpt (g : CanonGlobal) (k : String) : Bool :=
  match (g.raw.getObjValD TaxKernel.K.«company».name).getObjVal? k with
  | .ok (.bool b) => b
  | _ => false

def zmCompanyVoluntaryVat (g : CanonGlobal) : Bool :=
  coBoolOpt g "voluntaryVat" || coBoolOpt g "vatRegistered" ||
  g.company.flags.contains "voluntaryVat" || g.company.flags.contains "vatRegistered"

def zmCompanyVatLiable (g : CanonGlobal) : Bool :=
  let t := g.company.turnover
  if t ≤ 0 then true
  else if t > zmVatThreshold then true
  else zmCompanyVoluntaryVat g && t > zmVoluntaryVatMin

def zmVatFamily (v : Vat) (statute : String) : Family :=
  { name := s!"5111 {v.name}", covers := [.vat],
    run := fun _ g _ =>
      (if g.consumption.isEmpty then [] else [v.basketCharge g.consumption statute])
      ++ (if g.entity == .company && !g.company.sales.isEmpty then
            if zmCompanyVatLiable g then [{ v with threshold := -1 }.businessCharge g.company statute]
            else
              [charge .vat v.name (isum (g.company.sales.map (·.net))) id (fun _ => 0)
                (eventTag := some .supplies) (bearer := .consumer)
                (statute := statute ++ "; VAT Act Cap. 331 ss. 8 (1) (a) (Act 27/2023 s. 3) & 28 (ZRA VAT Guide 2023 pp. 15-16): company turnover <= K800 000 statutory threshold (and not voluntarily registered above K400 000) => 0 VAT")]
          else []) }

def vat : Family := zmVatFamily vatX "Value Added Tax Act Cap. 331 ss. 8 (1) (a) (Act 27/2023 s. 3) & 28 (standard rate 16 %; K800 000 statutory / >K400 000 voluntary registration threshold per ZRA VAT Guide 2023 pp. 15-16); VAT (Exemption) Order (SI 68 of 2014 as amended) Groups 2 (health), 3 (education), 6 (residential rent), 7 (financial & insurance, corroborated by IPL Act 2015 s. 4 (2)), mains water exempt in 2025; VAT (Zero-Rating) Order (SI 69 of 2014 as amended) Groups 5 (medicines), 6 (books); verbatim in ZRA VAT Liability Guide & 2026 Budget Highlights"

-- the standard rate as printed: 16 % inside a tax-inclusive 11600; exempt/zero goods bear 0 VAT
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vatX.embedded { good := .other, amount := 11600 } == 1600
#guard vatX.embedded { good := .insurance, amount := 10500 } == 0
#guard vatX.embedded { good := .medicines, amount := 10000 } == 0
#guard vatX.embedded { good := .books, amount := 10000 } == 0
#guard vatX.embedded { good := .health, amount := 10000 } == 0
#guard vatX.embedded { good := .education, amount := 10000 } == 0
#guard vatX.embedded { good := .water, amount := 10000 } == 0
-- Company VAT registration threshold boundaries (2025): omitted turnover => ON; <=800k => 0; >800k => ON; voluntary >400k => ON; voluntary <=400k => 0
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (vat.run [] { id := "v1", entity := .company, household := { id := "v1" }, company := { sales := [{ good := .other, net := 100000 }] } } []).map (·.due) == [16000]
#guard (vat.run [] { id := "v2", entity := .company, household := { id := "v2" }, company := { turnover := 800000, sales := [{ good := .other, net := 100000 }] } } []).map (·.due) == [0]
#guard (vat.run [] { id := "v3", entity := .company, household := { id := "v3" }, company := { turnover := 800001, sales := [{ good := .other, net := 100000 }] } } []).map (·.due) == [16000]
#guard (vat.run [] { id := "v4", entity := .company, household := { id := "v4" }, company := { turnover := 500000, flags := ["voluntaryVat"], sales := [{ good := .other, net := 100000 }] } } []).map (·.due) == [16000]
#guard (vat.run [] { id := "v5", entity := .company, household := { id := "v5" }, company := { turnover := 400000, flags := ["voluntaryVat"], sales := [{ good := .other, net := 100000 }] } } []).map (·.due) == [0]

/-- Insurance Premium Levy (5 %, OECD 5126 `goodsOther`, 2025 & 2026):
* Insurance Premium Levy Act No. 21 of 2015 (in operation 1 Jan 2016; held `owners/ZM/law/acts/zm_node4889_The%20Insurance%20Premium%20Levy%20Act%20No.%2021%20of%202015.pdf`, sha256 `eb98d8a6c5109cc03e1faa25f57591f72981c33f2d8c506a24165318d06bd0b2`), s. 4 (1)-(2):
  `"4. (1) A three percent [amended to five percent] levy shall be charged, levied, collected and paid, on insurance premiums in respect of insurance policies for all classes of insurance business carried on by insurers, insurance agents or brokers [except reinsurance]. (2) Value added tax is not payable on an insurance premium."`
* Amended by Act No. 15 of 2017 s. 2 (held `zm_node7331`, sha256 `c3ab6a7e...`: inserts `"except reinsurance"`), Act No. 47 of 2021 s. 2 (in operation 1 Jan 2022; held `zm_node9984`, sha256 `003f06fb...`: `"five percent levy"`), and Act No. 28 of 2024 (in operation 1 Jan 2025; held `zm_node12077`, sha256 `09fed055...`: electronic invoicing only). No 2025-2026 amendment on Parliament of Zambia Acts index.
* Household `.insurance` consumption: 5 % embedded in tax-inclusive premium (`due = floor(amount * 500 / 10500)`, VAT 0 %).
* Company domestic `.insurance` sales: 5 % on net premium (`floor(net * 500 / 10000)`). Reinsurance exclusion not distinguished by `Good.insurance`. -/
def insuranceLevyStatute : String :=
  "Insurance Premium Levy Act No. 21 of 2015 s. 4 (1)-(2) as amended by Act No. 15 of 2017 s. 2 (reinsurance excluded), Act No. 47 of 2021 s. 2 (5 % from 1 Jan 2022) and Act No. 28 of 2024 (unchanged 2025 & 2026): 5 % levy on insurance premiums (VAT not payable)"

/-- Insurance premium levy rate in basis points: Act No. 21 of 2015 s. 4 (1) as amended by Act No. 47 of 2021 ("five percent levy"). -/
def insuranceLevyBp : Int := 500

def insuranceLevyCharges (g : CanonGlobal) : List Charge :=
  let hhAmt := isum ((g.consumption.filter (·.good == .insurance)).map fun s => pos s.amount)
  let hhCh := if hhAmt ≤ 0 then [] else
    let due := divR .down (hhAmt * insuranceLevyBp) (10000 + insuranceLevyBp)
    if due ≤ 0 then [] else
    [flatCharge .goodsOther "Insurance Premium Levy (5 %)" due (base := hhAmt - due)
      (event := "insurance") (bearer := .consumer) (statute := insuranceLevyStatute)]
  let coNet := if g.entity != .company then 0 else
    isum ((g.company.sales.filter fun s => s.good == .insurance && !s.exported).map fun s => pos s.net)
  let coCh := if coNet ≤ 0 then [] else
    let due := divR .down (coNet * insuranceLevyBp) 10000
    if due ≤ 0 then [] else
    [flatCharge .goodsOther "Insurance Premium Levy (5 %)" due (base := coNet)
      (event := "insurance supplies") (bearer := .consumer) (statute := insuranceLevyStatute)]
  hhCh ++ coCh

def insuranceLevy : Family :=
  { name := "5126 Insurance Premium Levy (5 % of insurance premiums)",
    covers := [.goodsOther],
    run := fun _ g _ => insuranceLevyCharges g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (insuranceLevy.run [] { id := "i1", household := { id := "i1" }, consumption := [{ good := .insurance, amount := 10500 }] } []).map (·.due) == [500]
#guard (insuranceLevy.run [] { id := "i2", entity := .company, household := { id := "i2" }, company := { sales := [{ good := .insurance, net := 10000 }] } } []).map (·.due) == [500]
#guard (insuranceLevy.run [] { id := "i3", household := { id := "i3" }, consumption := [{ good := .other, amount := 10000 }] } []).map (·.due) == []

/-- Insurance Premium Levy (5 %) on `documents` records of `kind = "insurancePolicy"` (`amount` = premium, OECD 5126).
Insurance Premium Levy Act No. 21 of 2015 s. 4 (1)-(2) as amended by Acts 15/2017, 47/2021 (5 %) & 28/2024 (2025 & 2026).
Absent by default (`documents` absent => `[]`, `recordLevyFamily_noRecords`). -/
def insuranceDocLevies : List RecordLevy := [
  { list := .documents
    oecd := .goodsOther
    tax := "Insurance Premium Levy on insurance policies (5 %)"
    kinds := ["insurancePolicy"]
    base := .field "amount"
    rate := { bands := [{ rateNum := insuranceLevyBp }], rateDen := 10000 }
    bearer := .consumer
    statute := insuranceLevyStatute }
]

def insuranceDocLevy : Family :=
  recordLevyFamily "5126 Insurance Premium Levy on insurance policy documents (5 %)" insuranceDocLevies

/-- Tourism Levy (1.5 %, OECD 5126 `goodsOther`, 2025 & 2026):
* Tourism and Hospitality Act No. 13 of 2015 s. 64 (3) (held `owners/ZM/law/acts/zm_node4539_The%20Tourism%20and%20Hospitality%20Act%2C%202015.pdf`, sha256 `09191405dfcdf274111c001b2bdd607328b817283e29cf5c97a4dcb0e76f782c`):
  `"there shall be paid, for tourist related services, a tourism levy as may be prescribed by statutory instrument, by the Minister responsible for finance in consultation with the Minister."`
* Tourism and Hospitality (Tourism Levy) Regulations, 2016 (SI 56 of 2016, listed current without amendment on ZambiaLII 2026-11-27); Act No. 63 of 2026 amends Board composition only.
* Official ZRA Tourism Levy guide (published 2026-06-25; held `owners/ZM/law/zra/Tourism-Levy.pdf`, sha256 `7b98133edb29f1f49645aaceb6a729531209ed69583559fe0212db64bfac51b2`):
  `"The Tourism Levy is charged at a rate of 1.5% of the total bill for accommodation services or events. ... The 1.5% Tourism Levy is exclusive of Service Charge and VAT, which shall be charged in addition thereto."`
* Household `.hotels` consumption: VAT 16 % and Tourism Levy 1.5 % both apply on the net charge (`amount = base * 1.175`), so embedded levy = `floor(amount * 150 / 11750)`.
* Company domestic `.hotels` sales: `floor(net * 150 / 10000)`. Events/conferences and 10 % service charge not separately distinguished. -/
def tourismLevyStatute : String :=
  "Tourism and Hospitality Act No. 13 of 2015 s. 64 (3) & Tourism and Hospitality (Tourism Levy) Regulations, 2016 (SI 56 of 2016), verified in ZRA Tourism Levy Guide (2026-06-25): 1.5 % levy on accommodation services, exclusive of VAT & service charge (unchanged 2025 & 2026)"

def tourismLevyCharges (g : CanonGlobal) : List Charge :=
  let hhAmt := isum ((g.consumption.filter (·.good == .hotels)).map fun s => pos s.amount)
  let hhCh := if hhAmt ≤ 0 then [] else
    let due := divR .down (hhAmt * 150) 11750
    let base := divR .down (hhAmt * 10000) 11750
    if due ≤ 0 then [] else
    [flatCharge .goodsOther "Tourism Levy (1.5 %)" due (base := base)
      (event := "hotels") (bearer := .consumer) (statute := tourismLevyStatute)]
  let coNet := if g.entity != .company then 0 else
    isum ((g.company.sales.filter fun s => s.good == .hotels && !s.exported).map fun s => pos s.net)
  let coCh := if coNet ≤ 0 then [] else
    let due := divR .down (coNet * 150) 10000
    if due ≤ 0 then [] else
    [flatCharge .goodsOther "Tourism Levy (1.5 %)" due (base := coNet)
      (event := "hotel supplies") (bearer := .consumer) (statute := tourismLevyStatute)]
  hhCh ++ coCh

def tourismLevy : Family :=
  { name := "5126 Tourism Levy (1.5 % on accommodation services)",
    covers := [.goodsOther],
    run := fun _ g _ => tourismLevyCharges g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (tourismLevy.run [] { id := "h1", household := { id := "h1" }, consumption := [{ good := .hotels, amount := 11750 }] } []).map (·.due) == [150]
#guard (tourismLevy.run [] { id := "h2", entity := .company, household := { id := "h2" }, company := { sales := [{ good := .hotels, net := 10000 }] } } []).map (·.due) == [150]
#guard (tourismLevy.run [] { id := "h3", household := { id := "h3" }, consumption := [{ good := .other, amount := 10000 }] } []).map (·.due) == []
def accises : List R4.Exc :=
  [ { good := .beer, name := "Excise clear beer (2203.00.90)", advBp := 6000, vatBp := 1600, statute := "Second Schedule heading 4, 2203.00.90: 60 % (to 18 Aug 2025)" },
    { good := .beer, name := "Excise clear beer (2203.00.90)", advBp := 5000, vatBp := 1600, statute := "Second Schedule heading 4, 2203.00.90: 50 % from 19 Aug 2025 (Customs and Excise (Amendment) Act No. 11 of 2025, App. I (c))" },
    { good := .wine, name := "Excise wine (22.04)", advBp := 6000, vatBp := 1600, statute := "Second Schedule heading 5, 22.04: 60 % (to 18 Aug 2025)" },
    { good := .wine, name := "Excise wine (22.04)", advBp := 8000, vatBp := 1600, statute := "Second Schedule heading 5, 22.04: 80 % from 19 Aug 2025 (Customs and Excise (Amendment) Act No. 11 of 2025, App. I (d))" },
    { good := .spirits, name := "Excise spirits (Ex.22.08)", advBp := 6000, vatBp := 1600, statute := "Second Schedule heading 6, Ex.22.08: 60 % (to 18 Aug 2025)" },
    { good := .spirits, name := "Excise spirits (Ex.22.08)", advBp := 8000, vatBp := 1600, statute := "Second Schedule heading 6, Ex.22.08: 80 % from 19 Aug 2025 (Customs and Excise (Amendment) Act No. 11 of 2025, App. I (e))" },
    { good := .petrol, name := "Excise petroleum spirit (2710.12.10)", perUnitNum := 2340, perUnitDen := 1000, vatBp := 1600, statute := "Second Schedule heading 9 (3) (a) (Act No. 24 of 2024): K2.34 per litre" },
    { good := .diesel, name := "Excise automotive gas-oils / diesel (2710.19.10)", perUnitNum := 750, perUnitDen := 1000, vatBp := 1600, statute := "Second Schedule heading 9 (3) (e) (Act No. 24 of 2024 App. II (e); unit K0.75/ltr in ZRA National Tariff Book May 2025 p. 457): K0.75 per litre" },
    { good := .cigarettes, name := "Excise cigarettes (24.02)", perUnitNum := 452, perUnitDen := 1000, vatBp := 1600, statute := "Second Schedule heading 7 (2) (Act No. 24 of 2024 App. II (d) (i); unit K452/mille in ZRA National Tariff Book May 2025 p. 456): K452 per 1,000 sticks (to 18 Aug 2025)" },
    { good := .cigarettes, name := "Excise cigarettes (24.02)", perUnitNum := 750, perUnitDen := 1000, vatBp := 1600, statute := "Second Schedule heading 7 (2) (Act No. 11 of 2025 App. I (f) (i), from 19 Aug 2025; unit per mille in ZRA National Tariff Book May 2025 p. 456): K750 per 1,000 sticks" },
    { good := .electricity, name := "Excise electrical energy (2716.00.00)", advBp := 300, vatBp := 1600, statute := "Second Schedule heading 10 (2716.00.00, ZRA National Tariff Book May 2025 p. 457; unchanged by Acts 24/2024, 11/2025, 18/2025): 3 %" },
    { good := .communication, name := "Excise airtime / electronic communications (Eighth Schedule heading 1)", advBp := 1750, vatBp := 1600, statute := "Customs and Excise Act Cap. 322 s. 76B & Eighth Schedule heading 1 (0000.11-19: Voice, SMS/MMS, Data, Other; Act 47/2016; Seventh Schedule para 2 per Act 25/2022 s. 14; confirmed in ZRA 2026 Customs Tariff Book p. 542, unchanged 2025 & 2026): 17.5 %" },
    { good := .heatingOil, name := "Excise other fuel oils / heating oil (2710.19.20)", perUnitNum := 1050, perUnitDen := 1000, vatBp := 1600, statute := "Second Schedule heading 9 (3) (f) (Act No. 24 of 2024 App. II (e); unit K1.05/ltr in ZRA 2026 Customs Tariff Book p. 458; unchanged by Acts 11 & 18 of 2025): K1.05 per litre" },
    -- Second Schedule headings 1 (2009.* juices) & 3 (2)-(4) (2202.10.20 aerated waters, 2202.91.00 non-alcoholic beer, 2202.99.00 other): K1.00/ltr to 18 Aug 2025, K2.00/ltr from 19 Aug 2025 (Act No. 11 of 2025 App. I (a)-(b))
    { good := .nonAlcoholic, name := "Excise non-alcoholic beverages (20.09 / 2202.10.20/.91/.99)", perUnitNum := 1000, perUnitDen := 1000, vatBp := 1600, statute := "Second Schedule headings 1 (20.09 juices) & 3 (2)-(4) (2202.10.20/.91/.99 aerated/sweetened drinks; Act No. 24 of 2024): K1.00 per litre (to 18 Aug 2025)" },
    { good := .nonAlcoholic, name := "Excise non-alcoholic beverages (20.09 / 2202.10.20/.91/.99)", perUnitNum := 2000, perUnitDen := 1000, vatBp := 1600, statute := "Second Schedule headings 1 (20.09 juices) & 3 (2)-(4) (2202.10.20/.91/.99 aerated/sweetened drinks; Customs and Excise (Amendment) Act No. 11 of 2025 App. I (a)-(b), from 19 Aug 2025): K2.00 per litre" } ]
def exciseWin : List (Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay) := [(none, (some (TaxKernel.Global.CalDay.ymd 2025 8 19))), (some (TaxKernel.Global.CalDay.ymd 2025 8 19), none), (none, (some (TaxKernel.Global.CalDay.ymd 2025 8 19))), (some (TaxKernel.Global.CalDay.ymd 2025 8 19), none), (none, (some (TaxKernel.Global.CalDay.ymd 2025 8 19))), (some (TaxKernel.Global.CalDay.ymd 2025 8 19), none), (none, none), (none, none), (none, (some (TaxKernel.Global.CalDay.ymd 2025 8 19))), (some (TaxKernel.Global.CalDay.ymd 2025 8 19), none), (none, none), (none, none), (none, none), (none, (some (TaxKernel.Global.CalDay.ymd 2025 8 19))), (some (TaxKernel.Global.CalDay.ymd 2025 8 19), none)]

/-- Sub-category Second Schedule excises (unchanged across 2025 & 2026; held `zra/Customs-Tariff-Book-2026-Second-Schedule.txt` pp. 456-458):
* Heading 2 (`2201.10.11`/`2201.10.20`, Act 24/2024): packed/aerated mineral waters K1.00/ltr (`sub = "mineralWater"` / `"bottledWater"`).
* Heading 3 (1) (`2202.10.10`, Act 25/2023): non-aerated sweetened/flavoured waters K0.30/ltr (`sub = "sweetenedWater"` / `"stillWater"`).
* Heading 4 (a) (`2203.00.10`, Act 24/2024): opaque beer K0.25/ltr (`sub = "opaque"`).
* Heading 5 (3)-(4) (`2206.00.10`/`.90`, not amended by Acts 11 & 18 of 2025): ciders & other fermented beverages 60 % (`sub = "cider"`).
* Heading 7 (4) (`24.04`, Act 25/2022, unchanged by Acts 11 & 18 of 2025): smokeless/heated tobacco & nicotine inhalation products 145 % (`sub = "nicotine"` / `"heatedTobacco"`). -/
def zmSubExcises : List ExciseRule :=
  [ { good := .nonAlcoholic, sub := ZmGlobal.ZmSub.«mineralWater».text, name := "Excise mineral/bottled water (2201.10.11/.20)", perUnitNum := 1000, perUnitDen := 1000, valueBase := .beforeTax, vatBp := 1600, statute := "Second Schedule heading 2 (2201.10.11/.20, Act No. 24 of 2024; ZRA 2026 Customs Tariff Book p. 457): K1.00 per litre" },
    { good := .nonAlcoholic, sub := ZmGlobal.ZmSub.«bottledWater».text, name := "Excise mineral/bottled water (2201.10.11/.20)", perUnitNum := 1000, perUnitDen := 1000, valueBase := .beforeTax, vatBp := 1600, statute := "Second Schedule heading 2 (2201.10.11/.20, Act No. 24 of 2024; ZRA 2026 Customs Tariff Book p. 457): K1.00 per litre" },
    { good := .nonAlcoholic, sub := ZmGlobal.ZmSub.«sweetenedWater».text, name := "Excise non-aerated sweetened water (2202.10.10)", perUnitNum := 300, perUnitDen := 1000, valueBase := .beforeTax, vatBp := 1600, statute := "Second Schedule heading 3 (1) (2202.10.10, Act No. 25 of 2023; ZRA 2026 Customs Tariff Book p. 457): K0.30 per litre" },
    { good := .nonAlcoholic, sub := ZmGlobal.ZmSub.«stillWater».text, name := "Excise non-aerated sweetened water (2202.10.10)", perUnitNum := 300, perUnitDen := 1000, valueBase := .beforeTax, vatBp := 1600, statute := "Second Schedule heading 3 (1) (2202.10.10, Act No. 25 of 2023; ZRA 2026 Customs Tariff Book p. 457): K0.30 per litre" },
    { good := .beer, sub := ZmGlobal.ZmSub.«opaque».text, name := "Excise opaque beer (2203.00.10)", perUnitNum := 250, perUnitDen := 1000, valueBase := .beforeTax, vatBp := 1600, statute := "Second Schedule heading 4 (a) (2203.00.10, Act No. 24 of 2024; ZRA 2026 Customs Tariff Book p. 457): K0.25 per litre" },
    { good := .wine, sub := ZmGlobal.ZmSub.«cider».text, name := "Excise cider / fermented beverages (2206.00.10/.90)", adValoremBp := 6000, valueBase := .beforeTax, vatBp := 1600, statute := "Second Schedule heading 5 (3)-(4) (2206.00.10/.90; not amended by Acts 11 & 18 of 2025; ZRA 2026 Customs Tariff Book p. 457): 60 %" },
    { good := .tobaccoOther, sub := ZmGlobal.ZmSub.«nicotine».text, name := "Excise nicotine/inhalation products (24.04)", adValoremBp := 14500, valueBase := .beforeTax, vatBp := 1600, statute := "Second Schedule heading 7 (4) (24.04; ZRA 2026 Customs Tariff Book p. 458, unchanged 2025 & 2026): 145 %" },
    { good := .tobaccoOther, sub := ZmGlobal.ZmSub.«heatedTobacco».text, name := "Excise nicotine/inhalation products (24.04)", adValoremBp := 14500, valueBase := .beforeTax, vatBp := 1600, statute := "Second Schedule heading 7 (4) (24.04; ZRA 2026 Customs Tariff Book p. 458, unchanged 2025 & 2026): 145 %" },
    -- Heading 8 (1) (25.23, Cap. 322 Second Schedule; ZRA 2026 Tariff Book p. 457): Portland cement K40/tonne (quantity in thousandths of a tonne = kg)
    { good := .other, sub := ZmGlobal.ZmSub.«cement».text, name := "Excise Portland cement (25.23)", perUnitNum := 40000, perUnitDen := 1000, valueBase := .beforeTax, vatBp := 1600, statute := "Second Schedule heading 8 (1) (25.23; ZRA 2026 Customs Tariff Book p. 457, unchanged 2025 & 2026): K40 per tonne" },
    -- Heading 11 (1)-(3) (33.04, 33.05, 33.07; ZRA 2026 Tariff Book p. 458): cosmetics & hair/shaving preparations 20 %
    { good := .other, sub := ZmGlobal.ZmSub.«cosmetics».text, name := "Excise cosmetics & toilet preparations (33.04/33.05/33.07)", adValoremBp := 2000, valueBase := .beforeTax, vatBp := 1600, statute := "Second Schedule heading 11 (1)-(3) (33.04, 33.05, 33.07; ZRA 2026 Customs Tariff Book p. 458, unchanged 2025 & 2026): 20 %" },
    -- Heading 13 (8543.40.00, Act No. 25 of 2022 App. II (d); ZRA 2026 Tariff Book p. 459): electronic cigarettes 145 %
    { good := .tobaccoOther, sub := ZmGlobal.ZmSub.«ecigarettes».text, name := "Excise electronic cigarettes (8543.40.00)", adValoremBp := 14500, valueBase := .beforeTax, vatBp := 1600, statute := "Second Schedule heading 13 (8543.40.00, Customs and Excise (Amendment) Act No. 25 of 2022 App. II (d); ZRA 2026 Customs Tariff Book p. 459, unchanged 2025 & 2026): 145 %" },
    { good := .tobaccoOther, sub := ZmGlobal.ZmSub.«vape».text, name := "Excise electronic cigarettes (8543.40.00)", adValoremBp := 14500, valueBase := .beforeTax, vatBp := 1600, statute := "Second Schedule heading 13 (8543.40.00, Customs and Excise (Amendment) Act No. 25 of 2022 App. II (d); ZRA 2026 Customs Tariff Book p. 459, unchanged 2025 & 2026): 145 %" },
    -- Heading 9 (1)-(2) (2701.11-20 coal/briquettes & 2704.00.00 coke; Act No. 25 of 2023 s. 15 & App. II (d), held zm_act_11548.pdf, sha256 4984b6f3..., p. 438; ZRA 2026 Tariff Book p. 457): 5 %
    { good := .other, sub := ZmGlobal.ZmSub.«coal».text, name := "Excise coal & briquettes (2701.11-20)", adValoremBp := 500, valueBase := .beforeTax, vatBp := 1600, statute := "Second Schedule heading 9 (1) (2701.11-20; Cap. 322; ZRA 2026 Customs Tariff Book p. 457): 5 %" },
    { good := .other, sub := ZmGlobal.ZmSub.«coke».text, name := "Excise coke & semi-coke (2704.00.00)", adValoremBp := 500, valueBase := .beforeTax, vatBp := 1600, statute := "Second Schedule heading 9 (2) (2704.00.00; Act No. 25 of 2023 s. 15 & App. II (d); ZRA 2026 Customs Tariff Book p. 457): 5 %" },
    -- Heading 9 (3) (b)-(d), (g) (Act No. 24 of 2024 s. 17 & App. II (e), held zm_act_12092.pdf, sha256 e39fc099..., p. 378; unchanged in 2026):
    { good := .heatingOil, sub := ZmGlobal.ZmSub.«whiteSpirit».text, name := "Excise white spirit (2710.12.40)", adValoremBp := 1500, valueBase := .beforeTax, vatBp := 1600, statute := "Second Schedule heading 9 (3) (b) (2710.12.40; Act No. 24 of 2024 s. 17 & App. II (e)): 15 %" },
    { good := .heatingOil, sub := ZmGlobal.ZmSub.«lightOils».text, name := "Excise other light oils (2710.12.90)", adValoremBp := 1500, valueBase := .beforeTax, vatBp := 1600, statute := "Second Schedule heading 9 (3) (d) (2710.12.90; Act No. 24 of 2024 s. 17 & App. II (e)): 15 %" },
    { good := .heatingOil, sub := ZmGlobal.ZmSub.«kerosene».text, name := "Excise kerosene (2710.12.51)", perUnitNum := 540, perUnitDen := 1000, valueBase := .beforeTax, vatBp := 1600, statute := "Second Schedule heading 9 (3) (c) (2710.12.51; Act No. 24 of 2024 s. 17 & App. II (e)): K0.54/ltr" },
    { good := .gas, sub := ZmGlobal.ZmSub.«lpg».text, name := "Excise petroleum gases / LPG (Ex. 27.11)", perUnitNum := 540, perUnitDen := 1000, valueBase := .beforeTax, vatBp := 1600, statute := "Second Schedule heading 9 (3) (g) (Ex. 27.11; Act No. 24 of 2024 s. 17 & App. II (e)): K0.54/unit" },
    { good := .gas, sub := ZmGlobal.ZmSub.«petroleumGas».text, name := "Excise petroleum gases / LPG (Ex. 27.11)", perUnitNum := 540, perUnitDen := 1000, valueBase := .beforeTax, vatBp := 1600, statute := "Second Schedule heading 9 (3) (g) (Ex. 27.11; Act No. 24 of 2024 s. 17 & App. II (e)): K0.54/unit" },
    -- Heading 15 (1)-(4) (0401.10.12/.20.12/.40.12/.50.12; Act No. 21 of 2020 s. 18 & App. II (c), held zm_node8672_cea21_2020.pdf, sha256 ca6c0048..., pp. 341-342; ZRA 2026 Tariff Book p. 460): K1.50/ltr
    { good := .food, sub := ZmGlobal.ZmSub.«reconstitutedMilk».text, name := "Excise reconstituted or recombined milk (0401.10-50.12)", perUnitNum := 1500, perUnitDen := 1000, valueBase := .beforeTax, vatBp := 1600, statute := "Second Schedule heading 15 (1)-(4) (0401.10.12/.20.12/.40.12/.50.12; Act No. 21 of 2020 s. 18 & App. II (c); ZRA 2026 Customs Tariff Book p. 460): K1.50/ltr" },
    { good := .nonAlcoholic, sub := ZmGlobal.ZmSub.«reconstitutedMilk».text, name := "Excise reconstituted or recombined milk (0401.10-50.12)", perUnitNum := 1500, perUnitDen := 1000, valueBase := .beforeTax, vatBp := 1600, statute := "Second Schedule heading 15 (1)-(4) (0401.10.12/.20.12/.40.12/.50.12; Act No. 21 of 2020 s. 18 & App. II (c); ZRA 2026 Customs Tariff Book p. 460): K1.50/ltr" } ]

/-- 2025-specific Second Schedule sub-category excises:
* Heading 12 (2)-(3) (`3923.21.91`, `3923.29.91`, Customs and Excise (Amendment) Act No. 25 of 2022 App. II (c),
  held `R4/fetch/zm9/zm_act_10829.pdf`, sha256 `d42f439fee742e85caebc98d4937559da6e01adb35e138ad0fa53060fb5d0b64`, p. 547;
  unchanged in 2025): plastic carrier bags for shopping `30 %` (raised to `100 %` from 1 Jan 2026 by Act No. 18 of 2025 App. II (b)). -/
def zmSubExcises25 : List ExciseRule :=
  [ { good := .other, sub := ZmGlobal.ZmSub.«plasticBags».text, name := "Excise plastic carrier bags (3923.21.91/.29.91)", adValoremBp := 3000, valueBase := .beforeTax, vatBp := 1600, statute := "Second Schedule heading 12 (2)-(3) (3923.21.91, 3923.29.91; Act No. 25 of 2022 App. II (c), unchanged in 2025): 30 %" },
    { good := .other, sub := ZmGlobal.ZmSub.«carrierBags».text, name := "Excise plastic carrier bags (3923.21.91/.29.91)", adValoremBp := 3000, valueBase := .beforeTax, vatBp := 1600, statute := "Second Schedule heading 12 (2)-(3) (3923.21.91, 3923.29.91; Act No. 25 of 2022 App. II (c), unchanged in 2025): 30 %" } ]

/-- Second Schedule heading 7 (3) (`2403.11.00`, `2403.19.10`, `2403.19.90`, `2403.91.00`, `2403.99.00`):
other manufactured tobacco — `145 % or K452 per kg, whichever is higher` to 18 Aug 2025 (Act No. 24 of 2024) and
`145 % or K750 per kg, whichever is higher` from 19 Aug 2025 & in 2026 (Act No. 11 of 2025 App. I (f) (ii),
unchanged by Act No. 18 of 2025; ZRA 2026 Customs Tariff Book p. 458 & ZRA Excise leaflet `"whichever is higher"`).
Reads mass in grams from `x.massG` (when `>= 0`) or falls back to `s.quantity` (thousandths of a kg). -/
def tobaccoOtherCharge (year : Nat) (s : Spend) (x : SpendX) (minPerKg : Int) (vFrom vTo : Option TaxKernel.Global.CalDay) (statute : String) : List Charge :=
  let r : ExciseRule :=
    { good := .tobaccoOther, name := "Excise other manufactured tobacco (24.03)",
      adValoremBp := 14500, valueBase := .beforeTax, vatBp := 1600,
      validFrom := vFrom, validTo := vTo, statute := statute }
  if !r.inWindow year x then [] else
  let sx := r.scaled year s x
  let s' := sx.1
  let x' := sx.2
  let grams := if 0 ≤ x'.massG then x'.massG else pos s'.quantity
  let adv := r.adValorem s' x'
  let minDuty := divR .down (grams * minPerKg) 1000
  let due := max adv minDuty
  let ev := if ZmGlobal.ZmSub.ofText x.sub == ZmGlobal.ZmSub.unstated then s.good.name else x.sub
  let note := if r.openWindow || (dayOfYear? year x.date.text).isSome then ""
    else s!"; {r.windowDays year}/{daysInYear year} of the year"
  [charge .excise r.name s'.amount (fun _ => r.value s' x') (fun _ => due) (event := ev) (bearer := .consumer)
    (statute := statute ++ note)]

/-- Dispatch Second Schedule excises with exact sub-category precedence: if `x.sub != ""` matches a dedicated rule for
`s.good`, only those sub-category rules run; otherwise the default (`sub == ""`) rules (and heading 7 (3) `.tobaccoOther`
`145 % or K452/K750 per kg` rule) apply, preserving 2025 split-year date-window scaling on undated lines. -/
def zmExciseCharges (is2026 : Bool) (rules : List ExciseRule) (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s, x) =>
    let hasSub := ZmGlobal.ZmSub.ofText x.sub != ZmGlobal.ZmSub.unstated && rules.any fun e => e.good == s.good && ZmGlobal.ZmSub.ofText e.sub == ZmGlobal.ZmSub.ofText x.sub
    if hasSub then
      (rules.filter fun e => ZmGlobal.ZmSub.ofText e.sub == ZmGlobal.ZmSub.ofText x.sub && e.appliesTo g.year s x).map (·.toCharge g.year s x)
    else if s.good == .tobaccoOther then
      if is2026 then
        tobaccoOtherCharge g.year s x 750 none none
          "Second Schedule heading 7 (3) (2403.11-99; Act No. 11 of 2025 App. I (f) (ii), unchanged by Act No. 18 of 2025; ZRA 2026 Customs Tariff Book p. 458): 145 % or K750/kg, whichever is higher"
      else
        tobaccoOtherCharge g.year s x 452 none (some (TaxKernel.Global.CalDay.ymd 2025 8 19))
          "Second Schedule heading 7 (3) (2403.11-99; Act No. 24 of 2024): 145 % or K452/kg, whichever is higher (to 18 Aug 2025)"
        ++ tobaccoOtherCharge g.year s x 750 (some (TaxKernel.Global.CalDay.ymd 2025 8 19)) none
          "Second Schedule heading 7 (3) (2403.11-99; Act No. 11 of 2025 App. I (f) (ii), from 19 Aug 2025): 145 % or K750/kg, whichever is higher"
    else
      (rules.filter fun e => ZmGlobal.ZmSub.ofText e.sub == ZmGlobal.ZmSub.unstated && e.appliesTo g.year s x).map (·.toCharge g.year s x)

/-- the rates with their date windows (kernel 2.1 `ExciseRule.validFrom/validTo`; an undated line is taken for the window's share of the year) -/
def accisesD : List ExciseRule :=
  ((accises.zip exciseWin).map fun (e, w) => { e.toRule with validFrom := w.1, validTo := w.2 }) ++ zmSubExcises ++ zmSubExcises25
def excise : Family :=
  { name := "5121 Excise duty (Customs and Excise Act, Second Schedule)", covers := [.excise],
    run := fun _ g _ => zmExciseCharges false accisesD g }
def excT (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
-- Second Schedule heading 4, 2203.00.90: 60 % (to 18 Aug 2025): dated 2025-01-01 (inside 1 Jan-2025-08-19): 3232
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseRuleCharges [accisesD.getD 0 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"beer\",\"amount\":10000,\"quantity\":1000,\"abvBp\":500,\"date\":\"2025-01-01\"}]}")).map (·.due) == [3232]
-- undated 365 000 paid for 365 units: 230/365 of the year -> 230000 for 230 units -> 74352
#guard (exciseRuleCharges [accisesD.getD 0 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"beer\",\"amount\":365000,\"quantity\":365000,\"abvBp\":500}]}")).map (·.due) == [74352]
#guard (exciseRuleCharges [accisesD.getD 0 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"beer\",\"amount\":10000,\"quantity\":1000,\"abvBp\":500,\"date\":\"2025-08-19\"}]}")).map (·.due) == []
-- Second Schedule heading 4, 2203.00.90: 50 % from 19 Aug 2025 (Customs and Excise (Amendment) Act No. 11 of 2025, App. I (c)): dated 2025-08-19 (inside 2025-08-19-31 Dec): 2873
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseRuleCharges [accisesD.getD 1 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"beer\",\"amount\":10000,\"quantity\":1000,\"abvBp\":500,\"date\":\"2025-08-19\"}]}")).map (·.due) == [2873]
-- undated 365 000 paid for 365 units: 135/365 of the year -> 135000 for 135 units -> 38793
#guard (exciseRuleCharges [accisesD.getD 1 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"beer\",\"amount\":365000,\"quantity\":365000,\"abvBp\":500}]}")).map (·.due) == [38793]
#guard (exciseRuleCharges [accisesD.getD 1 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"beer\",\"amount\":10000,\"quantity\":1000,\"abvBp\":500,\"date\":\"2025-01-01\"}]}")).map (·.due) == []
-- Second Schedule heading 5, 22.04: 60 % (to 18 Aug 2025): dated 2025-01-01 (inside 1 Jan-2025-08-19): 3232
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseRuleCharges [accisesD.getD 2 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"wine\",\"amount\":10000,\"quantity\":1000,\"abvBp\":1200,\"date\":\"2025-01-01\"}]}")).map (·.due) == [3232]
-- undated 365 000 paid for 365 units: 230/365 of the year -> 230000 for 230 units -> 74352
#guard (exciseRuleCharges [accisesD.getD 2 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"wine\",\"amount\":365000,\"quantity\":365000,\"abvBp\":1200}]}")).map (·.due) == [74352]
#guard (exciseRuleCharges [accisesD.getD 2 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"wine\",\"amount\":10000,\"quantity\":1000,\"abvBp\":1200,\"date\":\"2025-08-19\"}]}")).map (·.due) == []
-- Second Schedule heading 5, 22.04: 80 % from 19 Aug 2025 (Customs and Excise (Amendment) Act No. 11 of 2025, App. I (d)): dated 2025-08-19 (inside 2025-08-19-31 Dec): 3830
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseRuleCharges [accisesD.getD 3 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"wine\",\"amount\":10000,\"quantity\":1000,\"abvBp\":1200,\"date\":\"2025-08-19\"}]}")).map (·.due) == [3830]
-- undated 365 000 paid for 365 units: 135/365 of the year -> 135000 for 135 units -> 51724
#guard (exciseRuleCharges [accisesD.getD 3 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"wine\",\"amount\":365000,\"quantity\":365000,\"abvBp\":1200}]}")).map (·.due) == [51724]
#guard (exciseRuleCharges [accisesD.getD 3 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"wine\",\"amount\":10000,\"quantity\":1000,\"abvBp\":1200,\"date\":\"2025-01-01\"}]}")).map (·.due) == []
-- Second Schedule heading 6, Ex.22.08: 60 % (to 18 Aug 2025): dated 2025-01-01 (inside 1 Jan-2025-08-19): 3232
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseRuleCharges [accisesD.getD 4 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":10000,\"quantity\":1000,\"abvBp\":4000,\"date\":\"2025-01-01\"}]}")).map (·.due) == [3232]
-- undated 365 000 paid for 365 units: 230/365 of the year -> 230000 for 230 units -> 74352
#guard (exciseRuleCharges [accisesD.getD 4 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":365000,\"quantity\":365000,\"abvBp\":4000}]}")).map (·.due) == [74352]
#guard (exciseRuleCharges [accisesD.getD 4 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":10000,\"quantity\":1000,\"abvBp\":4000,\"date\":\"2025-08-19\"}]}")).map (·.due) == []
-- Second Schedule heading 6, Ex.22.08: 80 % from 19 Aug 2025 (Customs and Excise (Amendment) Act No. 11 of 2025, App. I (e)): dated 2025-08-19 (inside 2025-08-19-31 Dec): 3830
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseRuleCharges [accisesD.getD 5 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":10000,\"quantity\":1000,\"abvBp\":4000,\"date\":\"2025-08-19\"}]}")).map (·.due) == [3830]
-- undated 365 000 paid for 365 units: 135/365 of the year -> 135000 for 135 units -> 51724
#guard (exciseRuleCharges [accisesD.getD 5 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":365000,\"quantity\":365000,\"abvBp\":4000}]}")).map (·.due) == [51724]
#guard (exciseRuleCharges [accisesD.getD 5 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":10000,\"quantity\":1000,\"abvBp\":4000,\"date\":\"2025-01-01\"}]}")).map (·.due) == []
-- Second Schedule heading 9 (3) (a) (Act No. 24 of 2024): K2.34 per litre: dated 2025-01-01 (inside 1 Jan-31 Dec): 2
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseRuleCharges [accisesD.getD 6 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":10000,\"quantity\":1000,\"abvBp\":0,\"date\":\"2025-01-01\"}]}")).map (·.due) == [2]
-- Second Schedule heading 4, 2203.00.90: 60 % (to 18 Aug 2025): 10000 paid for 1 unit(s) at 5 % vol → 3232
#guard (R4.exciseCharges [{ good := .beer, name := "Excise clear beer (2203.00.90)", advBp := 6000, vatBp := 1600, statute := "Second Schedule heading 4, 2203.00.90: 60 % (to 18 Aug 2025)" }] [{ good := .beer, amount := 10000, quantity := 1000, abvBp := 500 }] []).map (·.due) == [3232]
-- Second Schedule heading 4, 2203.00.90: 50 % from 19 Aug 2025 (Customs and Excise (Amendment) Act No. 11 of 2025, App. I (c)): 10000 paid for 1 unit(s) at 5 % vol → 2873
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges [{ good := .beer, name := "Excise clear beer (2203.00.90)", advBp := 5000, vatBp := 1600, statute := "Second Schedule heading 4, 2203.00.90: 50 % from 19 Aug 2025 (Customs and Excise (Amendment) Act No. 11 of 2025, App. I (c))" }] [{ good := .beer, amount := 10000, quantity := 1000, abvBp := 500 }] []).map (·.due) == [2873]
-- Second Schedule heading 5, 22.04: 60 % (to 18 Aug 2025): 10000 paid for 1 unit(s) at 12 % vol → 3232
#guard (R4.exciseCharges [{ good := .wine, name := "Excise wine (22.04)", advBp := 6000, vatBp := 1600, statute := "Second Schedule heading 5, 22.04: 60 % (to 18 Aug 2025)" }] [{ good := .wine, amount := 10000, quantity := 1000, abvBp := 1200 }] []).map (·.due) == [3232]
-- Second Schedule heading 5, 22.04: 80 % from 19 Aug 2025 (Customs and Excise (Amendment) Act No. 11 of 2025, App. I (d)): 10000 paid for 1 unit(s) at 12 % vol → 3830
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges [{ good := .wine, name := "Excise wine (22.04)", advBp := 8000, vatBp := 1600, statute := "Second Schedule heading 5, 22.04: 80 % from 19 Aug 2025 (Customs and Excise (Amendment) Act No. 11 of 2025, App. I (d))" }] [{ good := .wine, amount := 10000, quantity := 1000, abvBp := 1200 }] []).map (·.due) == [3830]
-- Second Schedule heading 6, Ex.22.08: 60 % (to 18 Aug 2025): 10000 paid for 1 unit(s) at 40 % vol → 3232
#guard (R4.exciseCharges [{ good := .spirits, name := "Excise spirits (Ex.22.08)", advBp := 6000, vatBp := 1600, statute := "Second Schedule heading 6, Ex.22.08: 60 % (to 18 Aug 2025)" }] [{ good := .spirits, amount := 10000, quantity := 1000, abvBp := 4000 }] []).map (·.due) == [3232]
-- Second Schedule heading 6, Ex.22.08: 80 % from 19 Aug 2025 (Customs and Excise (Amendment) Act No. 11 of 2025, App. I (e)): 10000 paid for 1 unit(s) at 40 % vol → 3830
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (R4.exciseCharges [{ good := .spirits, name := "Excise spirits (Ex.22.08)", advBp := 8000, vatBp := 1600, statute := "Second Schedule heading 6, Ex.22.08: 80 % from 19 Aug 2025 (Customs and Excise (Amendment) Act No. 11 of 2025, App. I (e))" }] [{ good := .spirits, amount := 10000, quantity := 1000, abvBp := 4000 }] []).map (·.due) == [3830]
-- Second Schedule heading 9 (3) (a) (Act No. 24 of 2024): K2.34 per litre: 10000 paid for 1 unit(s) at 0 % vol → 2
#guard (R4.exciseCharges [{ good := .petrol, name := "Excise petroleum spirit (2710.12.10)", perUnitNum := 2340, perUnitDen := 1000, vatBp := 1600, statute := "Second Schedule heading 9 (3) (a) (Act No. 24 of 2024): K2.34 per litre" }] [{ good := .petrol, amount := 10000, quantity := 1000, abvBp := 0 }] []).map (·.due) == [2]

-- Diesel K0.75/ltr (1000 litres = 750 ZMW), cigarettes K452/mille (H1) / K750/mille (H2), electricity 3 %
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseRuleCharges [accisesD.getD 7 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"diesel\",\"amount\":30000,\"quantity\":1000000,\"date\":\"2025-01-01\"}]}")).map (·.due) == [750]
#guard (exciseRuleCharges [accisesD.getD 8 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":2000,\"quantity\":1000000,\"date\":\"2025-01-01\"}]}")).map (·.due) == [452]
#guard (exciseRuleCharges [accisesD.getD 9 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":2000,\"quantity\":1000000,\"date\":\"2025-08-19\"}]}")).map (·.due) == [750]
#guard (exciseRuleCharges [accisesD.getD 10 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"electricity\",\"amount\":10000,\"quantity\":1000,\"date\":\"2025-01-01\"}]}")).map (·.due) == [251]
#guard (exciseRuleCharges [accisesD.getD 11 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"communication\",\"amount\":13630,\"date\":\"2025-01-01\"}]}")).map (·.due) == [1750]
#guard (exciseRuleCharges [accisesD.getD 12 default] (excT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"heatingOil\",\"amount\":20000,\"quantity\":1000000,\"date\":\"2025-01-01\"}]}")).map (·.due) == [1050]
-- Non-alcoholic beverages (headings 1, 2, 3), opaque beer (heading 4(a)), cider (heading 5(3)), other tobacco (heading 7(3)-(4))
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (excise.run [] (excT "{\"id\":\"na1\",\"household\":{\"id\":\"na1\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"nonAlcoholic\",\"amount\":5000,\"quantity\":100000,\"date\":\"2025-01-01\"}]}") []).map (·.due) == [100]
#guard (excise.run [] (excT "{\"id\":\"na2\",\"household\":{\"id\":\"na2\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"nonAlcoholic\",\"amount\":5000,\"quantity\":100000,\"date\":\"2025-08-19\"}]}") []).map (·.due) == [200]
#guard (excise.run [] (excT "{\"id\":\"na3\",\"household\":{\"id\":\"na3\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"nonAlcoholic\",\"sub\":\"mineralWater\",\"amount\":5000,\"quantity\":100000,\"date\":\"2025-08-19\"}]}") []).map (·.due) == [100]
#guard (excise.run [] (excT "{\"id\":\"na4\",\"household\":{\"id\":\"na4\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"nonAlcoholic\",\"sub\":\"sweetenedWater\",\"amount\":5000,\"quantity\":100000,\"date\":\"2025-08-19\"}]}") []).map (·.due) == [30]
#guard (excise.run [] (excT "{\"id\":\"op1\",\"household\":{\"id\":\"op1\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"beer\",\"sub\":\"opaque\",\"amount\":5000,\"quantity\":100000,\"date\":\"2025-08-19\"}]}") []).map (·.due) == [25]
#guard (excise.run [] (excT "{\"id\":\"cid1\",\"household\":{\"id\":\"cid1\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"wine\",\"sub\":\"cider\",\"amount\":10000,\"date\":\"2025-08-19\"}]}") []).map (·.due) == [3232]
#guard (excise.run [] (excT "{\"id\":\"tob1\",\"household\":{\"id\":\"tob1\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":28420,\"massG\":1000,\"date\":\"2025-08-19\"}]}") []).map (·.due) == [14500]
#guard (excise.run [] (excT "{\"id\":\"tob2\",\"household\":{\"id\":\"tob2\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":1160,\"massG\":1000,\"date\":\"2025-01-01\"}]}") []).map (·.due) == [591]
#guard (excise.run [] (excT "{\"id\":\"tob3\",\"household\":{\"id\":\"tob3\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":1160,\"massG\":1000,\"date\":\"2025-08-19\"}]}") []).map (·.due) == [750]
#guard (excise.run [] (excT "{\"id\":\"tob4\",\"household\":{\"id\":\"tob4\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":500,\"quantity\":1000,\"date\":\"2025-01-01\"}]}") []).map (·.due) == [452]
#guard (excise.run [] (excT "{\"id\":\"tob5\",\"household\":{\"id\":\"tob5\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"sub\":\"nicotine\",\"amount\":28420,\"date\":\"2025-08-19\"}]}") []).map (·.due) == [14500]

/-- Airtime and electronic communications service excise (17.5 %) on payment flows (`flows.airtime`, `flows.telecomBills`).
Customs and Excise Act Cap. 322 s. 76B, Seventh Schedule para 2 (Act No. 25 of 2022 s. 14) & Eighth Schedule heading 1
(0000.11-19: Voice, SMS/MMS, Data, Other; Act 47/2016; confirmed verbatim in ZRA 2026 Customs Tariff Book p. 542,
PDF sha256 `4e625caf...`). Absent by default (`flows` absent => `[]`, `flowFamily_noFlows`). Unchanged in 2025 & 2026. -/
def telecomFlowLevies : List FlowLevy :=
  [ { flow := .airtime
      oecd := .excise
      tax := "Airtime excise duty (17.5 %)"
      rateNum := 175
      rateDen := 1000
      bearer := .consumer
      statute := "Customs and Excise Act Cap. 322 s. 76B, Seventh Schedule para 2 (Act No. 25 of 2022 s. 14) & Eighth Schedule heading 1 (0000.11-19; Act 47/2016; ZRA 2026 Customs Tariff Book p. 542, unchanged 2025 & 2026): 17.5 %" },
    { flow := .telecomBills
      oecd := .excise
      tax := "Electronic communications / telecom bills excise duty (17.5 %)"
      rateNum := 175
      rateDen := 1000
      bearer := .consumer
      statute := "Customs and Excise Act Cap. 322 s. 76B, Seventh Schedule para 2 (Act No. 25 of 2022 s. 14) & Eighth Schedule heading 1 (0000.11-19; Act 47/2016; ZRA 2026 Customs Tariff Book p. 542, unchanged 2025 & 2026): 17.5 %" } ]

def telecomFlows : Family :=
  flowFamily "5121 Airtime / electronic communications excise (flows)" telecomFlowLevies

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (telecomFlows.run [] (excT "{\"id\":\"f1\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40}]},\"flows\":{\"airtime\":10000}}") []).map (·.due) == [1750]
#guard (telecomFlows.run [] (excT "{\"id\":\"f2\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40}]},\"flows\":{\"telecomBills\":20000}}") []).map (·.due) == [3500]
#guard (telecomFlows.run [] (excT "{\"id\":\"f3\",\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40}]}}") []).map (·.due) == []

def consumptionNotes (g : CanonGlobal) : List String :=
  (if g.consumption.isEmpty then [] else
  ["VAT exempt/zero-rated classes & K800 000 statutory / >K400 000 voluntary registration threshold modelled per VAT Act Cap. 331 ss. 8 (1) (a) (Act 27/2023 s. 3), 28, VAT (Exemption) & (Zero-Rating) Orders (ZRA VAT Guide 2023 pp. 15-16 & VAT Liability Guide): medicines & books zero-rated; health, education, residential rent, financial, insurance (5 % IPL applies), and mains water (exempt 2025, zero-rated 2026) 0 % VAT; partial-scope groups (.food unprocessed staples vs processed, .transport >=14-seat buses/rail/air/ferry vs taxis/freight), commercial-property 16 % rent, and bottled water not separately distinguished",
   "alcohol & cigarette rates by date: 1 Jan-18 Aug 2025 clear beer/wine/spirits 60 %, cigarettes K452/mille (Act 24/2024); from 19 Aug 2025 Act No. 11 of 2025 App. I (c)-(f): clear beer 50 %, wine & spirits 80 %, cigarettes K750/mille (an undated line is taken for each window's share of the year)",
   "petrol K2.34/ltr (2710.12.10), diesel K0.75/ltr (2710.19.10), other fuel oils / heating oil K1.05/ltr (2710.19.20, Act 24/2024; domestic kerosene K0.54/ltr & VAT-exempt not separately distinguished), electrical energy 3 % (2716.00.00, Second Schedule), and airtime/electronic communications 17.5 % (Eighth Schedule heading 1, ZRA 2026 Tariff Book p. 542) modelled",
   "non-alcoholic beverages (juices 20.09 & aerated/sweetened drinks 2202.10.20/.91/.99 K1.00->K2.00/ltr from 19 Aug 2025 per Act 11/2025; sub mineralWater/bottledWater K1.00/ltr heading 2; sub sweetenedWater/stillWater K0.30/ltr heading 3 (1)), opaque beer K0.25/ltr (sub opaque, heading 4 (a)), cider 60 % (sub cider, heading 5 (3)), and other manufactured tobacco 145 % or K452->K750/kg (heading 7 (3), Act 11/2025; sub nicotine/heatedTobacco 145 % heading 7 (4)) modelled"])
  ++ flowNotes telecomFlowLevies g ++ recordLevyNotes insuranceDocLevies g

-- Fix 69 guards (2025 Second Schedule headings 8, 11, 12, 13; headings 16-17 not yet in force in 2025)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (excise.run [] (excT "{\"id\":\"cem25\",\"household\":{\"id\":\"cem25\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"other\",\"sub\":\"cement\",\"amount\":5000,\"quantity\":10000}]}") []).map (·.due) == [400]
#guard (excise.run [] (excT "{\"id\":\"cos25\",\"household\":{\"id\":\"cos25\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"other\",\"sub\":\"cosmetics\",\"amount\":13920}]}") []).map (·.due) == [2000]
#guard (excise.run [] (excT "{\"id\":\"bag25\",\"household\":{\"id\":\"bag25\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"other\",\"sub\":\"plasticBags\",\"amount\":15080}]}") []).map (·.due) == [3000]
#guard (excise.run [] (excT "{\"id\":\"ecig25\",\"household\":{\"id\":\"ecig25\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"sub\":\"ecigarettes\",\"amount\":28420}]}") []).map (·.due) == [14500]
#guard (excise.run [] (excT "{\"id\":\"arm25\",\"household\":{\"id\":\"arm25\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"other\",\"sub\":\"firearms\",\"amount\":15080}]}") []).map (·.due) == []

-- Fix 70 guards (2025 Second Schedule headings 9 (1)-(3) coal/coke/kerosene/whiteSpirit/LPG & heading 15 reconstituted milk)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (excise.run [] (excT "{\"id\":\"coal25\",\"household\":{\"id\":\"coal25\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"other\",\"sub\":\"coal\",\"amount\":12180}]}") []).map (·.due) == [500]
#guard (excise.run [] (excT "{\"id\":\"coke25\",\"household\":{\"id\":\"coke25\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"other\",\"sub\":\"coke\",\"amount\":12180}]}") []).map (·.due) == [500]
#guard (excise.run [] (excT "{\"id\":\"ws25\",\"household\":{\"id\":\"ws25\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"heatingOil\",\"sub\":\"whiteSpirit\",\"amount\":13340}]}") []).map (·.due) == [1500]
#guard (excise.run [] (excT "{\"id\":\"ker25\",\"household\":{\"id\":\"ker25\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"heatingOil\",\"sub\":\"kerosene\",\"amount\":10000,\"quantity\":100000}]}") []).map (·.due) == [54]
#guard (excise.run [] (excT "{\"id\":\"lpg25\",\"household\":{\"id\":\"lpg25\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"gas\",\"sub\":\"lpg\",\"amount\":10000,\"quantity\":100000}]}") []).map (·.due) == [54]
#guard (excise.run [] (excT "{\"id\":\"milk25\",\"household\":{\"id\":\"milk25\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"food\",\"sub\":\"reconstitutedMilk\",\"amount\":5000,\"quantity\":100000}]}") []).map (·.due) == [150]

end ZmGlobal

/- S1 13 Dec 2026: PwC Worldwide Tax Summaries, Zambia Corporate - Other taxes (last reviewed 25 Nov 2026; saved
law/secondary/pwc-corporate-other-taxes-2026-11-25.txt): "Zambia's VAT system operates at a standard rate of 16% on most goods and services". -/
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries Zambia Corporate - Other taxes, 2026)
#guard ZmGlobal.vatX.standard == 1600
