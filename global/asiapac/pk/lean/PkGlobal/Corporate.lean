import PkGlobal.Pit

/-!
# Pakistan, tax year 2026 (1 July 2025 - 30 June 2026): company income tax, super tax, dividend tax (1200)

Source: Income Tax Ordinance 2001, FBR Income Tax Manual Part I "AMENDED UPTO 31st JULY, 2025"
(the 1.x PK model uses the same tax year, 2026).
* **First Schedule Part I Division II** (Table substituted by the Income Tax (Amendment) Act 2025): banking company "Tax Year
  2025 44% / Tax Year 2026 43% / 2027 and onwards 42%"; "Small Company 20%"; "Any other company 29%" (flags `bank`,
  `smallCompany`; the s. 2 (59A) small-company test is the company's flag).
* **s. 4C + Division IIB** (Finance Act 2025, column for tax year 2026): super tax as a rate of the whole income: the 1.x
  model's `superTax` (≤ 150 m 0 %; to 200 m 1 %; 250 m 1.5 %; 300 m 2.5 %; 350 m 3.5 %; 400 m 5.5 %; 500 m 7.5 %; above 10 %).
* **s. 5 + Division III (b)** (Finance Act 2025): dividends 15 % (paid abroad: withheld, s. 150).

**Session 11 (year in force).** Calendar 2025 straddles tax year 2025 (to 30 June 2025, Finance Act 2024) and tax year 2026
(from 1 July 2025, Finance Act 2025). Compared in the FBR consolidations "AMENDED UPTO 30.06.2024"
and "AMENDED UPTO 31st JULY, 2025":
* unchanged: Division II "Any other company 29%", "Small Company 20%"; Division III (b) 15 % (FA 2024 and FA 2025 texts:
  only the mutual-fund cases moved, to (ba)); Division IV 15 % of royalties and fees for technical services; Part III
  Division II (2) 20 %.
* changed: Division II banking company "Tax Year 2025 44% / Tax Year 2026 43%" (Income Tax (Amendment) Act 2025); Division
  IIB column "For tax year 2023, 2024 and 2025" 0 / 1 / 2 / 3 / 4 / 6 / 8 / 10 % against "2026 and onwards" 0 / 1 / 1.5 / 2.5
  / 3.5 / 5.5 / 7.5 / 10 % (Finance Act 2025). Both are applied to the year's income by days: 181/365 at the tax year 2025
  rate, 184/365 at the tax year 2026 rate (a company whose accounts follow the calendar year has a special tax year,
  s. 74 (3): not modelled, flagged).
-/

namespace PkGlobal.Corporate
open TaxKernel TaxKernel.Global

/-- The rate by the company's flags (sector), else the general rate. -/
def rateOf (co : Company) : Int := if co.flags.contains "bank" then 4300 else if co.flags.contains "smallCompany" then 2000 else 2900

/- ITO 2001 Second Schedule Part I clause (103A) read with s. 59AA(1),(3):
"Any income derived from inter-corporate dividend within the group companies entitled to group taxation under section
59AA subject to the condition that return of the group has been filed for the tax year."
s. 59AA(1): "Holding companies and subsidiary companies of 100% owned group may opt to be taxed as one fiscal unit."
s. 59AA(3): "The group taxation shall be restricted to companies locally incorporated under the Companies Act, 2017."
FBR ITO 2001 amended upto 31.07.2025 (TY 2026, key 2025), SHA-256 87e66ffa..., pp. 113-114 & 587;
amended upto 30.06.2026 (TY 2027, key 2026), SHA-256 1b611d31..., pp. 114 & 604.
Condition status: 100% ownership modelled (participationMinBp := 10000); domestic payer modelled for composer domestic
flows; irrevocable option s. 59AA(2), SECP designation s. 59AA(5), and group return filing not modelled (flagged). -/
/-- ITO s. 113(1)-(3), federal Pakistan, tax years 2026 and 2027:
"This section shall apply to a resident company" (also a non-resident PE);
"instead of the actual tax payable"; s. 4C and final tax do not meet this floor.
Division IX row 4: "In all other cases" / "1.25%". Rows 1/2/3: 0.75%/0.5%/0.25%.
The pharmaceutical/FMCG/cigarette distributor entry is omitted by Finance Act 2026.
Declared sector flags include the full registration/integration/industry conditions.
s113Clause11AExempt declares all relevant turnover exempt under Second Schedule
Part IV (11A); fourteenthScheduleSME declares the full SME qualification (rule 7).
FBR 31.07.2025 TY2026, https://download1.fbr.gov.pk/Docs/2025881983148210Income-Tax-Ordinance,-2001-Amended-upto-31.07.2025.pdf,
SHA256 3eb83defefad0930b5d35dbbf6f3961f967a9330114f70058dac2f096a0b6812;
FBR 30.06.2026 TY2027, https://download1.fbr.gov.pk/Docs/2026724177725705IncomeTaxOrdinanace2001.pdf,
SHA256 1b611d31c667107a65d3d47a97e163df2ee8ba403952930f527db11d40b32c8b. -/
def minimum113Rate (later : Bool) (co : Company) : Int :=
  let has (xs : List String) := xs.any co.flags.contains
  if has ["nonResidentNoPE", "s113Clause11AExempt", "fourteenthScheduleSME"] then 0
  else if has ["pakistanInternationalAirlines", "poultryIndustry"] ||
      (has ["suiSouthernGasCompany", "suiNorthernGasPipelines"] && co.turnover > 1000000000) then 75
  else if has ["oilRefinery", "oilMarketingCompany", "registeredMotorcycleDealer"] then 50
  else if has ["registeredPetroleumAgentDistributor", "riceMillOrDealer", "integratedTier1FMCGRetailer",
      "ecommerceSupplies", "usedVehicleTrader", "flourMill"] ||
      (!later && has ["pharmaFMCGCigaretteDistributor"]) then 25
  else 125

/-- s.113(3): "exclusive of Sales Tax and Federal Excise duty or any trade discounts
shown on invoices"; excludes receipts assessed as final discharge. company.turnover
is the declared statutory business turnover unless the listed amounts are included.
An explicit s113Turnover gives the complete statutory aggregate, including AOP shares. -/
def minimum113Company (g : CanonGlobal) : Company :=
  let raw := (g.raw.getObjVal? "company").toOption.getD g.raw
  let net := g.company.turnover - pos (intField raw "salesTaxInTurnover")
    - pos (intField raw "federalExciseInTurnover") - pos (intField raw "invoiceDiscountsInTurnover")
    - pos (intField raw "finalAssessedReceiptsInTurnover")
  { g.company with turnover := pos ((raw.getObjValAs? Int "s113Turnover").toOption.getD net) }

/-- s.113(2)(b): current payment is max(ordinary, minimum), independent of s.4C;
s.219 rounds to nearest rupee. s.113(2)(c) future carry-forward is not applied here. -/
def minimum113Charge (g : CanonGlobal) (regular : Charge) (later : Bool := false) : Charge :=
  let co := minimum113Company g
  let minimum := divR .halfUp (minimum113Rate later co * co.turnover) BP
  let statute := regular.statute ++ "; ITO s.113(1)-(3), First Schedule Part I Division IX: current payment is the higher of ordinary tax and statutory turnover minimum (ordinary 1.25%); s.4C/final-tax charges excluded; s.219 whole-rupee rounding"
  -- s.113(2)(a): "aggregate ... turnover ... shall be treated as the income";
  -- s.113(1)(d): credits cannot reduce the current payment below that minimum.
  if minimum > regular.due then
    { regular with
      base := co.turnover
      relieved := co.turnover
      gross := minimum
      credit := 0
      due := minimum
      statute := statute }
  else { regular with statute := statute }

-- s.113(1)(d), (2)(a)-(b): full ordinary credit leaves the current turnover payment.
def minimum113CreditExample : Charge :=
  minimum113Charge
    { (default : CanonGlobal) with
      entity := .company
      company := { turnover := 41000000, profit := 1000000 } }
    { oecd := .cit
      tax := "Income tax on companies"
      base := 1000000
      relieved := 1000000
      gross := 290000
      credit := 290000
      due := 0 }
#guard minimum113CreditExample.due = 512500
#guard minimum113CreditExample.due == minimum113CreditExample.gross - minimum113CreditExample.credit

def minimum113Notes (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  ["ITO113: company.turnover is statutory business turnover; salesTaxInTurnover, federalExciseInTurnover, invoiceDiscountsInTurnover and finalAssessedReceiptsInTurnover exclude included amounts, or s113Turnover declares the complete aggregate including AOP shares. Residence/PE and sector conditions are declared facts; s113Clause11AExempt declares full applicable-turnover exemption and fourteenthScheduleSME full SME qualification. Mixed-sector apportionment, automatic exemption eligibility and s113(2)(c) two-year excess carry-forward are not calculated; ordinary current minimum is applied without a confirmation flag."]

def cit (co : Company) : CorpRegime :=
  { name := "Income tax on companies",
    sched := Schedule.flat (rateOf co),
    participationBp := 10000,
    participationMinBp := 10000 }

def citStatute : String := "Income Tax Ordinance 2001 First Schedule Part I Division II (Income Tax (Amendment) Act 2025: banking company tax year 2025 44 % (difference charged separately for 1 Jan - 30 Jun 2025), tax year 2026 43 %; small company 20 %, any other company 29 % in both tax years)"

def wht : Wht :=
  { name := "Tax on dividends and on payments to non-residents (s. 5, s. 6, s. 150, s. 152)", rules := [
      { kind := .dividend, rateBp := 1500, statute := "ITO 2001 s. 5, First Schedule Part I Division III (b) (15 %, Finance Act 2025)" },
      { kind := .royalty, rateBp := 1500, statute := "ITO 2001 s. 6, s. 152 (1), First Schedule Part I Division IV (15 %, Finance Act 2022)" },
      { kind := .services, rateBp := 1500, statute := "ITO 2001 s. 6, s. 152 (1): fees for technical services, First Schedule Part I Division IV (15 %)" },
      { kind := .interest, rateBp := 1000, statute := "ITO 2001 s. 152 (2), Second Schedule Part II clause (5A): non-resident profit on debt, no permanent establishment, 10 % gross; exempt account categories not computed" }] }

/-- s. 4C super tax on high earning persons (First Schedule Part I Division IIB as substituted by the Finance Act 2025,
column for tax year 2026): the 1.x model's own function `superTax` (a rate of the whole income by band), on the company's
taxable income (income under s. 4C taken as taxable income). -/
def superTaxCharge (co : Company) : Charge :=
  let ti := (cit co).taxableProfit co
  charge .cit "Super tax (s. 4C)" ti id (fun x => PkTax.superTax x) (statute := "ITO 2001 s. 4C, First Schedule Part I Division IIB (Finance Act 2025)")

/-- Division IIB, column "For tax year 2023, 2024 and 2025" (FBR consolidation to 31.07.2025, footnote text of the Table
substituted by the Finance Act 2025; the 30.06.2024 consolidation column "2023 and onwards" is the same). -/
def superTaxRate25 (inc : Int) : Int :=
  if inc ≤ 150000000 then 0 else if inc ≤ 200000000 then 100 else if inc ≤ 250000000 then 200
  else if inc ≤ 300000000 then 300 else if inc ≤ 350000000 then 400 else if inc ≤ 400000000 then 600
  else if inc ≤ 500000000 then 800 else 1000
def superTax25 (inc : Int) : Int := divR .halfUp (superTaxRate25 inc * pos inc) BP
/-- Calendar 2025: 181 days of tax year 2025 (1 Jan - 30 Jun 2025) and 184 days of tax year 2026 (1 Jul - 31 Dec 2025). -/
def split25 (ty25 ty26 : Int) : Int := divR .halfUp (181 * ty25 + 184 * ty26) 365
/-- s. 4C super tax, split at 1 July 2025: tax year 2025 column on 181/365, tax year 2026 column (the 1.x `superTax`) on 184/365. -/
def superTaxSplit (co : Company) : Charge :=
  let ti := (cit co).taxableProfit co
  charge .cit "Super tax (s. 4C), tax year 2025 rates to 30 June and tax year 2026 rates from 1 July 2025 (by days)" ti id
    (fun x => split25 (superTax25 x) (PkTax.superTax x))
    (statute := "ITO 2001 s. 4C, First Schedule Part I Division IIB: column for tax years 2023-2025 (to 30 June 2025) and for tax year 2026 (Finance Act 2025, from 1 July 2025)")
/-- Banking company: Division II "Tax Year 2025 44%" for 1 Jan - 30 Jun 2025 against the 43 % of tax year 2026 charged by
`cit`: the difference, 1 % on 181/365 of the taxable income. -/
def bankTy25 (co : Company) : List Charge :=
  if !co.flags.contains "bank" then [] else
  let ti := (cit co).taxableProfit co
  [charge .cit "Banking company: tax year 2025 rate 44 % for 1 Jan - 30 Jun 2025 (1 % above the 43 % of tax year 2026, on 181/365)" ti id
    (fun x => divR .halfUp (181 * 100 * pos x) (365 * BP))
    (statute := "ITO 2001 First Schedule Part I Division II (Table substituted by the Income Tax (Amendment) Act 2025): banking company tax year 2025 44 %, tax year 2026 43 %")]

def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       [minimum113Charge g ((cit g.company).citCharge g.company citStatute)]
       ++ wht.charges g.company
       ++ [superTaxSplit g.company]
       ++ bankTy25 g.company }]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  minimum113Notes g ++ ["alternative corporate tax (s. 113C) is not modelled"]
  ++ (if true then ["calendar 2025 split by days between tax year 2025 (181/365) and tax year 2026 (184/365) for the bank rate and the s. 4C super tax; a special tax year (s. 74 (3)) is not modelled"] else [])
  ++ (if !g.company.paymentsAbroad.isEmpty then ["Non-resident debt interest assumes no Pakistan permanent establishment and no exempt account under Second Schedule Part I clauses (78)/(79); account-specific exemptions, tax-status adjustments and sukuk returns are not separately computed" ] else [])
  ++ (if g.company.dividendsReceived > 0 && g.company.participationBp ≥ 10000 then ["Inter-corporate dividend exemption (ITO 2001 Second Schedule Part I clause (103A), s. 59AA) assumes locally incorporated companies in a 100% owned group that irrevocably opted for group taxation, hold SECP group designation, and filed the group return"] else [])

#guard (cit { profit := 1000000 }).citTax { profit := 1000000 } == 290000
#guard (cit { profit := 5000000, dividendsReceived := 1000000, participationBp := 10000 }).citTax { profit := 5000000, dividendsReceived := 1000000, participationBp := 10000 } == 1160000
#guard (cit { profit := 5000000, dividendsReceived := 1000000, participationBp := 9999 }).citTax { profit := 5000000, dividendsReceived := 1000000, participationBp := 9999 } == 1450000
#guard (cit { profit := 1000000, flags := ["bank"] }).citTax { profit := 1000000 } == 430000
#guard wht.amount { kind := .dividend, amount := 1000 } == 150
#guard wht.amount { kind := .royalty, amount := 1000 } == 150
#guard wht.amount { kind := .interest, amount := 1000 } == 100
#guard wht.amount { kind := .interest, amount := 1000, toCompany := false } == 100
#guard (superTaxSplit { profit := 160000000 }).due == 1600000
#guard (superTaxSplit { profit := 150000000 }).due == 0
#guard (superTaxSplit { profit := 450000000 }).due == 34865753
#guard (superTaxSplit { profit := 600000000 }).due == 60000000
#guard (bankTy25 { profit := 1000000, flags := ["bank"] }).map (·.due) == [4959]
#guard (bankTy25 { profit := 1000000 }).length == 0

end PkGlobal.Corporate
