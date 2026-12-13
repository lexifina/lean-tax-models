import TaxKernel.Global
import R5Common

/-!
# Sudan 2025: business profits tax of companies (1200)

The Income Tax Act, 1986, Ministry of Justice English consolidation (amendment footnotes up to Act No 34 of 2015;
`law/sd_income_tax_act_1986_moj_en.txt`, copied from the SSA build's folder), s. 29(1): business profits are taxed at the rates of Schedule III, Sector (A). Schedule III Sector (A)(c):
(1) agricultural companies (animals and plants, poultry, dairy) zero; (2) private and public companies (banks, insurers,
fund-investment and mining companies, and sellers of petrol and gas direct to consumers) 15 % of net income; (3) industrial companies
10 %; (4) oil and gas exploration, production and distribution companies and petroleum service sub-contractors 35 %;
(5) cigarettes and tobacco companies 30 %; (6) communication companies (not computed);
(7) banks 30 % (Act 4/2012, Act 34/2015).
For telecom, the May 2017 MoJ Arabic Income Tax Act consolidation, Schedule III(A)(c)(6) (Act 25/2013),
reads «شركات الاتصالات 5ر2% من إجمالي الدخل» (gross income), while the held English text says net income.
This historical provision does not verify the applicable base or rate for 2025 or 2026.
The Income Tax Amendment Act 2022 §2(6)(b) changes Schedule III(A)(c)(1) and delegates agricultural
classification to the Secretary General. The applicable classifications and rates are unread for both
2025 and 2026, so agricultural companies do not use the historic exemption or the ordinary tariff.
Flags computed from the 2015 consolidation: `industrial` 10 %, `oil` 35 %, `tobacco` 30 %, `bank` 30 %, otherwise 15 %.
**Grade B** for the remaining computed rates: the consolidation stops at 2015; the later Finance Acts were not read.
-/

namespace SdGlobal
open TaxKernel TaxKernel.Global R5Common

def bptRate (co : Company) : Option Int :=
  let f := fun s => co.flags.contains s
  if f "agriculture" || f "telecom" then none
  else if f "oil" then some 3500 else if f "tobacco" || f "bank" then some 3000
  else if f "industrial" then some 1000 else some 1500

def bpt (co : Company) (rate : Int) : Int := divR .down (pos (co.profit + co.addBacks - co.exemptIncome) * rate) 10000

def corporate : Family :=
  { name := "1200 Business profits tax", covers := [.cit],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      let co := g.company
      match bptRate co with
      | none => []
      | some rate =>
        [charge .cit "Business profits tax" (pos (co.profit + co.addBacks - co.exemptIncome)) id (fun _ => bpt co rate)
          (statute := s!"Income Tax Act 1986 s. 29(1), Schedule III Sector (A)(c) ({rate / 100} %)")] }

def corporateUnsupported (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  corpInputsUnread g true true true true
  ++ (if g.company.flags.contains "agriculture" then
      ["agricultural business profits: applicable classification and rate not verified"] else [])
  ++ (if g.company.flags.contains "telecom" then
      ["telecom business profits tax (Income Tax Act Schedule III(A)(c)(6)): the applicable rate and tax base for 2025 and 2026 are not verified; no charge is computed"] else [])
  ++ ["business profits tax: Finance Acts after 2015 not read (rates as consolidated to Act 34/2015)"]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard bptRate { flags := ["agriculture"] } == none
#guard (bptRate {}).map (bpt { profit := 1000000 }) == some 150000
#guard (bptRate { flags := ["industrial"] }).map (bpt { profit := 1000000 }) == some 100000
#guard (bptRate { flags := ["oil"] }).map (bpt { profit := 1000000 }) == some 350000

-- provenance: statute (ITA 1986 Schedule III Sector (A)(c), 2015 consolidation: tobacco and banks 30 %; 30 % x 1,234,567 = 370,370.1, rounded down 370,370)
#guard (bptRate { flags := ["tobacco"] }).map (bpt { profit := 1234567 }) == some 370370
#guard (bptRate { flags := ["bank"] }).map (bpt { profit := 1234567 }) == some 370370

end SdGlobal
