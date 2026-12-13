import TaxKernel.Global
import R5Common
import TaxKernel.WellFormed

/-!
# Armenia 2025: profit tax (շահութահարկ, 1200) and withholding on non-residents

Source: Tax Code ՀՕ-165-Ն as in force on 2025-07-01 (`law/gl_cit_2025-07-01.txt`, SHA-256 `01d07e859fa5...`;
`armenia-law.git` `code/109017/114.md` & `125.md` @ `2005a83b`, art. 114 identical in 2026 @ `7a25e132` blob
`e8a697f52dcd111ee3781b5912898fafc9434065`; official English text `arlis.am/en/acts/229632`, `law/am_tc_en_arlis229632.txt`).
* art. 125(1): residents and permanent establishments: «շահութահարկը հաշվարկվում է 18 տոկոս դրույքաչափով» (18 %).
* art. 125(4), non-residents without a permanent establishment: 1) insurance, reinsurance and freight 5 %;
  2) passive income (interest, royalties, rent) 10 %; 3.1) dividends 5 %; 5) other Armenian-source income 20 %.
* art. 114(1): interest deduction limits (in force in 2025 and 2026; baseline `thinCapPct := 200` retained pending
  scoped non-bank interest-vs-2×equity engine support, see `owners/AM/REFEREE_NOTES.md`).
* art. 254-263: the turnover tax regime (elective, turnover up to 115 million) is not modelled.
-/

namespace AmGlobal
open TaxKernel TaxKernel.Global R5Common

def profitTax : CorpRegime := { name := "Շահութահարկ", sched := Schedule.flat 1800, thinCapPct := 200 }

-- provenance: property (well-formedness of the parameter record)
theorem profitTax_valid : TaxKernel.Global.CorpRegime.wf profitTax = true := by decide

def whtNonResident : Wht :=
  { name := "Շահութահարկ (ոչ ռեզիդենտ, աղբյուրից)",
    rules := [{ kind := .dividend, rateBp := 500, statute := "Tax Code art. 125(4)(3.1) (5 %)" },
              { kind := .interest, rateBp := 1000, statute := "Tax Code art. 125(4)(2) passive income (10 %)" },
              { kind := .royalty, rateBp := 1000, statute := "Tax Code art. 125(4)(2) passive income (10 %)" },
              { kind := .rent, rateBp := 1000, statute := "Tax Code art. 125(4)(2) passive income (10 %)" },
              { kind := .services, rateBp := 2000, statute := "Tax Code art. 125(4)(5) other income (20 %)" },
              { kind := .other, rateBp := 2000, statute := "Tax Code art. 125(4)(5) other income (20 %)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem whtNonResident_valid : TaxKernel.Global.Wht.wf whtNonResident = true := by decide

def corporate : Family :=
  corpFamily "1200 շահութահարկ" (fun _ => profitTax) (fun _ => "Tax Code art. 125(1) (18 %), art. 114 (thin cap 2 × equity)") whtNonResident

def corporateUnsupported (g : CanonGlobal) : List String :=
  corpInputsUnread g true false false true
  ++ (if g.entity == .company && g.company.flags.contains "turnoverTax" then ["turnover tax regime (art. 254-263) not modelled"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard profitTax.citTax { profit := 1000000 } == 180000
#guard profitTax.interestDisallowed { profit := 0, interestExpense := 30, debt := 300, equity := 100 } == 10
#guard whtNonResident.amount { kind := .dividend, amount := 1000000 } == 50000
#guard whtNonResident.amount { kind := .royalty, amount := 1000000 } == 100000

end AmGlobal

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/am_tc_en_arlis229632.txt: "spect to the tax base formed with regard to the incomes attributed to the permanent establishment), the profit tax shall be calculated at the rate of 18 percent, except for the cases prescri", quoted): 18 % of the profit; a company with profit 1,000,000 / 10,000,000 and no other item owes 180,000 / 1,800,000
#guard AmGlobal.profitTax.citTax { profit := 1000000, turnover := 0 } == 180000
#guard AmGlobal.profitTax.citTax { profit := 10000000, turnover := 0 } == 1800000
-- B3 statute tests: end
