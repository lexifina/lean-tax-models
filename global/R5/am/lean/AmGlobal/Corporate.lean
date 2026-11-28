import TaxKernel.Global
import R5Common

/-!
# Armenia 2025: profit tax (շահութահարկ, 1200) and withholding on non-residents

Source: Tax Code ՀՕ-165-Ն as in force on 2025-07-01 (SHA-256 `01d07e859fa5...`;
`armenia-law.git` `code/109017/114.md` & `125.md` @ `2005a83b`, art. 114 identical in 2026 @ `7a25e132` blob
`e8a697f52dcd111ee3781b5912898fafc9434065`; official English text `arlis.am/en/acts/229632`).
* art. 125(1): residents and permanent establishments: «շահութահարկը հաշվարկվում է 18 տոկոս դրույքաչափով» (18 %).
* art. 125(4), non-residents without a permanent establishment: 1) insurance, reinsurance and freight 5 %;
  2) passive income (interest, royalties, rent) 10 %; 3.1) dividends 5 %; 5) other Armenian-source income 20 %.
* art. 114(1)(2), 2025 and 2026: «բանկ և վարկային կազմակերպություն չհամարվող սուբյեկտներից»
  limits interest from specified non-bank lenders, not debt principal. For ordinary borrowers:
  «սեփական կապիտալի դրական մեծության կրկնապատիկը» (twice positive year-end equity);
  for banks/credit organisations: «սեփական կապիտալի դրական մեծության իննապատիկը» (nine times).
  Listed international development organisations and publicly placed debt securities are excepted.
  These scoped interest limits are not represented by the kernel's general debt/equity parameter.
  Held official text: https://www.arlis.am/en/acts/229632, amended through 2025-12-17,
  SHA-256
  `ecf06b690138be362d2a12034bef33787c4c321002298f83d929f2b3bca60a25`.
  Armenian 2025-07-01 source SHA-256:
  `01d07e859fa5e2a01efee7a68e07b6f2387a6ac95493e2dea1544dce7039fcd6`.
* art. 254-263: the turnover tax regime (elective, turnover up to 115 million) is not modelled.
-/

namespace AmGlobal
open TaxKernel TaxKernel.Global R5Common

-- Tax Code art. 114(1)(2): no general debt-principal/equity limit (2025 and 2026).
def profitTax : CorpRegime := { name := "Շահութահարկ", sched := Schedule.flat 1800 }

def whtNonResident : Wht :=
  { name := "Շահութահարկ (ոչ ռեզիդենտ, աղբյուրից)",
    rules := [{ kind := .dividend, rateBp := 500, statute := "Tax Code art. 125(4)(3.1) (5 %)" },
              { kind := .interest, rateBp := 1000, statute := "Tax Code art. 125(4)(2) passive income (10 %)" },
              { kind := .royalty, rateBp := 1000, statute := "Tax Code art. 125(4)(2) passive income (10 %)" },
              { kind := .rent, rateBp := 1000, statute := "Tax Code art. 125(4)(2) passive income (10 %)" },
              { kind := .services, rateBp := 2000, statute := "Tax Code art. 125(4)(5) other income (20 %)" },
              { kind := .other, rateBp := 2000, statute := "Tax Code art. 125(4)(5) other income (20 %)" }] }

def corporate : Family :=
  corpFamily "1200 շահութահարկ" (fun _ => profitTax) (fun _ => "Tax Code art. 125(1) (18 %); art. 114 scoped interest limits not modelled") whtNonResident

def corporateUnsupported (g : CanonGlobal) : List String :=
  corpInputsUnread g true false false true
  ++ (if g.entity == .company && (g.company.debt != 0 || g.company.interestExpense != 0) then
        ["Tax Code art. 114: lender class, interest-rate limits and interest/equity limits not modelled; no interest adjustment computed"] else [])
  ++ (if g.entity == .company && g.company.flags.contains "turnoverTax" then ["turnover tax regime (art. 254-263) not modelled"] else [])

#guard profitTax.citTax { profit := 1000000 } == 180000
-- Art. 114(1)(2): debt principal alone does not establish excess interest.
#guard profitTax.interestDisallowed { profit := 0, interestExpense := 30, debt := 300, equity := 100 } == 0
#guard whtNonResident.amount { kind := .dividend, amount := 1000000 } == 50000
#guard whtNonResident.amount { kind := .royalty, amount := 1000000 } == 100000

end AmGlobal
