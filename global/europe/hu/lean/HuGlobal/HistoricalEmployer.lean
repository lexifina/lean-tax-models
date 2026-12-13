import HuGlobal.Model
import TaxKernel.Global2
import TaxKernel.WellFormed

/-!
# Hungary ordinary employer social-contribution tax, 2022, 2023, 2024
National law, no subnational figure.
Official National Legislation Database: 2018. évi LII. törvény.
Every in-force redaction across each historical year read separately:
https://njt.jog.gov.hu/jogszabaly/2018-52-00-00.16 (2022.01.01.)
SHA256 30a1e0ec4a21d035ee59cead59beaee983e37e5289ca558bcc4776de6a8460a4
https://njt.jog.gov.hu/jogszabaly/2018-52-00-00.17 (2022.07.28.)
SHA256 069a21a3b164a1029575a49616d71794a7165c6f87903af9fb173c4a132cba39
https://njt.jog.gov.hu/jogszabaly/2018-52-00-00.18 (2022.08.26.)
SHA256 d65bcfce9476b66561c6ebc488a3aeb47659811584f3e0b6ca09259fc09b79e0
https://njt.jog.gov.hu/jogszabaly/2018-52-00-00.19 (2022.09.01.)
SHA256 77fd8f146253ca91fb42cd9f3007f01b1b06d2f4fda735ee72bb69c262f85142
https://njt.jog.gov.hu/jogszabaly/2018-52-00-00.21 (2023.01.01.)
SHA256 0ba9c2dfaac05752fc4823cb633d717ce6454c000ad5dec49a16951ffb92a053
https://njt.jog.gov.hu/jogszabaly/2018-52-00-00.22 (2023.05.15.)
SHA256 f71ce922948f677ac3c27e37e74553b58c1d2db5fe408e6738f44e7cf172e308
https://njt.jog.gov.hu/jogszabaly/2018-52-00-00.25 (2023.07.15.)
SHA256 2db433cca090179a22f6183ba3c785aa042863c80728e222afab874389811491
https://njt.jog.gov.hu/jogszabaly/2018-52-00-00.26 (2023.08.01.)
SHA256 877277fb5676d7aa52f6fd851f4d99120bad59b0945eb4e949ce99b709fd204f
https://njt.jog.gov.hu/jogszabaly/2018-52-00-00.27 (2023.08.14.)
SHA256 3e64f1d6c15097275e4265a61a418a10b59bb951e9bddb7d78eda178ef1a9111
https://njt.jog.gov.hu/jogszabaly/2018-52-00-00.23 (2023.09.01.)
SHA256 9a3746c7be323beee020abf63e7409ec1193550396396c956fccefa950be7b1c
https://njt.jog.gov.hu/jogszabaly/2018-52-00-00.29 (2023.12.01.)
SHA256 74a5159635c12beb39cd76dbe37343bfb988f96321642f9e05db169fea7c88c0
https://njt.jog.gov.hu/jogszabaly/2018-52-00-00.28 (2023.12.31.)
SHA256 37acf9a43601a23083c80a1ac3438bb69ff0e8eaf7418c3fdd56c7b5f68b1f42
https://njt.jog.gov.hu/jogszabaly/2018-52-00-00.24 (2024.01.01.)
SHA256 684b910964249916ab0a2426aade1f44ed727ba371285dda1bf0b0c75c902892
https://njt.jog.gov.hu/jogszabaly/2018-52-00-00.30 (2024.01.02.)
SHA256 ea62de1a8e2541ae500e23ac9bb2d90482c89908b598d03dc37e33356055dc38
https://njt.jog.gov.hu/jogszabaly/2018-52-00-00.31 (2024.08.01.)
SHA256 b102b83857bfdf0a2e787e421b53815825759fa599c81799419050fa04576034

Section2(1), unchanged in EACH of those15states:
"Az adó mértéke az adóalap 13 százaléka" (13%, all2022/2023/2024).
Section2(2): "Az 1. § (5) bekezdés a)–e) pontja esetében" limits the
capital-income upper limit; it does not cap ordinary wage tax under1(1).
Section1(1): "összevont adóalapba tartozó ... jövedelem után".
Section1(10): "az adó alapja ... megegyezik a társadalombiztosítási
járulék alapjával (ide nem értve a felszolgálási díjat)".
Section3(1): "Adó fizetésére kötelezett az a személy, aki az Szja tv.
szerint nem önálló tevékenységből származó jövedelmet juttat".
Section2(3): "csökkentve ... adókedvezmények összegével".
Section5 lists status/payment and foreign-insurance exclusions.

huEmployerOrdinaryAnnualBase=true confirms each adult's wages are the final
ordinary employee employer-tax base under1(1),(10), after any required minimum
assessment, excluding service charges, exempt status/payments and foreign
coverage, and with no applicable employer allowance under2(3).
The rate and absence of ordinary-wage ceiling are modelled. Those base/status
conditions are declared inputs, not inferred from a referee amount.
huPensioner, huEmployerForeignInsurance or huEmployerAllowance=true declares
a case outside this profile; companies are not modelled in this module.
Minimum-base determination and particular allowance calculations are not
modelled; no indexed minimum amount is copied into a historical year.
No payroll-tax absence is asserted. Historical other global families/PIT
remain unread; legacy historical PIT output is unchanged.
2025/2026 sources and dated models remain unchanged. Independently read
2025redactions32/33/34/36 and2026redactions35/37/38 have the same2(1)13%
ordinary rate;1/3/5 conditions differ in2026, so they are not copied back.
Exact full quoted sections/date-selector metadata and version hashes are
held in household/nc1/sources/hu_dated_sections_read.json.
Annual whole-currency amounts use the existing kernel integer convention.
-/
namespace HuGlobal.HistoricalEmployer
open TaxKernel TaxKernel.Global

/-- Szocho tv.2(1): "az adóalap 13 százaléka", each2022/2023/2024;
2(2) upper limit only for1(5)(a-e), not ordinary wage base1(1). -/
def contribution : Contribution :=
  { name := "Szociális hozzájárulási adó", sched := Schedule.flat 1300, ceiling := -1 }

-- provenance: property (well-formedness of the parameter record)
theorem contribution_valid : TaxKernel.Contribution.wf contribution = true := by decide

def outsideProfile (g : CanonGlobal) : Bool :=
  !(g.household.bool? "huEmployerOrdinaryAnnualBase").getD false ||
  g.entity == .company ||
  (g.household.bool? "huPensioner").getD false ||
  (g.household.bool? "huEmployerForeignInsurance").getD false ||
  (g.household.bool? "huEmployerAllowance").getD false

def charges (y : Nat) (g : CanonGlobal) : List Charge :=
  if outsideProfile g then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).map fun (a, i) =>
    charge .sscEmployer contribution.name a.wages id contribution.amount
      (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
      (statute := s!"2018.LII.tv.1(1),(10),2(1)-(3),3(1),5; {y} official redactions: final ordinary employee base, 13%, no ordinary-wage ceiling, no employer allowance")

def family (y : Nat) : Family :=
  { name := "2200 ordinary employer social-contribution tax", covers := [.sscEmployer],
    run := fun _ g _ => charges y g }

def profileNotes (g : CanonGlobal) : List String :=
  if outsideProfile g then
    ["2200 employer social-contribution tax: historical final ordinary employee-base profile not declared or company/pensioner/foreign insurance/employer allowance declared (grade C)"]
  else ["Historical employer tax: final ordinary employee base declared; minimum-base calculation, specific exemptions/allowances and other payroll quantities not modelled"]

def plan (y : Nat) : YearPlan :=
  { year := y,
    families := fun n => if n == "2200/3000 employer contributions" then .replace [family y] else .unknown,
    keepUnsupported := false,
    unsupported := fun _ g => profileNotes g,
    notes := [s!"{y}: ordinary employer wage-tax family only; official dated Szocho provisions read, other global families/PIT unread"] }

def dated (d : DatedModel) : DatedModel :=
  { d with years := d.years ++ ([2022, 2023, 2024].map fun y => HuGlobal.model.forYear (plan y)) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard contribution.amount 50000 == 6500
#guard contribution.amount 200000 == 26000
#guard contribution.amount 100000000 == 13000000
#guard (plan 2022).year == 2022
#guard (plan 2023).year == 2023
#guard (plan 2024).year == 2024
end HuGlobal.HistoricalEmployer

-- B3 social statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/szocho.txt: "ik a társadalombiztosítási járulék alapjával (ide nem értve a felszolgálási díjat). 2. Az adó mértéke és fizetendő összege 2. § (1) * Az adó mértéke az adóalap 13 százaléka, az 1. § (4) bekezdésben fo", quoted; szocho 13 %): earnings 10,000 and 50,000, below any ceiling, bear 1,300 and 6,500
#guard HuGlobal.HistoricalEmployer.contribution.amount 10000 == 1300
#guard HuGlobal.HistoricalEmployer.contribution.amount 50000 == 6500
-- B3 social statute tests: end
