import TaxKernel.World

/-!
# DPRK household PIT baseline; force for both modeled years is unverified

Official source: the Korean-government Unification Legal Database record for the Socialist Constitution (record nttId 235),
with the latest listed attachment revised 2023-09-26/27. Article 25 states: 세금이 없어진 우리 나라에서 늘어나는
사회의 물질적부는 전적으로 근로자들의 복리증진에 돌려진다. The record was modified in 2025 but does not certify
that this version remained in force in 2025 or 2026. Article 25 does not specify taxpayer classes or income types.

A separate official tax-law copy consolidated through 2020-10-08 (record nttId 1462) applies to foreign-invested
enterprises and foreign persons; its articles 20-27 describe personal income tax for qualifying foreign persons. Its force
in 2025 and 2026 is also unverified. This household model has no foreign-person, residence-duration, treaty or income-type
inputs. It retains zero PIT as the present baseline and marks foreign-person PIT unsupported. The held 2021 Social Insurance
and Social Security Law arts. 7, 9-12 gives a historical contribution rule: `로동자, 사무원은 월마다 받는 로동보수의 1%`.
Its force in 2025 and 2026, foreign-person scope, wage-amount mapping and a separate ordinary employer rate are unverified,
so no contribution rate is wired. Source URLs, hashes, operative words and conditions are in the held law notes under
global/asiapac/kp/law/.
-/

namespace KpTax
open TaxKernel

def out (c : HouseholdLine) : Out :=
  Out.make c "KP" "KPW" 0 (employeeSocial := 0)
    (detail := [Out.dStr "note" "Official Constitution art. 25 states taxes have disappeared; 2025/2026 force is unverified. Foreign-person PIT under the 2020 tax-law text remains unsupported."])
    (unsupported := [
      "foreign-person PIT: 2020 law arts. 6 and 20-27 cover qualifying foreign taxpayers and income categories; foreign status, residence duration, treaty and income type are not modelled; 2025/2026 force unread",
      "employee social-insurance for institution/enterprise/organization workers and office staff: 2021 law art. 10 states `로동자, 사무원은 월마다 받는 로동보수의 1%`; art. 12 specifies monthly withholding; 2025/2026 force and wage-class/base inputs unresolved; employeeSocial = 0",
      "farm social-insurance: 2021 law art. 10 states `농장원은 결산분배의 1%` and `농장은 자체로 정한 기준`; farm/farmer inputs and 2025/2026 force unresolved"
    ])

def country : Country :=
  { code := "KP", name := "Democratic People's Republic of Korea", currency := "KPW", year := "2025", compute := out }

-- The model never charges income tax.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out { id := "g", adults := [{ wages := 1000000 }] }).incomeTax = 0

end KpTax
