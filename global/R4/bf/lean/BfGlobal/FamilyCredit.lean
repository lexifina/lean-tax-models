import BfGlobal.Transfers
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
Certified beneficiary child deduction on both dated keys.

CGI 2026 art. 479: "une déduction de 100 % plafonnée à cent mille
(100.000) francs CFA par enfant à partir du troisième". Ordinary single inheritances use documented eligible-child count,
Burkinabe beneficiary nationality and required certificates. Gifts retain
the prior narrow supported acquisition scope. CGI 2024 and the 2025 amendment screen
give the same rule; URLs, hashes and limitations: owners/BF/INHERITANCE_SCOPE_REVIEW.md.
This handwritten wrapper preserves the generated principal and the existing gift path.
-/

namespace BfGlobal
open TaxKernel TaxKernel.Global

def certifiedChildrenCredit26 (g : CanonGlobal) (c : Charge) : Charge :=
  if g.year != 2026 then c else
    let corrected := applyCertifiedChildrenCredit25 { g with year := 2025 } c
    if corrected.credit == c.credit then c else
      { corrected with statute := c.statute ++
          "; CGI 2026 art. 479: certified Burkinabe beneficiary child deduction, 100000 CFA from third eligible child, capped at principal; existing supported acquisition facts retained" }

/-- Art. 479 ordinary inheritance: documented eligible children and nationality.
Residence, cash-only assets and duplicate confirmation flags are not statutory conditions.
The single record is one beneficiary's net share already taxed by the base family. -/
def ordinaryInheritanceChildScope (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) &&
  g.entity == .household && g.transfers.length == 1 &&
  g.transfers.all (fun t => t.kind == .inheritance) &&
  TaxKernel.K.«recipientBurkinabeNationality».bool g.raw &&
  TaxKernel.K.«childLifeOrDeathCertificatesProvided».bool g.raw

def ordinaryInheritanceChildCredit (g : CanonGlobal) (c : Charge) : Charge :=
  let ceiling := pos (TaxKernel.K.«beneficiaryLivingOrRepresentedChildren».int g.raw - 2) * 100000
  let reduction := if ordinaryInheritanceChildScope g then appliedCredit false ceiling c.due else 0
  if reduction == 0 then c else
    { c with
      credit := c.credit + reduction
      due := c.due - reduction
      statute := c.statute ++ "; CGI art. 479 (2025/2026): Burkinabe beneficiary, required child certificates, 100000 CFA per eligible child from third, capped at principal; ordinary single inheritance" }

def withCertifiedChildrenCreditYears (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map fun f =>
      if f.name == "4300 Droits de mutation à titre gratuit (successions and gifts, tariff by bands per degree)" then
        { f with run := fun args g prev =>
            if g.entity == .household && g.transfers.length == 1 &&
                g.transfers.all (fun t => t.kind == .inheritance) then
              (gratuitBase.run args g prev).map (ordinaryInheritanceChildCredit g)
            else (f.run args g prev).map (certifiedChildrenCredit26 g) }
      else f }

end BfGlobal
