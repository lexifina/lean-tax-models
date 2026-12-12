import TaxKernel.Global
import R5Common
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Saudi Arabia 2025: Real Estate Transaction Tax (4400)

Real Estate Transaction Tax Law (issued 1446/03/19 H = 22/09/2024), laws.boe.gov.sa as archived on 2025-05-13
(`law/rett_2025.html`, ARCHIVE_INDEX.tsv):
* art. 2: "تفرض الضريبة بنسبة قدرها (5%) خمسة بالمائة على التصرف العقاري" on the agreed value when it is within the fair
  market value (else on that value: the purchase's `assessed` is read as the fair market value, higher of the two).
* art. 3(a): total exemptions (estate divisions, gifts to the spouse and relatives to the third degree, waqf, public
  bodies, …): not purchases for consideration; not modelled as purchases.
The state's payment of the tax on a first home (a decision outside the Law) is not modelled.
-/

namespace SaGlobal
open TaxKernel TaxKernel.Global R5Common

def rett : TransferDuty := { name := "ضريبة التصرفات العقارية", sched := Schedule.flat 500, higherOfAssessed := true }

-- provenance: property (well-formedness of the parameter record)
theorem rett_valid : TaxKernel.Global.TransferDuty.wf rett = true := by decide

/- Q16 (2026-11-27): art. 3(a) of the RETT Law exempts in full, among others, a disposal on the division of an
estate (item 1), a documented gift to the spouse or a relative up to the third degree (item 7) and a disposal carrying
out a documented lawful will (item 8) (`law/rett_2025.html`). The exemption is applied only when the input states the
kind of disposal (`saRETTTransactionKind`) and, for items 7 and 8, that it is documented (`saRETTDocumented`), and for
item 7 the spouse or the degree of kinship (`saRETTRecipientSpouse`, `saRETTRelativeDegree` 1..3). An input that states
`saRETTArt3ConditionsConfirmed` false gets no exemption. The line is kept with tax 0. -/
def rettArt3aExempt (g : CanonGlobal) : Bool :=
  let kind := TaxKernel.K.«saRETTTransactionKind».str g.raw
  let documented := TaxKernel.K.«saRETTDocumented».bool g.raw
  let degree := TaxKernel.K.«saRETTRelativeDegree».int g.raw
  TaxKernel.K.«saRETTArt3ConditionsConfirmed».bool g.raw true &&
    (kind == "estate_division" ||
     (kind == "documented_relative_gift" && documented &&
        (TaxKernel.K.«saRETTRecipientSpouse».bool g.raw || (1 ≤ degree && degree ≤ 3))) ||
     (kind == "documented_will" && documented))

def rettExempt : TransferDuty := { rett with sched := Schedule.flat 0 }

-- provenance: property (well-formedness of the parameter record)
theorem rettExempt_valid : TaxKernel.Global.TransferDuty.wf rettExempt = true := by decide

def transfers : Family :=
  { name := "4400 ضريبة التصرفات العقارية", covers := [.transactions],
    run := fun _ g _ =>
      if rettArt3aExempt g then rettExempt.charges g.purchases "RETT Law (1446H) art. 3(a) items 1, 7, 8 (exempt in full)"
      else rett.charges g.purchases "RETT Law (1446H) art. 2 (5 %)" }

def transfersUnsupported (g : CanonGlobal) : List String :=
  if g.purchases.any (·.firstHome) then ["first-home relief (state-borne tax, outside the Law) not modelled"] else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard rett.amount { kind := .home, price := 1000000 } == 50000
#guard rett.amount { kind := .home, price := 1000000, assessed := 1200000 } == 60000

end SaGlobal
