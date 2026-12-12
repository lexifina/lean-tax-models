import MyGlobal.MF
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
Malaysia, resident individual's ordinary loan interest in YA 2025 and YA 2026.

Official Income Tax Act 1967, s. 4(c): "dividends, interest or discounts";
s. 6(1)(a): "income tax shall be charged for each year of assessment upon
the chargeable income of every person ... at the appropriate rate as specified
in Part I of Schedule 1". Section 15(b)-(c) deems interest Malaysian-source
when the resident payer's borrowing serves Malaysian gross income, the debt
is secured on Malaysian property, or the interest is charged against Malaysian
income. Section 27(1): interest first becoming receivable is gross income
"when it has been received". Section 33(1) allows expenses "wholly and
exclusively incurred ... in the production of gross income from that source".
Schedule 6 Part I paragraph 35 exempts specified government securities,
approved debentures/sukuk and Bon Simpanan Malaysia, not an ordinary loan.

Official Finance Act 2024 (Act 862), s. 3(1) says its s. 4 and s. 17 take
effect "bagi tahun taksiran 2025 dan tahun-tahun taksiran yang berikutnya";
those amendments add a dividend branch to s. 6 and amend Schedule 6 paragraph
12B, leaving ordinary interest unchanged. Finance Act 2025 (Act 874), s. 3(1)
starts its s. 4 and s. 18 in YA 2026; those amend the partnership branch and
Schedule 6 paragraphs 12C/12D, leaving ordinary interest unchanged.
-/

namespace MyGlobal.ME1Interest
open TaxKernel TaxKernel.Global Lean

def facts (g : CanonGlobal) : Json :=
  (g.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«interest».name

def malaysiaSource (p : Json) : Bool :=
  TaxKernel.K.«loanUsedForMalaysiaIncome».bool p ||
  TaxKernel.K.«loanSecuredByMalaysiaAsset».bool p ||
  TaxKernel.K.«interestDeductedAgainstMalaysiaIncome».bool p

def ordinary (g : CanonGlobal) : Bool :=
  let p := facts g
  let instrument := TaxKernel.K.«instrument».str p
  g.entity != .company && g.household.adults.length == 1 &&
    g.household.interest > 0 && TaxKernel.K.«payer».str p == "company" &&
    TaxKernel.K.«payerResident».bool p && TaxKernel.K.«recipientResident».bool p true &&
    TaxKernel.K.«receivedThisYear».bool p true && malaysiaSource p &&
    (instrument == "" || instrument == "loan") &&
    !TaxKernel.K.«lenderBusiness».bool p && !TaxKernel.K.«exemptByOrder».bool p &&
    !TaxKernel.K.«governmentSecurity».bool p &&
    !TaxKernel.K.«approvedDebentureOrSukuk».bool p &&
    !TaxKernel.K.«bonSimpananMalaysia».bool p && !TaxKernel.K.«licensedBank».bool p

def netInterest (g : CanonGlobal) : Int :=
  pos (g.household.interest - pos (TaxKernel.K.«eligibleSection33Expenses».int (facts g)))

def interestTax (m : GlobalModel) (args : List String) (g : CanonGlobal) : Int :=
  let c0 := m.route g
  let c1 := MyGlobal.MF.addSE c0 0 (netInterest g)
  pos (jsonIncomeTax (m.pit args c1) - jsonIncomeTax (m.pit args c0))

def family (m : GlobalModel) : Family :=
  { name := "1100 resident company ordinary interest", covers := [],
    run := fun args g _ =>
      if ordinary g && netInterest g > 0 then
        [charge .pit "Income tax on ordinary interest from a resident company"
          (pos g.household.interest) (fun _ => netInterest g)
          (fun _ => interestTax m args g) (event := "household interest")
          (statute := "Income Tax Act 1967 ss. 4(c), 6(1)(a), 15(b)-(c), 27(1), 33(1); Schedule 6 Part I para. 35: ordinary Malaysian-source loan interest received by a resident individual joins chargeable income under the year's Part I scale; Acts 862 (YA 2025) and 874 (YA 2026) do not amend this ordinary-interest route")]
      else [] }

def notes (g : CanonGlobal) : List String :=
  let p := facts g
  if g.entity == .company || g.household.interest <= 0 || TaxKernel.K.«payer».str p != "company" then [] else
  (if !malaysiaSource p then
     ["Company interest: Income Tax Act s. 15 source fact needed: loanUsedForMalaysiaIncome, loanSecuredByMalaysiaAsset or interestDeductedAgainstMalaysiaIncome. No tax is computed without that fact."]
   else []) ++
  (if g.household.adults.length != 1 then
     ["Company interest: recipient allocation among adults is needed before the personal scale can be applied."]
   else []) ++
  (if ordinary g then
     ["Ordinary loan-interest assumption: one resident individual, interest received in this year, no special exemption order or business lending; eligibleSection33Expenses defaults to zero. The source condition is supplied explicitly under Income Tax Act s. 15."]
   else [])

def withInterest (m : GlobalModel) : GlobalModel :=
  { m with families := (m.families ++ [family m]), unsupported := (fun a g => m.unsupported a g ++ notes g) }

def before : DatedModel := MyGlobal.MF.dated
def dated : DatedModel :=
  { before with base := withInterest before.base, years := before.years.map withInterest }

end MyGlobal.ME1Interest
