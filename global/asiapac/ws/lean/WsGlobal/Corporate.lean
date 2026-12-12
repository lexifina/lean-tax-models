import WsGlobal.Pit
import TaxKernel.Global2.Sector
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Samoa 2025: company tax and non-resident withholding (1200)

Source: Income Tax Act 2012 (`world/B14-pacific/ws/law/Income_Tax_Act_2012.txt`), Schedule 1.
* **cl. (2)**: "The rate of income tax applicable to a company is 27%."
* **cl. (4) (b)**: non-resident withholding tax on "interest, a royalty, … management fee, fee for personal (including
  professional) services, or natural resource amount, 15%".
-/

namespace WsGlobal.Corporate
open TaxKernel TaxKernel.Global

def cit : CorpRegime :=
  { name := "Income tax on companies",
    sched := Schedule.flat 2700 }

-- provenance: property (well-formedness of the parameter record)
theorem cit_valid : TaxKernel.Global.CorpRegime.wf cit = true := by decide

def citStatute : String := "Income Tax Act 2012 Sch. 1 cl. (2)"

private def insurerSector (g : CanonGlobal) : Bool :=
  ((companySectors g).getD []).contains "insurer"

private def filingPartnership (g : CanonGlobal) : Bool :=
  g.entity == .company && TaxKernel.K.«entityKind».str g.raw == "partnership"

private def companyCharge (g : CanonGlobal) : Charge :=
  let foreignPaid := match g.raw.getObjVal? TaxKernel.K.«company».name with
    | .ok data => pos (TaxKernel.K.«foreignDividendsReceived».int data)
    | .error _ => 0
  let residentPaid := pos (g.company.dividendsReceived - foreignPaid)
  if residentPaid == 0 then cit.citCharge g.company citStatute else
    cit.citCharge { g.company with exemptIncome := g.company.exemptIncome + residentPaid }
      (citStatute ++ "; s. 17(1), Sch. 2 Part A(1)(b): a dividend paid by a resident company")

def wht : Wht :=
  { name := "Withholding tax on payments to non-residents", rules := [
      { kind := .interest, rateBp := 1500, statute := "ITA 2012 Sch. 1 cl. (4) (b)" },
      { kind := .royalty, rateBp := 1500, statute := "Sch. 1 cl. (4) (b)" },
      { kind := .services, rateBp := 1500, statute := "Sch. 1 cl. (4) (b)" },
      { kind := .dividend, rateBp := 0, statute := "ITA 2012 s. 10 (2): non-resident withholding tax on interest, royalties, insurance premiums, management fees, personal services fees and natural resource amounts only; Sch. 2 Part A (1) (b): a dividend paid by a resident company is exempt income" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       (if filingPartnership g || insurerSector g then [] else [companyCharge g])
       ++ wht.charges g.company }]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if filingPartnership g then
    if g.company.profit != 0 || g.company.addBacks != 0 || g.company.exemptIncome != 0 ||
        g.company.dividendsReceived != 0 || g.incomes.any (·.amount != 0) || g.disposals.any (·.gain != 0) then
      ["1100 Individual partners' shares are not assessed on the partnership return (Income Tax Act 2012 ss. 48–50; grade C)",
       "1200 Company partners' shares are not assessed on the partnership return (Income Tax Act 2012 ss. 48–50; grade C)"]
    else []
  else if g.entity == .company && insurerSector g then
    ["1200 Insurer income tax not computed: company.sector does not distinguish the licence and statutory income bases under Income Tax Act 2012 ss. 45–46 (grade C)."]
  else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cit.citTax { profit := 1000000 } == 270000
#guard wht.amount { kind := .interest, amount := 1000 } == 150
#guard wht.amount { kind := .royalty, amount := 1000 } == 150
#guard wht.amount { kind := .services, amount := 1000 } == 150
#guard wht.amount { kind := .dividend, amount := 1000 } == 0

end WsGlobal.Corporate
