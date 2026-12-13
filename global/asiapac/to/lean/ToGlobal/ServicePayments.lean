import ToGlobal.Y2026.Model
import ToGlobal.FamilyIds

namespace ToGlobal.ServicePayments
open TaxKernel TaxKernel.Global

def unpriced (input : CanonGlobal) : List String :=
  if input.entity != .company then [] else
  input.company.paymentsAbroad.zipIdx.filterMap fun (payment, idx) =>
    if payment.kind == .services && payment.amount > 0 then some (WhtRead.event idx payment) else none

def withScope (model : GlobalModel) : GlobalModel :=
  { model with
    families := model.families.map fun family => if family.id == some ToGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding then
      { family with run := fun args input prior =>
          let events := unpriced input
          (family.run args input prior).filter fun item => !(item.bearer == .withheld && events.contains item.event) } else family
    unsupported := fun args input => model.unsupported args input ++ (if (unpriced input).isEmpty then [] else
      ["Income Tax Act ss 2, 6, 60, 79(2)-(3), 80: service withholding not computed; payment category alone does not establish source, establishment attribution, exemption or applicable rate"]) }

def dated (model : DatedModel) : DatedModel :=
  { base := withScope model.base, years := model.years.map withScope }

end ToGlobal.ServicePayments
