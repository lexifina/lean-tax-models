import ThGlobal.Pit
import TaxKernel.WellFormed

/-!
# Thailand 2025: land and building tax; transfer stamp duty and specific business tax (4100, 4400)
(B.) Land and Building Tax Act B.E. 2562 + Royal Decree rates: residential other than the main home 0.02 % to 50 m, 0.03 % to
75 m, 0.05 % to 100 m, 0.1 % above (homes modelled with this scale); commercial 0.3 % to 50 m, 0.4 % to 200 m, 0.5 % to 1 bn,
0.6 % to 5 bn, 0.7 % above. Seller side (`sellerF`): Revenue Code Ch. 5 specific business tax 3.3 % (3 % + local 10 %) of the
proceeds for company business-property sales at any holding duration; the residual household branch uses 5 years, else Ch. 6 stamp duty 0.5 %.
-/

namespace ThGlobal.Property
open TaxKernel TaxKernel.Global

def prop0 : PropertyTax :=
  { name := "Land and building tax (residential)", sched := (Schedule.ofList [(0, 2), (50000000, 3), (75000000, 5), (100000000, 10)]), ratioNum := 1, ratioDen := 1, exempt := 0, kinds := [.home] }

-- provenance: property (well-formedness of the parameter record)
theorem prop0_valid : TaxKernel.Global.PropertyTax.wf prop0 = true := by decide

def prop1 : PropertyTax :=
  { name := "Land and building tax (commercial)", sched := (Schedule.ofList [(0, 30), (50000000, 40), (200000000, 50), (1000000000, 60), (5000000000, 70)]), ratioNum := 1, ratioDen := 1, exempt := 0, kinds := [.realEstate] }

-- provenance: property (well-formedness of the parameter record)
theorem prop1_valid : TaxKernel.Global.PropertyTax.wf prop1 = true := by decide

def fam0 : Family :=
  { name := "4100 recurrent taxes on immovable property", covers := [.propertyRecurrent],
    run := fun _ g _ => 
      prop0.charges g.assets "Land and Building Tax Act B.E. 2562 s. 37; Royal Decree (rates)" (level := .local)
      ++ prop1.charges g.assets "Land and Building Tax Act B.E. 2562 s. 37; Royal Decree (rates)" (level := .local) }

/- Stamp Duty Schedule28(b): "ตั้งแต่ 200 บาทขึ้นไปทุก 200 บาท หรือเศษของ 200 บาท"; "1 บาท".
Both2025/2026, RD6162 updated9September2025; RD10s6(11) exempts fractional duty,
not partial receipt blocks. Source/conditions: owners/TH/TH14_SOURCE_REVIEW.md. -/
def transferStampDuty (receipt : Int) : Int :=
  if receipt < 200 then 0 else divR .up receipt 200

/- Royal Decree342 s.4(5): "การขายอสังหาริมทรัพย์ที่ผู้ขายมีไว้ในการประกอบกิจการเฉพาะของนิติบุคคล".
The five-year condition in4(6) is residual; it does not limit ordinary company business-property sales.
Both2025/2026, RD2818 updated12January2024; source/conditions: owners/TH/TH16_SOURCE_REVIEW.md. -/
def sellerF : Family :=
  { name := "4400 SBT / stamp duty on property sales", covers := [.transactions],
    run := fun _ g _ => (g.disposals.zipIdx.filter fun (d, _) => d.kind.isRealEstate).map fun (d, i) =>
      if g.entity == .company || d.heldMonths < 60 then charge .transactions "Specific business tax (3.3 %)" d.proceeds pos (fun b => divR .down (330 * b) BP) (event := s!"disposal {i + 1}") (onDisposal := true) (statute := if g.entity == .company then "Revenue Code s. 91/2 (6), 91/6; Royal Decree342 s.4(5); RD order82/2542 cl.6" else "Revenue Code s. 91/2 (6), 91/6")
      else charge .transactions "Stamp duty on transfer (0.5 %)" d.proceeds pos transferStampDuty (event := s!"disposal {i + 1}") (onDisposal := true) (statute := "Revenue Code Ch. 6, Stamp Duty Schedule item 28(b); RD6162 updated9September2025") }

def families : List Family := [fam0, sellerF]

def absent : List Absent :=
  []

def notes : List String := []

def transferStampUnsupported (g : CanonGlobal) : List String :=
  if g.entity == .company then
    if g.disposals.any (fun d => d.kind.isRealEstate) then ["SBT: company disposals treated as registered Thai business-property transfers; supplied proceeds treated as final taxable gross receipts; special exemptions and valuation, mortgage or purchaser-paid adjustments unresolved"] else []
  else
  if g.disposals.any (fun d => d.kind.isRealEstate && d.heldMonths ≥ 60) then ["stamp duty: registered taxable transfer receipt and supplied proceeds as receipt base assumed; section121 exemptions and section123ter adjustments unresolved; SBT/stamp selection uses only holding period"] else []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if g.assets.any (fun a => a.kind == .home) then ["main-home exemption to 50 m baht and the 2% Land Code transfer fee not modelled"] else []) ++ transferStampUnsupported g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard prop0.amount { kind := .home, value := 60000000 } == 10000 + 3000

end ThGlobal.Property
