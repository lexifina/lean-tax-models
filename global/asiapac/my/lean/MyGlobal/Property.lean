import MyGlobal.Pit
import TaxKernel.WellFormed

/-!
# Malaysia 2025 (Kuala Lumpur): stamp duty on property transfers (4400); quit rent and assessment rates not reached
(B.) Stamp Act 1949 First Schedule:
  - Item 32 (a): 1 % on the first RM 100,000, 2 % on the next RM 400,000, 3 % on the next RM 500,000, 4 % above RM 1 m;
    applies to residents and all non-home non-resident purchases.
  - Item 32 (aa): flat 4 % for non-citizen individuals (excluding Malaysian permanent residents) and foreign companies
    on all real property transfers. Current position confirmed: MOF Tax Measures 2026 Appendix 14
    (https://belanjawan.mof.gov.my/pdf/belanjawan2026/ucapan/tax-measures.pdf, SHA-256
    930ace0fa999eff2948ff9a6d7c7230772ae74f3eb20e981f914c91c77efa406, fetched 2026-11-27).
  - First residential home 100 % stamp duty exemption for Malaysian citizens, priced up to RM 500,000,
    for sale and purchase agreements executed 1 January 2021 to 31 December 2025.
    Current position: MOF Tax Measures 2026 Appendix 15 (same source). Operative order not held.
    Buyer conditions: citizen (not nonResident per declared test deviation); not modelled: permanent-resident
    sub-class of nonResident, actual SPA execution date, loan-agreement limb.
Quit rent (National Land Code) and DBKL assessment rates (Local Government Act 1976 s. 127): C.
-/

namespace MyGlobal.Property
open TaxKernel TaxKernel.Global

/-- Progressive scale: item 32 (a) -/
def duty0 : TransferDuty :=
  { name := "Stamp duty on transfers (item 32 (a))", sched := (Schedule.ofList [(0, 100), (100000, 200), (500000, 300), (1000000, 400)]), kinds := [.home, .realEstate, .land], higherOfAssessed := true }

-- provenance: property (well-formedness of the parameter record)
theorem duty0_valid : TaxKernel.Global.TransferDuty.wf duty0 = true := by decide

/-- Flat 4 %: item 32 (aa) for non-citizen individuals (excl. permanent residents) and foreign companies -/
def dutyForeign25 : TransferDuty :=
  { name := "Stamp duty on transfers (item 32 (aa), non-citizen buyer)", sched := Schedule.flat 400, kinds := [.home, .realEstate, .land], higherOfAssessed := true }

-- provenance: property (well-formedness of the parameter record)
theorem dutyForeign25_valid : TaxKernel.Global.TransferDuty.wf dutyForeign25 = true := by decide

/-- Stamp Act 1949 (Act 378) First Schedule item 32 (a)/(aa)/(ab) (official AGC reprint
https://lom.agc.gov.my/ilims/upload/portal/akta/LOM/EN/Act%20378.pdf, SHA-256
08e30d53372c7c0206e009876d0e25f391660499451f89158a289a1531e66a4c):
"For every RM100 or fractional part of RM100 of the amount of the money value of the consideration
or the market value of the property, whichever is the greater". -/
def rm100Base (p : Purchase) : Int :=
  let v := if 0 ≤ p.assessed then max p.price p.assessed else p.price
  if v ≤ 0 then 0 else ceilDiv v 100 * 100

/-- Apply a Stamp Act 1949 First Schedule item 32 duty per RM 100 or fractional part of RM 100
of max(consideration, market value). -/
def stampCharges (d : TransferDuty) (ps : List Purchase) (statute : String) (level : Level := .central) : List Charge :=
  (ps.zipIdx.filter fun (p, _) => d.kinds.contains p.kind).map fun (p, i) =>
    let b := rm100Base p
    let pRounded : Purchase := { p with price := b, assessed := -1 }
    charge .transactions d.name p.price (fun _ => b) (fun _ => d.amount pRounded) (event := s!"purchase {i + 1}")
      (level := level) (statute := statute)

/-- A Malaysian citizen individual's first-home purchase priced up to RM 500,000 is fully exempt
(MOF Tax Measures 2026 Appendix 15, SHA-256 930ace0fa999eff2948ff9a6d7c7230772ae74f3eb20e981f914c91c77efa406:
"purchase of first residential home priced up to RM500,000 by Malaysian citizens").
Companies are never eligible (checked by `g.entity != .company` in `fam0` and `Y2026.Property.fam`). -/
def firstHomeExempt (p : Purchase) : Bool :=
  !p.nonResident && p.firstHome && p.kind == .home && p.price ≤ 500000

def fam0 : Family :=
  { name := "4400 transfer duties on property", covers := [.transactions],
    run := fun _ g _ =>
      -- Non-citizen buyers: flat RM4 per RM100 or fractional part of RM100 of max(consideration, market value) (item 32 (aa))
      stampCharges dutyForeign25 (g.purchases.filter (fun p => p.nonResident))
        "Stamp Act 1949 (Act 378) First Schedule item 32 (aa): RM4.00 per RM100 or fractional part of RM100 of max(consideration, market value) for non-citizen individuals (excl. permanent residents) and foreign companies" (level := .central)
      -- Resident individuals & resident companies: progressive scale per RM100 or fractional part (item 32 (a));
      -- first residential home ≤ RM 500,000 exempt for Malaysian citizen individuals only (never companies; MOF Tax Measures 2026 App. 15)
      ++ stampCharges duty0 (g.purchases.filter (fun p => !p.nonResident && !(g.entity != .company && firstHomeExempt p)))
        "Stamp Act 1949 (Act 378) First Schedule item 32 (a): RM1/RM2/RM3/RM4 per RM100 or fractional part of RM100 of max(consideration, market value); first residential home ≤ RM 500,000 exempt for Malaysian citizen individuals only (MOF Tax Measures 2026 App. 15)" (level := .central) }

def families : List Family := [fam0]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if g.purchases.any (fun p => p.nonResident && p.kind == .home && p.firstHome) then
    ["4400: non-citizen first-home purchases not separately modelled: charged at 4 % flat (item 32 (aa)); permanent-resident sub-class not represented in inputs"] else [])

/- Guards -/
-- Progressive scale unchanged
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard duty0.amount { kind := .home, price := 600000 } == 1000 + 8000 + 3000
-- Non-first-home at RM 500,000: progressive scale RM 1,000 + RM 8,000 = RM 9,000
#guard duty0.amount { kind := .home, price := 500000 } == 1000 + 8000
-- Non-resident: flat 4 %
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dutyForeign25.amount { kind := .home, price := 100000 } == 4000
#guard dutyForeign25.amount { kind := .land, price := 1000000 } == 40000
-- firstHomeExempt: only resident + home + firstHome + price ≤ 500 000
#guard firstHomeExempt { kind := .home, price := 496905, firstHome := true }
#guard !firstHomeExempt { kind := .home, price := 500001, firstHome := true }
#guard !firstHomeExempt { kind := .home, price := 496905, firstHome := true, nonResident := true }
#guard !firstHomeExempt { kind := .land, price := 496905, firstHome := true }
-- Stamp Act 1949 (Act 378) First Schedule item 32(a)/(aa): per RM100 or fractional part of max(price, assessed)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] { id := "t", household := { id := "t" }, purchases := [{ kind := .realEstate, price := 911936 }] } []).map (·.due) == [21360]
#guard (fam0.run [] { id := "t", household := { id := "t" }, purchases := [{ kind := .home, price := 42582, nonResident := true }] } []).map (·.due) == [1704]
#guard (fam0.run [] { id := "t", household := { id := "t" }, purchases := [{ kind := .home, price := 500000, assessed := 600001 }] } []).map (·.due) == [12003]
-- First-home exemption applies to Malaysian citizen individuals (0), never companies (RM 9,000 under item 32 (a))
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] { id := "t", entity := .household, household := { id := "t" }, purchases := [{ kind := .home, price := 500000, firstHome := true }] } []).map (·.due) == []
#guard (fam0.run [] { id := "t", entity := .company, household := { id := "t" }, purchases := [{ kind := .home, price := 500000, firstHome := true }] } []).map (·.due) == [9000]

end MyGlobal.Property
