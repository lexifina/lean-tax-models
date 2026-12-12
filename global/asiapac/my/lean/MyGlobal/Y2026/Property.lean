import MyGlobal.Property
import TaxKernel.WellFormed

/-! # Malaysia 2026: stamp duty on property transfers (4400)

Finance Act 2025 (Act 874, 27.12.2025) s. 29 inserts Stamp Act 1949 First Schedule item 32 (ab): a sale of residential
property from 1 January 2026 "to a foreign company or a person who is not a citizen and not a permanent resident" is
stamped at a flat 8 % of the greater of the consideration and the market value (research my.json entry 11, A; MOF Tax
Measures 2026 Appendix 14, https://belanjawan.mof.gov.my/pdf/belanjawan2026/ucapan/tax-measures.pdf, SHA-256
930ace0fa999eff2948ff9a6d7c7230772ae74f3eb20e981f914c91c77efa406). Non-residential real property transfers to
non-citizens (excluding permanent residents) and foreign companies remain at the fixed 4 % rate under Stamp Act 1949
First Schedule item 32 (aa) ("subject to a fixed rate of 4% under Item 32(aa), First Schedule, Stamp Act 1949"; Act 874
increases only residential homes from 4 % to 8 %). Citizens and permanent residents keep the item 32 (a) scale
(1 / 2 / 3 / 4 %), which Act 874 does not amend. A purchase marked `nonResident` of a `home` is read as an item 32 (ab)
sale; its `assessed` value, when given, is the market value.

First residential home 100 % stamp duty exemption for Malaysian citizens, priced up to RM 500,000, extended for 2 years:
sale and purchase agreements executed 1 January 2026 to 31 December 2027.
Source: MOF Tax Measures 2026 Appendix 15 (https://belanjawan.mof.gov.my/pdf/belanjawan2026/ucapan/tax-measures.pdf,
SHA-256 930ace0fa999eff2948ff9a6d7c7230772ae74f3eb20e981f914c91c77efa406, fetched 2026-11-27). Operative order not held.
-/

namespace MyGlobal.Y2026.Property
open TaxKernel TaxKernel.Global

def dutyForeign : TransferDuty :=
  { name := "Stamp duty on transfers (item 32 (ab), foreign buyer)", sched := Schedule.flat 800, kinds := [.home],
    higherOfAssessed := true }

-- provenance: property (well-formedness of the parameter record)
theorem dutyForeign_valid : TaxKernel.Global.TransferDuty.wf dutyForeign = true := by decide

def foreignHome (p : Purchase) : Bool := p.nonResident && p.kind == .home

def fam : Family :=
  { MyGlobal.Property.fam0 with
    run := fun _ g _ =>
      -- Non-citizen buyers of residential homes: flat RM8 per RM100 or fractional part of max(consideration, market value) (item 32 (ab))
      MyGlobal.Property.stampCharges dutyForeign (g.purchases.filter foreignHome)
        "Stamp Act 1949 (Act 378) First Schedule item 32 (ab) (Finance Act 2025, Act 874 s. 29): RM8.00 per RM100 or fractional part of RM100 of the greater of consideration and market value, from 2026-01-01" (level := .central)
      -- Non-citizen buyers of non-home real property: fixed RM4 per RM100 or fractional part under item 32 (aa) (Act 874 s. 29 raises only residential property to 8 % under item 32 (ab))
      ++ MyGlobal.Property.stampCharges MyGlobal.Property.dutyForeign25 (g.purchases.filter (fun p => p.nonResident && p.kind != .home))
        "Stamp Act 1949 (Act 378) First Schedule item 32 (aa): RM4.00 per RM100 or fractional part of RM100 of max(consideration, market value) for non-citizen individuals (excl. permanent residents) and foreign companies on non-residential real property (MOF Tax Measures 2026 App. 14; Act 874 s. 29 raises residential homes only to 8 % under item 32 (ab))" (level := .central)
      -- Resident individuals & resident companies: progressive scale per RM100 or fractional part (item 32 (a));
      -- first residential home ≤ RM 500,000 exempt for Malaysian citizen individuals only, never companies (extended 2026-2027, MOF Tax Measures 2026 App. 15)
      ++ MyGlobal.Property.stampCharges MyGlobal.Property.duty0
        (g.purchases.filter (fun p => !p.nonResident && !(g.entity != .company && MyGlobal.Property.firstHomeExempt p)))
        "Stamp Act 1949 (Act 378) First Schedule item 32 (a): RM1/RM2/RM3/RM4 per RM100 or fractional part of RM100 of max(consideration, market value); first residential home ≤ RM 500,000 exempt for Malaysian citizen individuals only 2026-2027 (MOF Tax Measures 2026 App. 15)" (level := .central) }

def families26 : List Family := [fam]

/- Guards:
   600 000 RM: residents 1 000 + 8 000 + 3 000 = 12 000 in both years;
   a foreign buyer 8 % = 48 000 in 2026 (the 2025 model charged 4 % flat), or 8 % of a higher market value of 700 000 = 56 000. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard MyGlobal.Property.duty0.amount { kind := .home, price := 600000 } == 12000
#guard dutyForeign.amount { kind := .home, price := 600000 } == 48000
#guard dutyForeign.amount { kind := .home, price := 600000, assessed := 700000 } == 56000
#guard foreignHome { kind := .home, price := 1, nonResident := true } && !foreignHome { kind := .land, price := 1, nonResident := true }
-- First home exemption (same cap in 2026 as 2025)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard MyGlobal.Property.firstHomeExempt { kind := .home, price := 400000, firstHome := true }
#guard !MyGlobal.Property.firstHomeExempt { kind := .home, price := 600000, firstHome := true }
-- Non-citizen buyer of non-home real property in 2026: 4 % flat under Stamp Act 1949 First Schedule item 32 (aa)
#guard (fam.run [] { id := "t", household := { id := "t" }, purchases := [{ kind := .land, price := 500000, nonResident := true }] } []).map (·.due) == [20000]
#guard (fam.run [] { id := "t", household := { id := "t" }, purchases := [{ kind := .home, price := 500000, nonResident := true }] } []).map (·.due) == [40000]
-- Stamp Act 1949 (Act 378) First Schedule item 32(a)/(aa)/(ab): per RM100 or fractional part of max(price, assessed) in 2026
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam.run [] { id := "t", household := { id := "t" }, purchases := [{ kind := .home, price := 500001, nonResident := true }] } []).map (·.due) == [40008]
#guard (fam.run [] { id := "t", household := { id := "t" }, purchases := [{ kind := .land, price := 500001, nonResident := true }] } []).map (·.due) == [20004]
#guard (fam.run [] { id := "t", household := { id := "t" }, purchases := [{ kind := .realEstate, price := 911936 }] } []).map (·.due) == [21360]
-- First-home exemption in 2026 applies to Malaysian citizen individuals (0), never companies (RM 9,000 under item 32 (a))
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam.run [] { id := "t", entity := .household, household := { id := "t" }, purchases := [{ kind := .home, price := 500000, firstHome := true }] } []).map (·.due) == []
#guard (fam.run [] { id := "t", entity := .company, household := { id := "t" }, purchases := [{ kind := .home, price := 500000, firstHome := true }] } []).map (·.due) == [9000]

end MyGlobal.Y2026.Property
