import UsGlobal.Property
import Compare.Extra
import UsGlobal.FamilyIds

/-!
# United States 2026: 4300 federal estate and gift tax

* § 2001 (c) rates: not amended (united-states-law, Title 26 amendments 2025-01-01..2026-11-22).
* § 2010 (c) (3) as amended by Pub. L. 119-21 § 70106: basic exclusion amount $15,000,000 for 2026; Rev. Proc.
  2025-32: "Section 70106 of the OBBBA amends § 2010(c)(3) by increasing the basic exclusion amount to $15,000,000 for
  calendar year 2026."
* § 2503 (b) annual exclusion, Rev. Proc. 2025-32 § 4.42 (1): "For calendar year 2026, the first $19,000 of gifts to
  any person" (unchanged). § 2523 (i) ($194,000, § 4.42 (2)): the model exempts every gift to a spouse (as 2025).
-/

namespace UsGlobal.Y2026.Property
open TaxKernel TaxKernel.Global AmerCommon UsGlobal UsGlobal.Property

-- Y2026: § 2010 (c) (3) (Pub. L. 119-21 § 70106): $15,000,000 for 2026
def bea : Int := 15000000
-- Y2026: Rev. Proc. 2025-32 § 4.42 (1): $19,000 (unchanged)
def annualExclusion : Int := 19000

def unified (prior x : Int) (b : Int := bea) : Int := pos (tentative (pos prior + pos x) - max (tentative (pos prior)) (tentative b))

/-- `"law": "pre-2025"`: § 2010 (c) (3) before Pub. L. 119-21 § 70106: the basic exclusion amount falls back to
$5,000,000 indexed; the 2025 indexed value of that base ($6,995,000, half of the 2025 amount) is used. -/
def beaOf (g : CanonGlobal) : Int :=
  if Compare.Extra.preLaw (max (Compare.Extra.lawYear g.raw) (Compare.Extra.lawYear g.household.raw)) 2025
  then 6995000 else bea

def estateTax (ts : List Transfer) (b : Int := bea) : Int :=
  let inh := ts.filter fun t => t.kind == .inheritance
  let estate := isum ((inh.filter fun t => !exemptRel t.relation).map (·.statutoryValue))
  let gifts := match inh.head? with | some t => isum (t.prior.map (·.1)) | none => 0
  unified gifts estate b

def giftTax (t : Transfer) (b : Int := bea) : Int :=
  if exemptRel t.relation then 0 else unified (isum (t.prior.map (·.1))) (pos (t.statutoryValue - annualExclusion)) b

def estateF : Family :=
  { name := "4300 federal estate and gift tax", id := some UsGlobal.FamilyIds.federalEstate, covers := [.estate],
    run := fun _ g _ =>
      let inh := g.transfers.filter fun t => t.kind == .inheritance
      (if inh.isEmpty then [] else
        [charge .estate "Federal estate tax" (isum (inh.map (·.statutoryValue))) id (fun _ => estateTax g.transfers (beaOf g))
          (event := "estate") (statute := "26 U.S.C. §§ 2001 (b), (c), 2010 (c) (3) (BEA $15,000,000 for 2026, Pub. L. 119-21 § 70106), 2055, 2056")])
      ++ (g.transfers.zipIdx.filter fun (t, _) => t.kind == .gift).map fun (t, i) =>
        charge .estate "Federal gift tax" t.statutoryValue id (fun _ => giftTax t (beaOf g)) (event := s!"gift {i + 1}")
          (statute := "26 U.S.C. §§ 2502 (a), 2503 (b) ($19,000, Rev. Proc. 2025-32 § 4.42), 2505, 2522, 2523; 2026") }

def families : List Family := [estateF]

-- 2026: an estate of $16,000,000 to a child: tentative(16M) − tentative(15M) = 40 % × 1,000,000 = 400,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard estateTax [{ kind := .inheritance, relation := .child, value := 16000000 }] == 400000
-- 2025 (BEA 13,990,000): 40 % × 2,010,000 = 804,000
#guard UsGlobal.Property.estateTax [{ kind := .inheritance, relation := .child, value := 16000000 }] == 804000
-- boundary: $15,000,000 is free in 2026, taxed in 2025
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard estateTax [{ kind := .inheritance, relation := .child, value := 15000000 }] == 0
#guard UsGlobal.Property.estateTax [{ kind := .inheritance, relation := .child, value := 15000000 }] > 0
-- gift of $19,000: below the annual exclusion in both years
#guard giftTax { kind := .gift, relation := .child, value := 19000 } == 0

end UsGlobal.Y2026.Property

-- B5 statute tests: begin (dollars; expected values by arithmetic from the anchored amounts (Anchors.lean) and the quoted provisions; not the model's output)
-- provenance: statute (26 U.S.C. § 2001 (b), (c): tentative tax "$345,800, plus 40 percent of the excess" over $1,000,000, less the tax on the basic exclusion amount, § 2010 (c) (3) as amended by Pub. L. 119-21 § 70106: $15,000,000 for 2026, via anchor anchor_UsGlobal_Y2026_Property_bea; § 2056 marital deduction): taxable estate to a child 15,000,000 / 16,000,000 / 20,000,000; 20,000,000 to a spouse
#guard UsGlobal.Y2026.Property.estateTax [{ kind := .inheritance, value := 15000000, relation := .child }] == 0
#guard UsGlobal.Y2026.Property.estateTax [{ kind := .inheritance, value := 16000000, relation := .child }] == 400000
#guard UsGlobal.Y2026.Property.estateTax [{ kind := .inheritance, value := 20000000, relation := .child }] == 2000000
#guard UsGlobal.Y2026.Property.estateTax [{ kind := .inheritance, value := 20000000, relation := .spouse }] == 0
-- provenance: statute (26 U.S.C. § 2503 (b), Rev. Proc. 2025-32 § 4.42 (1): "For calendar year 2026, the first $19,000 of gifts to any person" excluded, via anchor anchor_UsGlobal_Y2026_Property_annualExclusion; §§ 2001, 2502, 2505 with the $15,000,000 basic exclusion amount, via anchor anchor_UsGlobal_Y2026_Property_bea): gifts to a child of 19,000 / 15,019,000 / 16,019,000; 1,019,000 after 15,000,000 of earlier taxable gifts
#guard UsGlobal.Y2026.Property.giftTax { kind := .gift, value := 19000, relation := .child } == 0
#guard UsGlobal.Y2026.Property.giftTax { kind := .gift, value := 15019000, relation := .child } == 0
#guard UsGlobal.Y2026.Property.giftTax { kind := .gift, value := 16019000, relation := .child } == 400000
#guard UsGlobal.Y2026.Property.giftTax { kind := .gift, value := 1019000, relation := .child, prior := [(15000000, 1)] } == 400000
-- B5 statute tests: end
