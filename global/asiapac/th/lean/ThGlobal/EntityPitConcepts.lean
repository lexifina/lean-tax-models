import ThGlobal.Y2026.Model
import TaxKernel.Keys
import TaxKernel.KeyRead
import ThGlobal.FamilyIds

/-!
# Personal income tax for non-juristic business entities

The Revenue Code treats an ordinary partnership and a non-juristic body of persons as a taxpayer.  Section 56
requires its manager to file in its name on the whole assessable income as one individual.  Sections 47 (6) and
48 (1)-(2) apply the individual schedule, an allowance of THB 60,000 for each resident partner/person capped at
THB 120,000, and the minimum tax on non-employment assessable income.  The current Thai text was read at
https://www.rd.go.th/5937.html (Revenue Department, fetched 2026-11-26).  Section 42 (14), which formerly exempted
the partners' profit shares, is repealed by Revenue Code Amendment Act (No. 39) B.E. 2557.

The shared inputs are the neutral top-level `entityKind` and `company.residentPartnerCount`.  An absent partner
count does not silently select the maximum allowance.
-/
namespace ThGlobal.EntityPitConcepts
open TaxKernel TaxKernel.Global Lean

def companyJ (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name
def kind (g : CanonGlobal) : String := TaxKernel.K.«entityKind».str g.raw ""
def keyed (g : CanonGlobal) : Bool :=
  g.entity == .company && ["partnership", "bodyOfPersons"].contains (kind g)
def residentPartnerCount (g : CanonGlobal) : Int :=
  TaxKernel.K.«residentPartnerCount».int (companyJ g) (-1)
/-- Revenue Code s. 47 (1) (ก) and (6): 60 000 baht per resident partner, together at most 120 000 baht
(2 partners' worth). -/
def perPartnerAllowance : Int := 60000
def partnerAllowanceCap : Int := 120000
def allowance (g : CanonGlobal) : Int :=
  min partnerAllowanceCap (perPartnerAllowance * pos (residentPartnerCount g))
def due (g : CanonGlobal) : Int :=
  max (ThTax.progressive (pos (g.company.profit - allowance g)))
      (ThTax.minTax (pos g.company.turnover))

def family : Family :=
  { name := "1100 personal income tax of an ordinary partnership or non-juristic body of persons",
    covers := [.pit],
    run := fun _ g _ =>
      if keyed g && residentPartnerCount g >= 0 then
        [charge .pit "Personal income tax: non-juristic business entity" g.company.profit id
          (fun _ => due g) (event := "year") (level := .central) (bearer := .entity)
          (statute := "ประมวลรัษฎากร มาตรา 47 (6), 48 (1)-(2), 56; พ.ร.บ. แก้ไขเพิ่มเติมประมวลรัษฎากร (ฉบับที่ 39) พ.ศ. 2557 (มาตรา 42 (14) repealed)")]
      else [] }

def wrapFamily (f : Family) : Family :=
  if f.id == some ThGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding then
    { f with run := fun args g previous => if keyed g then [] else f.run args g previous }
  else f

def wrap (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map wrapFamily ++ [family],
    unsupported := fun args g => m.unsupported args g ++
      (if keyed g && residentPartnerCount g < 0 then
        ["1100 personal income tax of a non-juristic business entity not computed: company.residentPartnerCount absent"]
       else []) }

def wrapD (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ThTax.progressive (2000000 - 120000) = 335000
#guard ThTax.minTax 4000000 = 20000

end ThGlobal.EntityPitConcepts
