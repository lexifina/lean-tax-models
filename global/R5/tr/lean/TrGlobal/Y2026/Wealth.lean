import TrGlobal.Wealth
import TaxKernel.WellFormed

/-!
# Türkiye 2026: veraset ve intikal vergisi (4300) and değerli konut vergisi (4100)

**VİVK No. 7338** with the 2026 amounts of the **VİV Genel Tebliği Seri No. 57** (Resmî Gazete 31.12.2025, 5. mükerrer,
`resmigazete.gov.tr/eskiler/2025/12/20251231M5-22.pdf`; read by research F, the tariff table OCR'd from the image),
in force 1.1.2026:
* art. 4(b): each descendant's and the spouse's inheritance share exempt up to 2.907.136 TL; the spouse's share up to
  5.817.845 TL when there are no descendants ("füruğ ve eşten her birine isabet eden miras hisselerinde 2.907.136 TL");
* art. 4(d): gratuitous transfers exempt up to 66.935 TL;
* art. 16 bands: first 3.000.000, next 7.000.000, next 15.000.000, next 30.000.000 TL, above 55.000.000 TL; rates
  unchanged (inheritance 1/3/5/7/10 %, gratuitous 10/15/20/25/30 %, half from parents, spouse, children).
**Emlak Vergisi Kanunu No. 1319** art. 42, 44 with the 2026 amounts of the **EVK Genel Tebliği Seri No. 88** (same
Gazette, `20251231M5-26.pdf`, research F) art. 3-4: threshold 17.711.000 TL; binde 3 on the excess up to 26.567.000 TL,
binde 6 up to 35.425.000 TL ("35.425.000 TL'den fazla olanlar 35.425.000 TL'si için 79.716 TL"), binde 10 above; art.
46(b) exemptions as in 2025.
Not modelled (listed): the Law 7582 paragraph on art. 20/D heirs (in force 2026). Builder 3. -/

namespace TrGlobal.Y2026
open TaxKernel TaxKernel.Global R5Common

def vivkSched26 (r0 r1 r2 r3 r4 : Int) : Schedule :=
  Schedule.ofUpper [(3000000, r0), (10000000, r1), (25000000, r2), (55000000, r3)] r4

def veraset26 (nd : Bool) : InheritanceTax :=
  { TrGlobal.veraset nd with
    classes := [{ allowance := 2907136, sched := vivkSched26 100 300 500 700 1000 },
                { allowance := 5817845, sched := vivkSched26 100 300 500 700 1000 },
                { allowance := 0, sched := vivkSched26 100 300 500 700 1000 }] }

def ivazsiz26 : InheritanceTax :=
  { TrGlobal.ivazsiz with
    classes := [{ allowance := 66935, sched := vivkSched26 500 750 1000 1250 1500 },
                { allowance := 66935, sched := vivkSched26 1000 1500 2000 2500 3000 }] }

-- provenance: property (well-formedness of the parameter record)
theorem ivazsiz26_valid : TaxKernel.Global.InheritanceTax.wf ivazsiz26 = true := by decide

def dkThreshold26 : Int := 17711000
def dkSched26 : Schedule := Schedule.ofList [(0, 0), (17711000, 30), (26567000, 60), (35425000, 100)]

-- provenance: property (well-formedness of the parameter record)
theorem dkSched26_valid : TaxKernel.Schedule.wf dkSched26 = true := by decide

/-- The subject dwellings of one owner after the art. 46(b) exemption (2026 threshold). -/
def dkTaxed26 (homes : List Asset) : List Asset :=
  if homes.length ≤ 1 then [] else
  let subj := homes.filter (·.statutoryValue > dkThreshold26)
  match (subj.map (·.statutoryValue)).min? with
  | none => []
  | some m => subj.eraseIdx ((subj.findIdx? (·.statutoryValue == m)).getD 0)

def wealth26 : Family :=
  { TrGlobal.wealth with
    run := fun _ g _ =>
      (veraset26 (TrGlobal.noDescendants g)).charges (g.transfers.filter (·.kind == .inheritance))
        "VİVK art. 4(b), 16 (VİV Genel Tebliği Seri 57, RG 31.12.2025 5. mük.: 2026 exemptions and bands)"
      ++ ivazsiz26.charges (g.transfers.filter (·.kind == .gift))
        "VİVK art. 4(d), 16 (half rates from parents, spouse, children; VİV Genel Tebliği Seri 57: 2026 amounts)"
      ++ ((TrGlobal.assetPersons g).flatMap fun p =>
          (dkTaxed26 (g.assets.filter fun a => a.kind == .home && a.person == p)).map fun a =>
            charge .propertyRecurrent "Değerli konut vergisi" a.statutoryValue pos (fun v => dkSched26.tax {} v)
              (event := s!"dwelling of person {p}")
              (statute := "EVK art. 42, 44, 46(b) (EVK Genel Tebliği Seri 88, RG 31.12.2025 5. mük.: 2026 amounts)")) }

def wealthFamilies26 : List Family := [wealth26]

def wealthNotes26 (g : CanonGlobal) : List String :=
  TrGlobal.wealthUnsupported g
  ++ (if g.transfers.any (·.kind == .inheritance) then
        ["VİVK: the Law 7582 paragraph on art. 20/D heirs (in force 2026) not modelled"] else [])

/- Changed values: a child's share 2.907.136 + 3.000.000 pays 1 % of the first band (30 000); 2025 band 2.400.000. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (veraset26 false).tax { kind := .inheritance, value := 5907136, relation := .child } == 30000
#guard (veraset26 false).tax { kind := .inheritance, value := 2907136, relation := .child } == 0
#guard (veraset26 true).tax { kind := .inheritance, value := 5817845, relation := .spouse } == 0
#guard (veraset26 false).tax { kind := .inheritance, value := 5817845, relation := .spouse } > 0
/- Year boundary: the same 5.907.136 through the 2025 definition: 24 000 + 3 % of 1.190.508 = 59 715. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (TrGlobal.veraset false).tax { kind := .inheritance, value := 5907136, relation := .child } == 59715
#guard (TrGlobal.veraset false).tax { kind := .inheritance, value := 2907136, relation := .child } > 0
/- Gifts: 66.935 + 1.000.000 at 10 % (others) and 5 % (child); the 2026 allowance boundary. -/
#guard ivazsiz26.tax { kind := .gift, value := 1066935, relation := .unrelated } == 100000
#guard ivazsiz26.tax { kind := .gift, value := 1066935, relation := .child } == 50000
#guard ivazsiz26.tax { kind := .gift, value := 66935, relation := .unrelated } == 0
#guard TrGlobal.ivazsiz.tax { kind := .gift, value := 66935, relation := .unrelated } > 0
/- Top band from 55.000.000 above the allowance: 30 000 + 210 000 + 750 000 + 2 100 000 = 3 090 000 at the top bound. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (veraset26 false).tax { kind := .inheritance, value := 57907136, relation := .child } == 3090000
/- Değerli konut 2026: 26 568 at 26.567.000 and 79 716 at 35.425.000 (the Tebliğ's printed amounts). -/
#guard dkSched26.tax {} 26567000 == 26568
#guard dkSched26.tax {} 35425000 == 79716
#guard dkSched26.tax {} 17711000 == 0
#guard TrGlobal.dkSched.tax {} 17711000 > 0
#guard (dkTaxed26 [{ kind := .home, value := 17000000 }, { kind := .home, value := 18000000 }]).length == 0
#guard (TrGlobal.dkTaxed [{ kind := .home, value := 17000000 }, { kind := .home, value := 18000000 }]).length == 1
#guard wealth26.name == TrGlobal.wealth.name

end TrGlobal.Y2026
