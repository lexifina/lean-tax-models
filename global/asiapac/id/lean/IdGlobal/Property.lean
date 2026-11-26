import IdGlobal.Pit
import TaxKernel.Global2

/-!
# Indonesia 2025 (DKI Jakarta): BPHTB (4400); PBB-P2 not reached
UU 1/2022 (HKPD) Pasal 44-49 and Perda DKI Jakarta 1/2024: BPHTB 5 % of the acquisition value less the NPOPTKP of
Rp 80 m (Jakarta). PBB-P2 (HKPD Pasal 38-43, max 0.5 %; Jakarta's NJOP bands): not reached.
-/

namespace IdGlobal.Property
open TaxKernel TaxKernel.Global

def bphtb (v : Int) : Int := divR .down (500 * pos (v - 80000000)) BP
/-- Perda DKI Jakarta 1/2024 arts. 39 (1)-(4), 40 and 41:
first acquisition in DKI Jakarta has an NPOPTKP of Rp250 million, rate 5%.
Official complete PDF read; promulgated 5 January 2024 (art. 118).
https://bapenda.jakarta.go.id/peraturan-perpajakan/unduh/perda-nomor-1-tahun-2024-tentang-pajak-dan-retribusi-daerah
Only one complete 2025 ordinary sale with first-ever DKI acquisition and
valuation/absence of other benefits supplied. Later acquisitions and
inheritance/testamentary gifts, including art. 39 (5), require other facts. -/
def firstAcquisition2025 (g : CanonGlobal) : Bool :=
  g.year == 2025 && (eventDate g).startsWith "2025" &&
    g.purchases.length == 1 && g.assets.isEmpty && g.transfers.isEmpty &&
    (AdvanceTax.dayOfRecord ((arrField g.raw "purchases").toList.getD 0 Lean.Json.null)).any
      (fun d => 20250101 ≤ d && d ≤ 20251231) &&
    g.purchases.all (fun p => p.region == "DKI Jakarta" && p.kind.isRealEstate) &&
    boolField g.raw "idJakartaCompleteFacts" &&
    boolField g.raw "idJakartaNoOtherExemptionsOrReliefs" &&
    boolField g.raw "idJakartaFullInterest" &&
    boolField g.raw "idJakartaFirstEverAcquisition" &&
    boolField g.raw "idJakartaFirstAcquisition2025" &&
    strField g.raw "idJakartaAcquisitionKind" == "ordinary_sale" &&
    intField g.raw "idJakartaPriorAcquisitions2025" (-1) == 0

def bphtbFirst (v : Int) : Int := divR .down (500 * pos (v - 250000000)) BP

def bphtbF : Family :=
  { name := "4400 BPHTB (Jakarta)", covers := [.transactions],
    run := fun _ g _ => (g.purchases.filter (·.kind.isRealEstate)).zipIdx.map fun (p, i) =>
      let first := firstAcquisition2025 g
      charge .transactions "BPHTB (5 %)" (max p.price p.assessed) id
        (if first then bphtbFirst else bphtb) (event := s!"purchase {i + 1}") (level := .state)
        (statute := if first then "Perda DKI Jakarta1/2024arts39(1)-(4),40,41,118; suppliedfirsteverDKI2025ordinaryacquisition;NPOPTKP250M"
          else "UU 1/2022 Pasal 44-49; Perda DKI 1/2024 (NPOPTKP Rp 80 m)") }

def families : List Family := [bphtbF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []

#guard bphtb 1080000000 == 50000000

end IdGlobal.Property
