import GnGlobal.Model

/-! # Guinea 2026: CFU on owner-occupied housing at 2 % (builder B9)

Reviewer R8 (research/gn.json entry 8, errata 'GN | 1, 8, 13, 15' (c)): the DGI Précis fiscal 2026 (version of 10.4.2026,
after the LFI 2026 L/2026/010/CNT) s. 4.1.3 states the contribution foncière unique "pour les propriétés foncières
occupées par les propriétaires : à usage d'habitation : 2 %" of the real annual rental value (2025 model 5 %, from CGI
2021 art. 265 1°); completed but unoccupied property 5 %, let property 15 % (as modelled). The amending act was not
identified (LF 2023-2025 do not amend art. 265), so the 2025 model keeps 5 % (not fixed: date unsettled); the CFU is
assessed on the situation at 1 January, so 2 % applies to CFU 2026. Grade B (official doctrine, not the act). -/

namespace GnGlobal.Y2026
open TaxKernel TaxKernel.Global

def cfuHome26 : Family :=
  GnGlobal.supportedPropertyFamily { (R4.propertyAnnualFamily "Contribution foncière unique, owner-occupied housing (2 % of annual rental value)" 200 [.home]
      "CGI art. 265 as stated by the DGI Précis fiscal 2026 (10.4.2026) s. 4.1.3: owner-occupied housing 2 % of the real annual rental value (amending act not identified; reviewer R8, B)") with
    name := "4100 Contribution foncière unique, owner-occupied housing (5 % of annual rental value)" }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((cfuHome26.run [] GnGlobal.cfuHomeT []).map (·.due)) == [20000, 200]
#guard ((GnGlobal.cfuHome.run [] GnGlobal.cfuHomeT []).map (·.due)) == [50000, 500]

/-- 2026 notes: the IS and IMF notes of the 2025 family (`GnGlobal.corporateNotes`) and the VAT exemption not modelled. -/
def notes26 (g : CanonGlobal) : List String :=
  GnGlobal.corporateNotes g ++
  GnGlobal.otherNotes g ++
  GnGlobal.capitalNotes g ++
  GnGlobal.companyConsumptionNotes g ++
  GnGlobal.socialNotes g ++
  GnGlobal.propertyNotes g ++
  (if (consumptionX g).any (fun (s,x) => GnGlobal.unpricedDeclaredExcise2026 g s x)
   then ["Excise: declared domestic factory value outside the sourced 2026 period or invalid; not computed"] else []) ++
  (if g.consumption.isEmpty then [] else
    ["VAT: the LFR 2025 exempts the import and sale of new vehicles, new parts and accessories and some electrical equipment (approved importers, certificates of origin): not modelled (no new-vehicle purchase kind; reviewer R8)"])

end GnGlobal.Y2026
