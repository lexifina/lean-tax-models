import PtGlobal.F1Gifts14
import TaxKernel.Global2.MultiYear
import PtGlobal.FamilyIds

/-!
# Portugal: gratuitous-transfer incidence, 2025 and 2026

AT CIS art. 1(5)(b), wording Lei 31/2024, 28 June:
"De valores aplicados em ... fundos de pensões, planos poupança-reforma ...".
Art. 1(5)(e): "Transmissões a favor de sujeitos passivos de imposto sobre o
rendimento das pessoas colectivas, ainda que dele isentas".
CIRC art. 2(1)(a),(c), wording retained by Lei 2/2014: the ordinary companies
represented by this model are IRC subjects. These exclusions concern TGIS 1.2;
they do not exempt property donations from 1.1 or remove corporate income tax.
Official pages/versions/SHA256: owners/PT/STAMP_INCIDENCE_REVIEW.md.

TransferX.assetKind describes the whole asset, not an underlying investment.
The existing family labels each event "gift N" or "inheritance N". Filter only
its 1.2 charges, retaining original indices, other transfers and every other tax.
-/
namespace PtGlobal.StampScope
open TaxKernel TaxKernel.Global

def excludedEvents (g : CanonGlobal) : List String :=
  (transfersX g).zipIdx.filterMap fun ((t, x), i) =>
    if g.entity == .company || x.assetKind == some .pensionFund then
      some ((if t.kind == .gift then "gift " else "inheritance ") ++ toString (i + 1))
    else none

def wrapFamily (f : Family) : Family :=
  if (f.id != some PtGlobal.FamilyIds.fam4300ImpostoDoSeloSobreTransmissoesGra) then f else
  { f with run := fun args g previous =>
      let events := excludedEvents g
      (f.run args g previous).filter fun c =>
        !(c.oecd == .estate && c.isId PtGlobal.ChargeIds.ImpostoDoSeloVerba12 && events.contains c.event) }

def wrap (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map wrapFamily
    unsupported := fun args g => m.unsupported args g ++
      (if g.entity != .company && (transfersX g).any (fun (_, x) =>
          x.assetKind == some .pensionFund && x.realPropertyValue.any (· > 0)) then
        ["4300 TGIS 1.2: conflicting pensionFund asset and positive immovable-property component; transfer not computed"]
       else []) }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }

end PtGlobal.StampScope
