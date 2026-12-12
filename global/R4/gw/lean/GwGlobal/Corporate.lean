import R4Common

/-!
# Guinea-Bissau 2025: corporate income tax (1200) and withholding (generated from `R4/specs/gw.json`)

Historical import record, predating the official IVA implementation order and the owner source reviews in owners/GW (current VAT evidence is quoted below): No usable 2025 text for these headings: only budget documents (OGE 2023-2026 proposals) and a 2021 DGCI instruction are held; the IGV, contribuição industrial and excise texts are not. Pass 10 (IVA): customs-service uploads `alfandegas.mef.gw/wp-content/uploads/2025/03/…` listed by an archived copy CDX (`url=mef.gw&matchType=domain&filter=mimetype:application/pdf`): IVA-E-LEI-GERAL-TRIBUTARIA.pdf (an archived copy is truncated at 5 MB; the live file, 33 MB, 59 pages, is complete), Codigo-IGV-2014.pdf, RGIT-e-IEC-1.pdf (IEC code; its rate table annex is not in the text layer), Lei-2-2018 (OGE 2018), Lei-no-1-OGE-2022 (scanned), in `R4/fetch/gw10/`. MEF Despacho 44/2020 (new IGV return from 1 Jan 2021) read by OCR.




-/

namespace GwGlobal
open TaxKernel TaxKernel.Global



def corporateNotes (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  ["CIT not modelled: Official DGCI CCI consolidation through 1 February 2022 and the LGT 2022 is held and read; current charging and amendment provisions, taxpayer and assessed-base classification, minimum-tax settlement and exception mapping remain incomplete for 2025/2026", "withholding on payments abroad not modelled: Official DGCI CIC consolidation through 31 December 2020 and the LGT 2022, including arts. 18, 22 and 26, is held and read; income category, source, maturity, commencement and current amendments, exemptions, regional treatment and service-payment scope remain unresolved for 2025/2026"]

end GwGlobal
