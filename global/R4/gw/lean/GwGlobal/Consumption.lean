import R4Common
import TaxKernel.WellFormed

/-!
# Guinea-Bissau 2025: VAT (5111) and excises (5121) (generated from `R4/specs/gw.json` by `R4/tools/gen_country.py`)

Historical import record, predating the official IVA implementation order and the owner source reviews in owners/GW (current VAT evidence is quoted below): No usable 2025 text for these headings: only budget documents (OGE 2023-2026 proposals) and a 2021 DGCI instruction are held; the IGV, contribuição industrial and excise texts are not. Pass 10 (IVA): customs-service uploads `alfandegas.mef.gw/wp-content/uploads/2025/03/…` listed by an archived copy CDX (`url=mef.gw&matchType=domain&filter=mimetype:application/pdf`): IVA-E-LEI-GERAL-TRIBUTARIA.pdf (an archived copy is truncated at 5 MB; the live file, 33 MB, 59 pages, is complete), Codigo-IGV-2014.pdf, RGIT-e-IEC-1.pdf (IEC code; its rate table annex is not in the text layer), Lei-2-2018 (OGE 2018), Lei-no-1-OGE-2022 (scanned), in `R4/fetch/gw10/`. MEF Despacho 44/2020 (new IGV return from 1 Jan 2021) read by OCR.

Código do IVA "ARTIGO 18.º Taxas 1. As taxas do imposto são as seguintes: a) Para as importações, transmissões de bens e prestações de serviços constantes do Anexo I ao presente código, a taxa 10%; b) Para as restantes importações, transmissões de bens e prestações de serviços, a taxa de 19%; c) Para as exportações, a taxa 0%." Art. 15.º n.º 1: "Estão isentas de Imposto sobre o Valor Acrescentado as seguintes operações: a) A transmissão dos medicamentos, produtos farmacêuticos e produtos para atividades médicas constantes do Anexo II ...; b) A prestação de cuidados médicos, realizadas por hospitais, centros de saúde, clínicas ...; c) As prestações de serviços efetuadas no exercício de profissões médicas e paramédicas ...; d) As prestações de serviços realizadas no domínio do ensino escolar ou universitário ...; e) O gás para uso doméstico; f) As operações financeiras e as operações de seguro e de resseguro que não sejam remuneradas por uma comissão ou contraprestação explícita; g) As operações imobiliárias relativas a imóveis com fins de habitação, com exceção das prestações de serviços de alojamento efetuadas no âmbito da atividade hoteleira". Lei n.º 4/2022 "ARTIGO 7.º Revogações São revogadas as seguintes disposições legais: a) O Código do Imposto Geral sobre Vendas e Serviços, aprovado pela Lei n.º 16/97, de 31 de março". Despacho n.º 130/GMF/2024, provision 1: "Fixar a data de 01 de janeiro de 2025, como a data de implementação do IVA em toda a extensão do território nacional." Official source https://alfandegas.mef.gw/d/ (31 October 2024), SHA-256 fa4d3e6034a5532b85e53b2f01b3d5305eea33dfb62e22212e37e2bb24dd76a1. Provision 3: "Este Despacho entra imediatamente em vigor." CIVA Annex I, item 1: "Produto alimentares: arroz, farinha e pão"; item 6: "Transporte de passageiros". The enumerated categories are narrower than generic food or transport inputs. CIVA arts. 37-45 separately govern normal, simplified and small taxpayer regimes; their assessment and transition conditions remain unmodelled. Source versions, hashes, original quotations and year limits: owners/GW/VAT_PROVENANCE_REVIEW.md.


-/

namespace GwGlobal
open TaxKernel TaxKernel.Global

def vatX : Vat :=
  { name := "Imposto sobre o Valor Acrescentado (IVA)", standard := 1900, reduced := 1000, reduced2 := 0,
    threshold := 0,
    classOf := fun gd => match gd with
      | .medicines | .health | .education | .gas | .financial | .insurance | .rent => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vatX_valid : TaxKernel.Global.Vat.wf vatX = true := by decide

def vat : Family := R4.vatFamily vatX "Código do IVA (Lei n.º 4/2022) art. 18.º n.º 1 (taxas: 10 % for the Anexo I goods and services, 19 % otherwise, 0 % exports) and art. 15.º n.º 1 (isenções); Lei n.º 4/2022 art. 7.º repeals the Código do IGV; nationwide implementation: Despacho n.º 130/GMF/2024, provision 1 (31 October 2024), 1 January 2025"

-- the standard rate as printed: 19 % inside a tax-inclusive 11900
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vatX.embedded { good := .other, amount := 11900 } == 1900
#guard vatX.embedded { good := .medicines, amount := 10000 } == 0
#guard vatX.embedded { good := .health, amount := 10000 } == 0
#guard vatX.embedded { good := .education, amount := 10000 } == 0

def consumptionNotes (g : CanonGlobal) : List String :=
  if g.consumption.isEmpty then [] else
  ["IVA nationwide implementation: 1 January 2025, Despacho n.º 130/GMF/2024 provision 1 (31 October 2024), https://alfandegas.mef.gw/d/; complete subsequent amendment chain remains unverified", "CIVA Annex I reduced-rate list has been read; generic food and transport inputs do not identify every statutory subcategory, so existing basket classifications are retained. Financial and insurance exemptions require no explicit fee; these conditions are not separately represented", "CIVA arts. 37-45: normal, simplified and small taxpayer regimes depend on turnover, isolated transactions and transition history; these conditions are not modelled by the basket computation", "excises not modelled: Lei n.º 6/2022 (CIEC), including its tariff annex, is held and read; producer/importer classification, statutory bases and quantities, the vehicle-table overlap, petroleum instruments and the 2025/2026 amendment and commencement chain remain unresolved"]

end GwGlobal
