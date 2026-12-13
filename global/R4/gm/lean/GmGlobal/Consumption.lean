import R4Common
import TaxKernel.WellFormed

/-!
# Gambia 2025: VAT (5111) and excises (5121) (generated from `R4/specs/gm.json` by `R4/tools/gen_country.py`)

Sources: Gambia Revenue Authority VAT leaflet (registry fetch `global/registry/afm_data/fetch/GM/gm_vat.pdf.txt`, official secondary). Pass 10 (CIT/WHT): GRA brochures fetched from www.gra.gm/download-file/<id> (ids from `world/B10-anglophone-africa/gm/law/rescue2/gra_downloads.html`): 8d0c7954 'Corporation Income Tax', 8d0d0925 'Witholding Tax', 8d0c84c3 'Dividend Income Tax', in `R4/fetch/gm10/` (SHA256SUMS). Excise source review: GRA Customs and Excise Act 2010 and Customs & Excise Regulations 2013; official URLs and hashes are recorded in the excise entry.

GRA leaflet: "The standard VAT rate is 15 percent … applied to all goods and services unless they are specifically" exempt; "Basic foods such as rice, sugar, flour, cooking oil, onions, potatoes, etc" are exempt (food line taxed at 15 % here). Source flagged official secondary.


-/

namespace GmGlobal
open TaxKernel TaxKernel.Global

def vatX : Vat :=
  { name := "Value Added Tax", standard := 1500, reduced := 0, reduced2 := 0,
    threshold := 0,
    classOf := fun gd => match gd with
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vatX_valid : TaxKernel.Global.Vat.wf vatX = true := by decide

def vat : Family := R4.vatFamily vatX "VAT Act 2012 (rate as stated by the GRA leaflet: 15 %; official secondary) [text version: GRA brochures as published on gra.gm on 21 August 2023 (the corporation-tax brochure dates its rate to 2018); Finance Acts 2024 and 2025 not held (flag)]"

-- the standard rate as printed: 15 % inside a tax-inclusive 11500
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vatX.embedded { good := .other, amount := 11500 } == 1500

def consumptionNotes (g : CanonGlobal) : List String :=
  if g.consumption.isEmpty then [] else
  ["Gambia: VAT rate from the GRA leaflet (official secondary); exempt basic foods inside the food line", "excises not modelled: The official GRA-hosted Customs and Excise Act 2010 copy cites excise goods and services through the Fifth Schedule in section 161(1)(d), but the held copy ends after section 298 at printed page 225 and contains none of the schedules. The GRA-hosted Customs & Excise Regulations 2013 copy contains no Fifth Schedule or excise rate table. No 2025 Gazette excise-rate order or later rate amendment was read; goods, rates and schedule-specific relief therefore remain unsupported."]

end GmGlobal

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3, applied by B4; not the model's output)
-- provenance: statute (law/gra_domestic_faqs_2026-11-26.html: "lly all importers of taxable goods or services are liable to pay VAT. What are the applicable tax rates for Value Added Tax? The standard VAT rate is 15 percent. This rate is applied to all", quoted): standard rate 15 % on a round base; a supply not listed for another rate (`.other`) of net 1,000,000 bears 150,000, and a tax-inclusive price of 1,150,000 holds 150,000
#guard GmGlobal.vatX.outputTax [{ good := .other, net := 1000000 }] == 150000
#guard GmGlobal.vatX.embedded { good := .other, amount := 1150000 } == 150000
-- B3 statute tests: end
