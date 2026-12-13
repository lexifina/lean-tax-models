import R4Common
import TaxKernel.WellFormed
import TdGlobal.FamilyIds

/-!
# Chad 2025: VAT (5111) and excises (5121) (generated from `R4/specs/td.json` by `R4/tools/gen_country.py`)

Sources: CGI 2016 (`world/B08-central-africa-fr/td/law/cgi2016.raw.txt`), LF 2023 OCR (`lf2023.ocr.txt`), DGI circular on LF 2024 (`circ_lf2024.raw.txt`; the LF 2024 PDF itself is unreadable), LF 2025 OCR (`lf2025.ocr.txt`).

Taux normal en 2025 et 2026. Circulaire du 10 janvier 2024, §§ 32–34 : « 17,50% (au lieu de 18% cf. à la LF 2024) » ; « Les factures d’achat et de vente doivent faire apparaître les taux de TVA comportant les centimes soit 19,25% et 9,9%. » Loi n° 008/AN/SENAT/2025, art. 32 : CGI art. 238 ancien « 17,5 % applicable à toutes les opérations taxables » ; nouveau « 17,5 % applicable à toutes les opérations taxables à l’exclusion des taux réduits ». Art. 73 : art. 14 LF 2024, modifié par l’art. 34 LF 2025, ancien et nouveau : « La taxe sur la valeur ajoutée (TVA) » ; « Le taux des centimes additionnels est fixé à 10 % du principal de l’impôt concerné. » This is the combined ordinary invoice rate, not a rate for every product. The 2025 cabinet draft is not the authority for this calculation.


-/

namespace TdGlobal
open TaxKernel TaxKernel.Global

def vatX : Vat :=
  { name := "Taxe sur la valeur ajoutée + centimes additionnels", standard := 1925, reduced := 0, reduced2 := 0,
    threshold := 0,
    classOf := fun gd => match gd with
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vatX_valid : TaxKernel.Global.Vat.wf vatX = true := by decide

def invoiceVat (rates : Vat) (citation : String) : Family :=
  let original := R4.vatFamily rates citation
  { original with run := fun args facts previous =>
      (original.run args facts previous).flatMap fun entry =>
        if !entry.isEvent .basket then [entry] else
        -- CGI art. 238 I; LF 2025 art. 35 et LF 2026 art. 73 : dix centimes additionnels pour cent du principal.
        let principal := facts.consumption.foldl (fun total item =>
          let combined := match rates.classOf item.good with
            | .standard => rates.standard
            | .reduced => rates.reduced
            | _ => 0
          total + max 0 item.amount * combined * 10 / ((10000 + combined) * 11)) (0 : Int)
        let centimes := entry.due - principal
        let national := { entry with tax := "Taxe sur la valeur ajoutée (principal)", gross := principal, due := principal }
        let additional := { entry with
          tax := "Centimes additionnels provinciaux et communaux sur la TVA"
          level := .local
          base := principal
          relieved := principal
          gross := centimes
          due := centimes
          statute := "LF 2024 art. 14 (1)–(2), LF 2025 art. 35 et LF 2026 art. 73 : au profit des Conseils provinciaux et des communes, 10 % du principal de TVA. Le total TTC est conservé au franc près." }
        if centimes == 0 then [national] else [national, additional] }

def vat : Family := Family.withFamilyId ( invoiceVat vatX "CGI art. 238 I 1° (17,5 %); art. 14 LF 2024 (centimes provinciaux et communaux : 10 % du principal). Taux normal facturé : 19,25 % ; circulaire LF 2024 §§ 32–34 et LF 2026 arts. 32 et 73 (anciens et nouveaux textes).") TdGlobal.FamilyIds.fam5111TaxeSurLaValeurAjouteeCentimesAdd

-- the standard rate as printed: 19.25 % inside a tax-inclusive 11925
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vatX.embedded { good := .other, amount := 11925 } == 1925

def consumptionNotes (g : CanonGlobal) : List String :=
  if g.consumption.isEmpty then [] else
  ["CGI art. 238: the basket assumes ordinary domestic taxable supplies. Product, origin, export and other facts for reduced, zero or exempt treatment are not distinguished; the ordinary invoice rate includes provincial and municipal centimes.", "excises not modelled: excise schedule (CGI 2016 art. 255 ff.) amended by LF 2017-2022 that are not held; LF 2025 art. 28 concerns a telecom levy"]

end TdGlobal
