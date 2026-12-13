import R4Common
import TaxKernel.WellFormed

/-!
# Equatorial Guinea 2025: corporate income tax (1200) and withholding (generated from `R4/specs/gq.json`)

Source: Ley Núm. 1/2024 (Ley Tributaria), OCR of the BOE-style edition (`world/B08-central-africa-fr/gq/law/rescue3/Ley1-2024_ocr_spa.txt`).

art. 75: "… fracción del beneficio imponible inferior a 1.000 FCFA será despreciable. 2) El tipo de gravamen del Impuesto sobre Sociedades se fija en 25%. 3) El importe mínimo del impuesto sobre sociedades … no podrá ser inferior al que resulte de la aplicación del 1,5% sobre el volumen de ingresos obtenido por la entidad en el ejercicio fiscal en curso y, se denominará Cuota Mínima Fiscal."

art. 76: "Los obligados tributarios no residentes, pagarán en concepto del Impuesto sobre Sociedades o en Impuesto sobre Beneficios de Negocios, un tipo de gravamen equivalente al 10% sobre la facturación bruta obtenida en Guinea Ecuatorial". The preamble: IRCM "del 25% al 15% para las personas físicas y jurídicas no residentes" (the IRCM article itself not located: grade B).
-/

namespace GqGlobal
open TaxKernel TaxKernel.Global

/-- L057 (reviewer D9): the IRCM withholding on dividends and interest to non-residents (Ley 1/2024), whose citation the owner layer replaces; typed, never printed (`Charge.toJson_withIdOpt`). -/
def ircmNonResidentId : ChargeId := ⟨"gq.wht.ircm-nonresident"⟩


def citR : CorpRegime :=
  { name := "Impuesto sobre Sociedades", sched := Schedule.flat 2500, lossFull := -1, lossExcessBp := 10000 }

-- provenance: property (well-formedness of the parameter record)
theorem citR_valid : TaxKernel.Global.CorpRegime.wf citR = true := by decide

def minT : R4.MinTax := { bp := 150, fixed := 0, floor := 0, cap := -1, onAssets := false }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard R4.corpTax citR minT { profit := 10000999, turnover := 100000000, lossesForward := 0 } 1000 == 2500000
#guard R4.corpTax citR minT { profit := 0, turnover := 1000000000, lossesForward := 0 } 1000 == 15000000
#guard R4.corpTax citR minT { profit := 5000000, turnover := 20000000, lossesForward := 30000000 } 1000 == 300000
#guard R4.corpTax citR minT { profit := 1000000, turnover := 400000000, lossesForward := 0 } 1000 == 6000000
def whtR : Wht :=
  { name := "Retenciones a no residentes",
    rules := [{ kind := .services, rateBp := 1000, statute := "Ley 1/2024 art. 76 (10 %)" },
              { kind := .royalty, rateBp := 1000, statute := "Ley 1/2024 art. 76 (10 %)" },
              { kind := .dividend, rateBp := 1500, statute := "Ley 1/2024 IRCM (15 % non-residents, per the preamble)", chargeId := some ircmNonResidentId },
              { kind := .interest, rateBp := 1500, statute := "Ley 1/2024 IRCM (15 % non-residents, per the preamble)", chargeId := some ircmNonResidentId }] }

-- provenance: property (well-formedness of the parameter record)
theorem whtR_valid : TaxKernel.Global.Wht.wf whtR = true := by decide
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard whtR.amount { kind := .services, amount := 1000000 } == 100000
#guard whtR.amount { kind := .royalty, amount := 1000000 } == 100000
#guard whtR.amount { kind := .dividend, amount := 1000000 } == 150000
#guard whtR.amount { kind := .interest, amount := 1000000 } == 150000
def corporate : Family := Family.withFamilyId (
  { name := "1200 Impuesto sobre Sociedades", covers := [.cit],
    run := fun _ g _ => if g.entity != .company then [] else [R4.citCharge citR minT g.company "Ley 1/2024 art. 75 (25 %; Cuota Mínima Fiscal 1,5 % of revenue)" (step := 1000)] ++ whtR.charges g.company }) ⟨"GqGlobal.corporate"⟩

def corporateNotes (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  ["Ley 1/2024 art. 75: revenue (volumen de ingresos) taken as the turnover"]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
-- L057 (reviewer D9): the IRCM non-resident withholding carries its typed id (the owner layer selects it by the id)
#guard [Payment.mk .dividend 100000 false 0, Payment.mk .interest 100000 false 0, Payment.mk .services 100000 false 0].map
  (fun p => (whtR.chargeOf p 0).isId ircmNonResidentId) == [true, true, false]

end GqGlobal

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/gq_ley1-2024_boe_print_ocr.txt: "ciencia las operaciones vinculadas o precios de transferencias; se propone la reduccién del tipo de gravamen del Impuesto sobre Sociedades del 35% al 25% sobre los beneficios netos obtenidos", quoted): 25 % of the profit; a company with profit 1,000,000 / 10,000,000 and no other item owes 250,000 / 2,500,000
#guard GqGlobal.citR.citTax { profit := 1000000, turnover := 0 } == 250000
#guard GqGlobal.citR.citTax { profit := 10000000, turnover := 0 } == 2500000
-- B3 statute tests: end
