import ClGlobal.Model
import ClGlobal.Y2026.Corporate
import ClGlobal.Y2026.Social
import ClGlobal.Y2026.PitLine
import ClGlobal.Y2026.Consumption
import ClGlobal.Y2026.Transfers
import ClGlobal.Y2026.Property
import ClGlobal.Y2026.Capital
import ClGlobal.FamilyIds

/-!
# Chile: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/cl.json`. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/cl_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT | changed (UTM/UTA 2026, LIR art. 43/52 unchanged A) | SII, LeyChile |
| IVA | unchanged | SII |
| primera categoria (art. 14 A) | unchanged 27 % (Ley 21.850 art. sexto transitorio a)), Pro Pyme and impuesto adicional C | LeyChile idLey=21850 |
| 1100 mayor valor | LIR 17 N° 8, 107 unchanged; UTA 2026, UF 9.12.2026 for 31.12.2026, 2026 PIT copy (builder 5, B) | Y2026/Capital.lean |
| others | unknown | |
-/

namespace ClGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 IVA" => .replace [ClGlobal.Y2026.Consumption.vatF26]
  | "1200 primera categoría, impuesto adicional" => .replace ClGlobal.Y2026.Corporate.families
  | "2200 cesantia, SIS, Ley 21.735 (employer)" => .replace ClGlobal.Y2026.Social.families
  | "5121 impuestos específicos y adicionales" => .replace [ClGlobal.Y2026.Consumption.exciseF26]
  | "4300 herencias y donaciones" => .replace ClGlobal.Y2026.Transfers.families
  | "1100 mayor valor" => .replace ClGlobal.Y2026.Capital.families
  | "5200 permiso de circulación" => .replace ClGlobal.Y2026.Property.families
  | "5123 customs import duties (Ley 18.687 art. 1)" =>
    .same "PwC WWTS Chile (pages last reviewed 30.10.2026, after Ley 21.850 of 17.10.2026, whose measures do not touch the taxes below in 2026). Grade B. Customs duty general rate 6 % ad valorem on CIF, reduced or zero under FTAs, as modelled (Ley 18.687 art. 1). (builder B13, B)"
  | "4400 Impuesto de Timbres y Estampillas (documentos de crédito) (reviewer K3)" => .same "PwC WWTS Chile (pages last reviewed 30.10.2026, after Ley 21.850 of 17.10.2026, whose measures do not touch the taxes below in 2026). Grade B. No transfer taxes in Chilean law; stamp tax (DL 3.475) on documents evidencing money-lending operations: 0.066 % per month or fraction, maximum 0.8 %; 0.332 % for documents payable on demand or without expiry. 2025 grade C; parameters for both years: real estate transfer none; stamp on loans as above. Stamp NOT BUILDABLE without a loan input (none for real estate transfers). (reviewer K3)"
  | "4100 Impuesto territorial (bienes raíces habitacionales) (reviewer G3)" => .replace [ClGlobal.G3Property10.family26]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "LIR art. 43 N° 1 and art. 52 scales unchanged (LeyChile versions 2025-07-01 vs 2026-11-22, A) in UTM / UTA of SII 2026 (UTM Jan 69.751 .. Dec 72.802, UTA Dec 873.624, A); 2026-only copy ClGlobal/Y2026/Pit (build/b2/cl_patch26.py), 6 guards; UF, IPC, AFP commission 2026 not read (C)",
    families := familyYear,
    absent := [{ oecd := .wealth, why := "bulk-touches: repo chile-law constitucion: the versions of 2025-10-07, 2026-01-01, 2026-04-01, 2026-04-16 change 15 unit file(s), none of the cited units (65); no version of those units between 20 ... (bulk builder)" }],
    notes := ["Chile 2026: kernel 2.10.0 dated model; family statuses in ClGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => ClGlobal.G3Property10.notes26 g ++ ClGlobal.K3Records14.notes26 g ++ ClGlobal.Consumption.unsupported args g ++ ClGlobal.Corporate.unsupported args g ++ ClGlobal.Y2026.Corporate.unsupported args g ++ ClGlobal.Capital.unsupported args g ++ ClGlobal.Y2026.Social.unsupported args g ++ ((ClGlobal.Property.unsupported args g).filter fun s => !s.startsWith "permiso de circulación") ++ ClGlobal.Y2026.Property.unsupported26 g ++ ClGlobal.Transfers.unsupported args g ++ ClGlobal.Y2026.Consumption.unsupported args g ++ ClGlobal.Y2026.Capital.unsupported args g }

def model : GlobalModel := ClGlobal.Cover.wrapModel ClGlobal.Y2026.Capital.pitOf26 (ClGlobal.model0.forYear plan)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (ClGlobal.model0.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard ClGlobal.model0.families.all fun f => (f.name == "1100 mayor valor") == (f.id == some ClGlobal.FamilyIds.fam1100MayorValor)
#guard model.families.all fun f => (f.name == "1100 mayor valor") == (f.id == some ClGlobal.FamilyIds.fam1100MayorValor)
#guard ClGlobal.model0.families.all fun f => (f.name == "1200 primera categoría, impuesto adicional") == (f.id == some ClGlobal.FamilyIds.fam1200PrimeraCategoriaImpuestoAdicional)
#guard model.families.all fun f => (f.name == "1200 primera categoría, impuesto adicional") == (f.id == some ClGlobal.FamilyIds.fam1200PrimeraCategoriaImpuestoAdicional)
end ClGlobal.Y2026

namespace ClGlobal
open TaxKernel TaxKernel.Global

/-- Chile with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem dated_base : dated.base = model := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]

-- provenance: property (L057 reviewer D14: the typed family test agrees with the name test it replaced on every family of the base and 2026 models)
#guard (ClGlobal.model0.families ++ (ClGlobal.model0.forYear ClGlobal.Y2026.plan).families).all fun f => (f.name.startsWith "4300") == (f.covers.contains .estate) && (f.name.startsWith "1200 primera") == (f.id == some ClGlobal.FamilyIds.fam1200PrimeraCategoriaImpuestoAdicional)

end ClGlobal
