import PeGlobal.Model
import TaxKernel.Global2
import PeGlobal.Y2026.PitLine
import PeGlobal.Y2026.Property
import PeGlobal.Y2026.Transfers
import PeGlobal.Y2026.Capital
import PeGlobal.FamilyIds

/-!
# Peru: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/pe.json`. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/pe_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT | changed (B): UIT 5 500 | copy |
| 5200 vehicular | changed (B): UIT minimum, window 2023-2025 | replace |
| others | unknown | |
-/

namespace PeGlobal.Y2026
open TaxKernel TaxKernel.Global


/-- RM012-2025-EF/15 sole article/AnnexB published18January2025:0.38PEN/stick from19January.
  The current SUNAT consolidation still prints0.36 from2022; that stale figure is superseded.
  No enacted2026 cigarette amendment was located: last enacted rate carried forward,2026 unverified. -/
def isc26 : Family :=
  { PeGlobal.Consumption.iscF with
    run := fun _ g _ =>
      let rules := PeGlobal.Consumption.isc.map fun r =>
        if r.good == .cigarettes then
          { r with
            perUnitNum := 38,
            statute := "RM012-2025-EF/15 solearticle/AnnexB:0.38PEN/stick from19Jan2025, actualElPeruano2363319-1 read; carried forward, 2026 unverified. CurrentSUNAT2024consolidated0.36 figure superseded; no2026amending resolution read." }
        else r
      exciseRuleCharges rules g (firstOnly := true) }

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5200 Impuesto al Patrimonio Vehicular" => .replace PeGlobal.Y2026.Property.families
  | "5121 ISC (bebidas azucaradas, otros tabacos)" => .same "Nuevo Apendice IV literal A as in the SUNAT consolidated text fetched 2026-11-22 (same sha256 as the 2025 copy, updated to 13.9.2024): rates unchanged; no amending decreto supremo read (B)"
  | "1100 capital income and gains stacked on the 1.x model" => .replace [PeGlobal.Y2026.Capital.capF26]
  | "1100 rentas de segunda categoría: ganancias de capital (LIR arts. 2, 36, 52-A)" =>
    .same "LIR (TUO D.S. 179-2004-EF) art. 36 (20 % deduction), art. 52-A (6,25 % of the renta neta): the computation uses no UIT amount; rates as read for 2025, not re-read in a 2026 text (research pe 1, B)"
  | "4100 impuesto predial (TUO LTM)" => .replace [PeGlobal.Y2026.Transfers.predialF26]
  | "4400 impuesto de alcabala (TUO LTM)" => .replace [PeGlobal.Y2026.Transfers.alcabalaF26]
  | "Impuesto General a las Ventas + Impuesto de Promoción Municipal" => .replace [{ PeGlobal.Consumption.vatF with run := fun a g p => (PeGlobal.Consumption.vatF.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: Ley 32387: IGV 15,5 % + IPM 2,5 % = 18 % from 1.1.2026 (0,5 point a year moves from IGV to IPM to 2029); the combined 18 % unchanged; exemption appendices not re-read (reviewer R1, B; builder B1)" } }]
  | "1200 Impuesto a la renta (tercera categoría)" =>
    .same "TUO LIR chapter X (third category 29,5 %) and chapter VII (non-domiciled) unchanged since 3.2023 in the SUNAT TUO chapter PDFs; the 2025-26 laws touch other chapters (reviewer R1, A; builder B1)"
  | "2200 ESSALUD (employer)" =>
    .same "art. 6 a) 9 % for afiliados regulares is not touched. (Reviewer R2; builder B2, B)"
  | "4400 impuesto a las transacciones financieras (ITF)" => .same "TUO Ley 28194 (D.S. 150-2007-EF) arts. 9 a), 10 (0,005 %) as consolidated by SUNAT (text updated to 3.3.2022, file unchanged since 6.10.2023, read 2026-11-23): unchanged (kernel maintainer K1)"
  | "5120 Impuesto Selectivo al Consumo (juegos de azar y apuestas) (reviewer K3)" => .same "SUNAT Apéndice IV-a fetched 22.11.2026: the same file, texto actualizado al 13.9.2024 (DL 1644): rates unchanged in 2026 (B) (reviewer K3)"
  | "5121 Impuesto Selectivo al Consumo" => .replace [isc26]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "LIR art. 53 scale (8/14/17/20/30 % on 5/20/35/45 UIT) and the 7 UIT / 3 UIT deductions in the 2026 UIT S/ 5 500 (research pe.json pit, B; LIR text not re-read for 2026); 2026-only copy PeGlobal/Y2026/Pit (build/b2/pe_patch26.py), 4 guards",
    families := familyYear,
    absent := [{ oecd := .estate, why := "Not levied in 2026: Deloitte Peru Highlights 2026 (updated January 2026, a 2026-reviewed guide): \"There is no inheritance tax or estate tax.\" As in the 2025 model. (builder B15)" }, { oecd := .wealth, why := "Not levied in 2026: Deloitte Peru Highlights 2026 (updated January 2026, a 2026-reviewed guide): \"There is no net wealth tax or net worth tax.\" As in the 2025 model. (builder B15)" }, { oecd := .salesTax, why := "bulk-touches: repo peru-law constitucion: the versions of 2026-04-12 change 56 unit file(s), none of the cited units (74); no version of those units between 2025-07-01 and 2026-11-22 (commit 64a53 ... (builder B2)" }],
    notes := ["Peru 2026: kernel 2.10.0 dated model; family statuses in PeGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => PeGlobal.K3Records11.notes26 g ++ PeGlobal.Flows.notes g ++ PeGlobal.Property.unsupported args g ++ PeGlobal.Transfers.unsupported args g ++ PeGlobal.Capital.unsupported args g ++ (if g.consumption.any (·.good == .cigarettes) then ["Cigarette0.38PEN/stick: last enacted2025rate carried forward,2026unverified. 2025panel predecessor prices only initial18daywindow because of firstOnly selection; that comparison is not a2026rateincrease."] else []) }

def model : GlobalModel := PeGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (PeGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard PeGlobal.model.families.all fun f => (f.name == "1100 rentas de segunda categoría: ganancias de capital (LIR arts. 2, 36, 52-A)") == (f.id == some PeGlobal.FamilyIds.fam1100RentasDeSegundaCategoriaGanancias)
#guard model.families.all fun f => (f.name == "1100 rentas de segunda categoría: ganancias de capital (LIR arts. 2, 36, 52-A)") == (f.id == some PeGlobal.FamilyIds.fam1100RentasDeSegundaCategoriaGanancias)
#guard PeGlobal.model.families.all fun f => (f.name == "1200 Impuesto a la renta (tercera categoría)") == (f.id == some PeGlobal.FamilyIds.fam1200ImpuestoALaRentaTerceraCategoria)
#guard model.families.all fun f => (f.name == "1200 Impuesto a la renta (tercera categoría)") == (f.id == some PeGlobal.FamilyIds.fam1200ImpuestoALaRentaTerceraCategoria)
-- provenance: property (L057 reviewer D17: on the base and year models, the typed id read in AnnualVehicle.withAnnual selects exactly the family its printed name did)
#guard PeGlobal.model.families.all fun f => (f.name == "5200 Impuesto al Patrimonio Vehicular") == (f.id == some PeGlobal.FamilyIds.fam5200ImpuestoAlPatrimonioVehicular)
#guard model.families.all fun f => (f.name == "5200 Impuesto al Patrimonio Vehicular") == (f.id == some PeGlobal.FamilyIds.fam5200ImpuestoAlPatrimonioVehicular)
#guard PeGlobal.model.families.any (·.id == some PeGlobal.FamilyIds.fam5200ImpuestoAlPatrimonioVehicular) && model.families.any (·.id == some PeGlobal.FamilyIds.fam5200ImpuestoAlPatrimonioVehicular)
#guard PeGlobal.Property.vehF.name == "5200 Impuesto al Patrimonio Vehicular"
-- provenance: property (L057 reviewer D13: on the base and year models, picking the capital stacking family by its typed id (AmerCommon.capitalStackId) selects exactly the families its printed name did)
#guard PeGlobal.model.families.all fun f => (f.name == "1100 capital income and gains stacked on the 1.x model") == (f.id == some AmerCommon.capitalStackId)
#guard model.families.all fun f => (f.name == "1100 capital income and gains stacked on the 1.x model") == (f.id == some AmerCommon.capitalStackId)
end PeGlobal.Y2026

namespace PeGlobal
open TaxKernel TaxKernel.Global

/-- Peru with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end PeGlobal
