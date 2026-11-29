import NeGlobal.Model

/-!
# NE: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| 5123 customs import duties | same: WTO IDB applied tariff notified for 2026 (HS 2022, member C562) read --year 2026 (cache customs/ |
-/

namespace NeGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((NeGlobal.model.families.filter fun f => ["5123 customs import duties"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Impôt sur le revenu des créances, interest on deposit and current accounts (10 %)", "Impôt sur le revenu des valeurs mobilières, dividends (10 %, final)", "Impôt sur les plus-values de cessions immobilières (5 %)", "Impôt sur les revenus des baux d'habitation (12 % of annual rental value; main residence exempt)", "Droit de mutation immobilière à titre onéreux", "Taxe sur la valeur ajoutée", "Droits d'accises (bières, vins)", "Droits d'accises (boissons non alcoolisées)", "Droits d'accises (spiritueux)", "Droits d'accises (tabacs)", "Taxe intérieure sur les produits pétroliers", "Vignette (annual motor-vehicle tax by fiscal horsepower)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5123 customs import duties" => .replace ((NeGlobal.model.families.filter (·.name == "5123 customs import duties")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Impôt sur le revenu des créances, interest on deposit and current accounts (10 %)", "Impôt sur le revenu des valeurs mobilières, dividends (10 %, final)", "Impôt sur les plus-values de cessions immobilières (5 %)", "Impôt sur les revenus des baux d'habitation (12 % of annual rental value; main residence exempt)", "Droit de mutation immobilière à titre onéreux", "Taxe sur la valeur ajoutée", "Droits d'accises (bières, vins)", "Droits d'accises (boissons non alcoolisées)", "Droits d'accises (spiritueux)", "Droits d'accises (tabacs)", "Taxe intérieure sur les produits pétroliers", "Vignette (annual motor-vehicle tax by fiscal horsepower)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ (if (["IRCM (retenue)", "IRVM on gains on shares (7 %, final)", "Impôt sur les bénéfices", "Retenue à la source (non-résidents)", "CNSS employer contributions incl. ANPE (family 8,4 %, work accidents 1,75 %, pensions 6,25 %, ANPE 1 %; ceiling 500 000 F a month)", "Taxe d'apprentissage (3 %)", "Droits de mutation à titre gratuit (successions, donations)", "Taxe professionnelle (formerly patente: 1 per mille of turnover with floor and caps + 10 % of rental value)"].any fun t => ch.tax.startsWith t) then "; 2026: carried forward, 2026 unverified (Y26, 2026-11-26)" else "; 2026: WTO IDB applied tariff notified for 2026 (HS 2022, member C562) read --year 2026 (cache customs/cache/idb/C562_2026, 73 requests) for the 22 HS6 of customs/packs/ne.json and compared row by row with the 2025 notification the model uses (research_r/cmp_all_r6.py C562): 50 ...") } })
  | _ => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Read official Ordonnance2025-44 of31December2025 art1 continuation andart11/newCGI150 from1January2026: monthlyITS bands25000/50000/100000/150000/300000/400000/700000/1000000 at1/2/6/13/25/30/32/34/35%, matchingexistingmodel. IRCM178/180 exemption amendments andTI257/TP279/VAT322 read. Existingprofessional/familydeductions andemployeeCNSS remaincarriedforward,2026unverified; rateverificationdoesnotverifyallqualifications.",
    families := familyYear,
    absent := [],
    notes := ["NE 2026: kernel 2.10.0 dated model; family statuses in NeGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => NeGlobal.isbIndividualNotes g ++ droppedNotes args g }

def model : GlobalModel := NeGlobal.model.forYear plan

#guard (NeGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end NeGlobal.Y2026

namespace NeGlobal
open TaxKernel TaxKernel.Global

/-- NE with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end NeGlobal
