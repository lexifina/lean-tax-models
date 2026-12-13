import FrGlobal.Model
import FrGlobal.Y2026.PitLine
import FrGlobal.Y2026.Consumption
import FrGlobal.Y2026.Other
import FrGlobal.Y2026.RegionalRegistration
import FrGlobal.Y2026.Social
import FrGlobal.Y2026.Req02ArtisteAuteur
import FrGlobal.Y2026.Req49Cibs471
import FrGlobal.Y2026.Req92IndirectPenalties
import FrGlobal.FamilyIds

/-!
# France: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/fr.json` (france-law codes/, Légifrance LEGI consolidated articles with their NOTA).
No 2026 value is encoded: every family is either reused with the research's evidence or left grade C.

| 2025 family | 2026 | evidence |
|---|---|---|
| PIT (1.x) | changed (builder 2) | 1.x copy `Y2026/Pit`: barème of loi 2026-103 for 2026 income, PASS 48 060, CSG 10,6 % on placements, CDHR (art. 224) 2026 |
| 5111 TVA (+ excises) | changed: excises dropped (C) | `Y2026.Consumption`: waste item 5,5 % from 1.3.2026, not a modelled good |
| 1200 Impôt sur les sociétés | unchanged | CGI art. 219 I, I b (25 %, 15 % to 42 500 €) |
| 1200 Retenue à la source (art. 182 B) | unchanged | art. 182 B, NOTA cites only loi 2017-1837 |
| 1200 Retenue / prélèvement (dividendes, intérêts) | unchanged | art. 187 without a 2025-26 NOTA (B) |
| 2200/3000 employer contributions | unknown (grade C) | PASS 2026 and most rates not read |
| 4100 taxe foncière (Paris) | unknown (grade C) | 2026 rate not read |
| 4400 DMTO | unchanged | art. 1594 D (3,80 %, plafond 4,50 %; 5 % option to 31.3.2028) |
| 4300 DMTG | unchanged | art. 777, 779 without a 2025-26 NOTA |
| 4200 IFI | unchanged | art. 977 tariff and décote |
| 5200 malus CO2 | changed | `Y2026.Other`: L. 421-62 barème 2026 (108 g/km ... 80 000 €) |
| 5200 taxe fixe (certificats d'immatriculation) | unknown (grade C) | not read |
-/

namespace FrGlobal.Y2026
open TaxKernel TaxKernel.Global

def ev (s : String) : String := s ++ " (france-law codes/, Légifrance LEGI consolidated text with NOTA, HEAD 2026-11; y2026/research/fr.json)"

/-- 2026 PIT evidence. -/
def pitEvidence : String :=
  "CGI art. 197 as written by loi 2026-103 art. 4 (income 2025 and following; LF 2027 not enacted by 2026-11-22, A); PASS 2026 48 060 (arrêté 22.12.2025, A); CSG 10,6 % on revenus de placement (CSS L. 136-8, loi 2026-534, A); CGI 224 CDHR applies to 2026 income (loi 2026-103 art. 2 III), gift reduction added back (IV A 2°, A); employee rates as 2025 (B)"

/-- A household line for the guards. -/
def hh (w : Int) : Lean.Json := (Lean.Json.parse s!"\{\"id\":\"x\",\"adults\":[\{\"age\":40,\"wages\":{w}}]}").toOption.getD Lean.Json.null

def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Impôt sur les sociétés" =>
    .same (ev "CGI art. 219 I, I b: 25 %, 15 % up to 42 500 € (CA < 10 M€); loi 2026-103 art. 15 amends other parts of art. 219: unchanged")
  | "1200 Retenue à la source (art. 182 B) (pass 8)" =>
    .same (ev "CGI art. 182 B: NOTA cites only loi 2017-1837, no 2025-26 amendment: unchanged")
  | "1200 Retenue / prélèvement (dividendes, intérêts) (pass 8)" =>
    .same (ev "CGI art. 187 without a 2025-26 NOTA (art. 119 bis, 125 A not re-read; grade B): unchanged")
  | "4400 insurance contract tax" =>
    .same "CGI991/1001/1724: dated contract-echeance tariff and supplied fire-risk classification; both2026 versions read in official DILA XML"
  | "4400 Droits de mutation à titre onéreux (immeubles)" =>
    .same (ev "CGI art. 1594 D (3,80 %, plafond 4,50 %; the 5 % option of loi 2025-127 runs 1.4.2025-31.3.2028): unchanged; actual full-price VAT new-building acquisition CGI1594FquinquiesA/257, paid-VAT proof and CGI674/1647/1724 liquidation dated independently for2026")
  | "4300 droits de mutation à titre gratuit" =>
    .same (ev "CGI art. 777 tariffs (8 072 / 12 109 / 15 932 / 552 324 / 902 838 / 1 805 677 €) and art. 779 (100 000 €) without a 2025-26 NOTA: unchanged")
  | "4200 IFI" =>
    .same (ev "CGI art. 977 tariff (800 000 / 1 300 000 / 2 570 000 / 5 000 000 / 10 000 000 €; 0,50-1,50 %; décote 17 500 € - 1,25 % P): unchanged")
  | "5111 TVA" => .replace [Consumption.tva, Consumption.excise26F]
  | "5121 accise sur les énergies (carburants, fioul domestique)" => .replace [Consumption.fuelF26]
  | "2200/3000 employer contributions" => .replace Social.families
  | "2300 micro-social contributions" => .replace [Social.microSocialF26]
  | "5200 Taxe sur les émissions de CO2 des véhicules de tourisme (malus) (pass 10)" => .replace Other.families
  | "5200 Taxe sur la masse en ordre de marche (malus au poids)" => .replace [Other.masseF26]
  | "5120 Taxe sur certains services numériques (TSN)" =>
    .same "CIBS art. L. 453-45, L. 453-82 as stated in the 2026 notice 3517-S (impots.gouv.fr): 3 %, thresholds 750 M€ and 25 M€; the family charges from 2026"
  | "4100 Cotisation foncière des entreprises (CFE)" =>
    .same "CGI art. 1447, 1467 (france-law HEAD): base and local rate are inputs; the family charges from 2026"
  | "2300 cotisations des travailleurs indépendants (régime réel)" =>
    .same "Urssaf 2026 rates page (Pass 48 060 €; décret n° 2024-688, LFSS 2024 art. 18): the family charges from 2026"
  | "6000 Cotisation sur la valeur ajoutée des entreprises (CVAE)" =>
    .same "CGI art. 1586 quater NOTA (france-law HEAD): loi 2025-127 art. 62 VI A, rates for the impositions due for 2026 and 2027; the family charges only in those years"
  | "5200 Taxe fixe sur les certificats d'immatriculation (pass 10)" => .same "CIBS L. 421-30 1°, L. 421-38 (11 €), L. 421-39, L. 421-40 at france-law HEAD (LEGI consolidated, read by builder B1; L. 421-30 NOTA: loi 2025-127 art. 29 II changes only 2° to 4° from 1.1.2026): unchanged (research fr 10, reviewer C, A); the family has no date window (fixed 11 € per registration)"
  | "1100 Plus-values mobilières (PFU + prélèvements sociaux) (reviewer F2)" => .replace [FrGlobal.F2Gains0.family26]
  | "4100 taxe foncière (Paris)" =>
    .same "2026-11-23: Paris communal taux of the taxe fonciere sur les proprietes baties: 20,50 % (paris.fr tax page: voted for 2023, 20.5 %; Paris budget 2025 page: \"20,50 % le taux de taxe fonciere de la Ville de Paris en 2025\"; (reviewer RW1; builder Y1, B)"
  | _ => .unknown

def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) pitEvidence,
    families := familyYear,
    notes := ["FR 2026: kernel 2.10.0 dated model; family statuses in FrGlobal/Y2026/Model.lean; PIT 2026: the 1.x model copied, income-2026 parameters patched (Y2026/Pit)"],
    keepUnsupported := false,
    unsupported := fun args g => FrGlobal.F2Gains0.notes26 g ++
      FrGlobal.Corporate.unsupported args g ++ FrGlobal.Property.unsupported args g ++ FrGlobal.Transfers.unsupported args g
      ++ FrGlobal.Wealth.unsupported args g ++ Consumption.unsupported args g ++ Other.unsupported args g
      ++ Social.unsupported26 args g
      ++ ["1100 IR 2026: CDHR (CGI 224 as rewritten by loi 2026-103 art. 2): the art. 200 gift reduction is added back; the other credits of IV A 2° not modelled; allocations familiales 2026: BMAF 478,16 from 1.4.2026 (DSS/2B/2026/46), ceilings of 1.1.2026 (DSS/2B/2025/177)"] }

def model : GlobalModel := Req02ArtisteAuteur.apply ((((FrGlobal.model.forYear plan).withFamily RegionalRegistration.family).withFamily Req49Cibs471.family).withFamily Req92IndirectPenalties.family)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (FrGlobal.model.families.filter plan.isUnknown).map (·.name)
  == []
#guard model.year == 2026
-- PIT 2026 (builder 2): 50 000 € of pay: PASS 48 060 moves the contributions (2025: 4 166)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard jsonIncomeTax (pitLine26 [] (hh 50000)) == 4162
#guard jsonIncomeTax (FrGlobal.pitLine [] (hh 50000)) == 4166
#guard jsonIncomeTax (pitLine26 [] (hh 20000)) == jsonIncomeTax (FrGlobal.pitLine [] (hh 20000))

-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard FrGlobal.model.families.all fun f => (f.name == "2200/3000 employer contributions") == (f.id == some FrGlobal.FamilyIds.fam22003000EmployerContributions)
#guard model.families.all fun f => (f.name == "2200/3000 employer contributions") == (f.id == some FrGlobal.FamilyIds.fam22003000EmployerContributions)
#guard FrGlobal.model.families.all fun f => (f.name == "4300 droits de mutation à titre gratuit") == (f.id == some FrGlobal.FamilyIds.fam4300DroitsDeMutationATitreGratuit)
#guard model.families.all fun f => (f.name == "4300 droits de mutation à titre gratuit") == (f.id == some FrGlobal.FamilyIds.fam4300DroitsDeMutationATitreGratuit)
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard FrGlobal.model.families.all fun f => (f.name == "1100 Plus-values mobilières (PFU + prélèvements sociaux) (reviewer F2)") == (f.id == some FrGlobal.FamilyIds.fam1100PlusValuesMobilieresPfuPrelevemen)
#guard model.families.all fun f => (f.name == "1100 Plus-values mobilières (PFU + prélèvements sociaux) (reviewer F2)") == (f.id == some FrGlobal.FamilyIds.fam1100PlusValuesMobilieresPfuPrelevemen)
#guard FrGlobal.model.families.all fun f => (f.name == "5111 TVA") == (f.id == some FrGlobal.FamilyIds.fam5111Tva)
#guard model.families.all fun f => (f.name == "5111 TVA") == (f.id == some FrGlobal.FamilyIds.fam5111Tva)
end FrGlobal.Y2026

namespace FrGlobal
open TaxKernel TaxKernel.Global

/-- France with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end FrGlobal
