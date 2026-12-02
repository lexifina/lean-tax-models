import KmGlobal.Model
import TaxKernel.Global2

/-!
# KM: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| 5111 Taxe sur la consommation | same: Taxe sur la consommation not amended. |
| 1200 Impôt sur les sociétés | same: IS not amended.; Taxe sur les remunerations exterieures not amended. |
| 4400 Droit d'enregistrement (ventes d'immeubles) | same: Registration duties on sales of immovables not amended. |
| 5200 Contribution des patentes, stated profession: wholesale general-merchandise trader in a capital of the islands (150 000 F + 1/10 of rental value + 30 % communal centime) | same: Patente not amended. |
| 5200 Vignette automobile et droit de stationnement (vehicles up to 5 years old, by fiscal horsepower, + 1 000 FC parking duty) | same: Vignette and parking duty not amended. |
| 1100 Prélèvement libératoire sur les plus-values immobilières des personnes physiques (20 %) | same: Prelevement on real-estate gains not amended. |
| 5121 Taxes intérieures (alcools, tabacs, produits pétroliers, boissons sucrées) | same: Taxes interieures on alcohol, tobacco, petroleum not amended (rice import licences are separate). (|
-/

namespace KmGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Taxe sur la consommation" =>
    .same "Taxe sur la consommation not amended."
  | "1200 Impôt sur les sociétés" =>
    .same "IS not amended.; Taxe sur les remunerations exterieures not amended."
  | "4400 Droit d'enregistrement (ventes d'immeubles)" =>
    .same "Registration duties on sales of immovables not amended."
  | "5200 Contribution des patentes, stated profession: wholesale general-merchandise trader in a capital of the islands (150 000 F + 1/10 of rental value + 30 % communal centime)" =>
    .same "Patente not amended."
  | "5200 Vignette automobile et droit de stationnement (vehicles up to 5 years old, by fiscal horsepower, + 1 000 FC parking duty)" =>
    .same "Vignette and parking duty not amended."
  | "1100 Prélèvement libératoire sur les plus-values immobilières des personnes physiques (20 %)" =>
    .same "Prelevement on real-estate gains not amended."
  | "5121 Taxes intérieures (alcools, tabacs, produits pétroliers, boissons sucrées)" =>
    .same "Taxes interieures on alcohol, tobacco, petroleum not amended (rice import licences are separate)."
  | "4100 Impôt sur la propriété foncière (maison d'habitation, 3 000 F)" =>
    .same "Impôt sur la propriété foncière (CGI arts. 185-192) not amended: the loi de finances 2026 (Loi n° 25-020/AU) amends the procedures book and adds art. 50 bis only."
  | "4400 Droit de timbre (Z1)" =>
    .same "official CGI 2023 edition of the Union of the Comoros (justice.gouv.km, posted 3.2025; research src km/rs/cgi2023.txt) arts. 368-400 read. R8 read the LF 2026 (Loi 25-020/AU) in full: no stamp rate amended; enactment and operative text of any separate 2025 amending law have not been verified. Dimension stamp by paper size (art. 381) halved when a one-page act is written on one face of a multi-page paper; proportional 1 % on bills, notes and warrants (art. 392; domiciled bills 1 %, art. 395); stamps of 400, 500, 1 000 KMF in the unique mobile series (art. 370). The text has no stamp on receipts or cheques. Joint liability of signatories (art. 372); State acts: the citizen bears (art. 373)."
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "LF 2026 (Loi n 25-020/AU of 26.12.2025) read in full: its tax provisions (arts. 14-18) amend only the livre des procedures fiscales (flagrance, e-filing, quitus, communication), add CGI art. 50 bis (fiscal domicile), create a household-waste fee (REOM) and a producer eco-contribution (REP) with rates by arrete, and set rice import licences (ordinary 0,5 FC/kg; luxury 1 FC/kg instead of 2 000 000 FC per importer). No rate of this entry is amended. Caveat: the LF 2026 revenue table labels its comparison column LFR 2025; enactment and operative text of any separate 2025 amending law have not been verified. IR on salaries not amended (art. 50 bis only defines domicile). | earlier: not read. Unlock: Loi de finances 2026 (Comoros)",
    families := familyYear,
    absent := [{ oecd := .wealth, why := "LF 2026 (Loi n 25-020/AU of 26.12.2025) read in full: its tax provisions (arts. 14-18) amend only the livre des procedures fiscales (flagrance, e-filing, quitus, communication), add CGI art. 50 bi ... (apply_same)" }],
    notes := ["KM 2026: kernel 2.10.0 dated model; family statuses in KmGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => (if (g.household.adults.any (·.wages > 0) || g.company.payroll > 0) then ["2200 C.N.S.P.S. employer contributions: not modelled (2012 law art. 6 delegates financing resources to implementing decrees; applicable 2025/2026 rate and base not read)"] else []) ++ KmGlobal.Z1Records5.notes26 g }

def model : GlobalModel := KmGlobal.model.forYear plan

#guard (KmGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end KmGlobal.Y2026

namespace KmGlobal
open TaxKernel TaxKernel.Global

/-- KM with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end KmGlobal
