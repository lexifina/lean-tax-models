import McGlobal.Model
import McGlobal.Y2026.PitLine
import TaxKernel.Global2

/-!
# MC: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| TVA | unchanged (alignment with France) | same |
| ISB, others | unknown | |
-/

namespace McGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Taxe sur la valeur ajoutée (Monaco) (13)" =>
    .same "TVA 20 % / 10 % / 5,5 % / 2,1 % unchanged for 2026 by alignment with France (1963 Franco-Monegasque convention); French item-level changes (waste collection 10 -> 5,5 % from 1.3.2026) are not items of this family"
  | "1200 Impôt sur les bénéfices (9)" =>
    .same "LegiMonaco consolidated ISB ordinance as captured on 8.5.2026: art. 21 (replaced by Ord. 7.174 of 24.10.2018) \"À compter du 1er janvier 2022, le taux normal est fixé à 25 %\"; no modifying ordonnance dated 2023-2026 in the text notes."
  | "4400 Droits d'enregistrement (mutations immobilières) (F2)" => .same "Registration duty on sales of real estate (Loi n. 1.381 of 19.6.2011), Government of Monaco Mon Service Public page as captured 10.9.2025 (last updated 25/03/2024) and as served 23.11.2026 (last updated 28/07/2026), same text: 4.5 % of the price when the buyer meets the legal transparency criteria (natural persons and transparent companies), otherwise 7.5 %; land publication a fixed EUR 10 (1 % when the transfer bears VAT). The buyer pays. Inputs: transfers[].price, buyerType (individual: 4.5 %; opaque company: 7.5 %)."
  | "4300 Inheritance and gift tax (F2)" => .same "Inheritance and gift duties on property situated in Monaco, whatever the domicile of the deceased or donor (Government of Monaco Mon Service Public inheritance page captured 15.10.2025, last updated 07/03/2023, and as served 23.11.2026, last updated 30/07/2026; same table): rate by the heir's relationship, on the share received, no allowance stated: 0 % direct line and spouses, 8 % brothers and sisters, 10 % uncles, aunts, nephews and nieces, 13 % other relatives, 16 % unrelated persons. Gifts follow the same tariff (Tax in Monaco page: tax on inheritance and gifts)."
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) pitEvidence26,
    families := familyYear,
    absent := [] ++ [{ oecd := .pit, why := "1100: not levied in 2025 and 2026: Monaco levies no personal income tax, so neither gains nor other income of individuals bear an 1100 tax (the 1.x model books income tax 0): Not levied in 2025 and 2026: Government of Monaco, Mon Service Public \"Tax in Monaco\" page as captured on 18.5.2025 (last updated 13/03/2023) and as served on 23.11.2026 (last updated 27/08/2026), same wording: residents other than French nationals (taxed by France under the 1963 convention) pay no income tax, and the only direct tax is the business profit tax, so gains of individuals are not taxed in Monaco." }] ++ [{ oecd := .propertyRecurrent, why := "4100: not levied in 2025 and 2026: Not levied in 2025 and 2026: Government of Monaco, Mon Service Public \"Tax in Monaco\" page as captured on 18.5.2025 (last updated 13/03/2023) and as served on 23.11.2026 (last updated 27/08/2026), same wording." }] ++ [{ oecd := .wealth, why := "4200: not levied in 2025 and 2026: Not levied in 2025 and 2026: Government of Monaco, Mon Service Public \"Tax in Monaco\" page as captured on 18.5.2025 (last updated 13/03/2023) and as served on 23.11.2026 (last updated 27/08/2026), same wording." }],
    notes := ["MC 2026: kernel 2.10.0 dated model; family statuses in McGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => McGlobal.F2Gifts10.notes26 g ++ McGlobal.F2Property7.notes26 g ++ McGlobal.Corporate.mcIsbNotes g }

def model : GlobalModel := McGlobal.model.forYear plan

#guard (McGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end McGlobal.Y2026

namespace McGlobal
open TaxKernel TaxKernel.Global

/-- MC with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end McGlobal
