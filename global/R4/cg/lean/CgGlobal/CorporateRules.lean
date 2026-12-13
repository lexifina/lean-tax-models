import CgGlobal.Y2026.Model
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
Republic of the Congo (CG), national corporate income tax rules for 2025 and 2026:
1. Domestic intercompany dividend participation exemption:
   - 2025: CGI Tome I art. 126 (Loi n° 10-2002 du 31 décembre 2002; held `cgi_tome1.txt`,
     SHA256 4e4cb79135782817fc26c18e0c8418c789888564b9576e92493676ecb7ff1f52):
     « défalcation faite d’une quote-part de frais et charges. Cette quote-part est fixée à 10% du montant desdits produits »
     (90 % exempt), stake « au moins 25% », holding « deux années consécutives au moins ».
   - 2026: LF 2026 (Loi n° 42-2025 du 31 décembre 2025, JO spécial n° 3-2026 du 5 janvier 2026, art. 47;
     held `owners/CG/lf2026_jo_verified.pdf`, SHA256 73c97ffedfd8381a8b1bae1efe708a002d363b7455eadbd25bec2b014179347d),
     CGI art. 19 (confirmed by DGID Instruction 0507 of 26 March 2026 p. 21: « la baisse du taux de la quote-part de 10 % à 5 % »):
     « Cette quote-part est fixée au taux de 5 % du montant desdits produits » (95 % exempt),
     stake « au moins 25 % » « au cours des 365 jours précédents », Congo registration / effective management.
2. Corporate share gain relief on change-of-control / business transfer:
   - 2025: CGI Tome I art. 118 B (Loi n° 10-2002): net capital gains taxed « pour la moitié de leur montant » (< 5 years)
     or « pour le tiers de leur montant » (≥ 5 years).
   - 2026: LF 2026 (Loi n° 42-2025 art. 47) CGI art. 18 (with art. 15 general rate on non-control disposals):
     « Dans le cas de cession directe ou indirecte d’actifs sociaux et/ou des droits sociaux entraînant le changement de
     contrôle de la société de droit congolais, les plus-values nettes sont imposées : a) pour la moitié de leur montant
     lorsque la cession intervient moins de cinq ans après la création de la filiale de droit congolais ; b) pour le tiers
     de leur montant, dans les autres cas. »
3. Corporate interest deductibility limitation:
   - 2025: CGI Tome I art. 112 E (nouveau) (Loi n° 77-2022 du 27 décembre 2022, LF 2023; reproduced in DGID Instruction 0507
     of 26 March 2026 pp. 42-43 « Anciennes dispositions », SHA256 f578f295...): shareholder / associate advances by
     controlling associates deductible only up to « la moitié du capital social » (50 % of equity). Separate BEAC+3% rate
     limit and paid-up capital condition remain separate statutory conditions.
   - 2026: LF 2026 (Loi n° 42-2025 art. 47) CGI art. 49 (JO spécial n° 3-2026 pp. 39-40):
     « Le montant total des intérêts nets déductibles ... dus annuellement à raison de l’ensemble des dettes contractées par
     une entreprise est limité à un niveau fixé à 20% de l’excédent brut d’exploitation tel qu’il est défini par le droit
     comptable OHADA. » Exempts « les établissements financiers ou ... les compagnies d’assurance agréés ».
-/
namespace CgGlobal.CorporateRules
open TaxKernel TaxKernel.Global Lean

def coJson (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name

/-- Holding period in days when explicitly supplied on `company.participationHeldDays`; absent defaults to 36500
    (matching neutral long-held convention). -/
def heldDays (coJ : Json) : Int :=
  if TaxKernel.K.«participationHeldDays».has coJ then TaxKernel.K.«participationHeldDays».int coJ else 36500

/-- Domestic intercompany dividend participation exemption (2025 CGI art. 126: 90 %, ≥25 %, ≥730d;
    2026 LF 2026 CGI art. 19: 95 %, ≥25 %, ≥365d). -/
def dividendExempt (year : String) (coJ : Json) (co : Company) : Int :=
  let d := pos co.dividendsReceived
  if d == 0 || co.participationBp < 2500 then 0
  else if year == "2026" then
    if heldDays coJ >= 365 then divR .down (9500 * d) 10000 else 0
  else
    if heldDays coJ >= 730 then divR .down (9000 * d) 10000 else 0

/-- Corporate share gain relief on change of control (>50 % stake): 2025 CGI art. 118 B / 2026 LF 2026 CGI art. 18.
    Taxed on 1/3 (2/3 exempt) if held ≥5 years (≥1824 days = 60 months × 30.4), else taxed on 1/2 (1/2 exempt).
    Non-control disposals (≤50 %) remain taxed at the normal IS rate (CGI art. 15). -/
def shareGainExempt (coJ : Json) (co : Company) : Int :=
  let g := pos (TaxKernel.K.«shareGain».int coJ)
  if g == 0 || co.participationBp <= 5000 then 0
  else if heldDays coJ >= 1824 then divR .down (2 * g) 3
  else divR .down g 2

/-- Corporate interest limitation add-back:
    - 2025 CGI art. 112 E: related-party shareholder debt above 50 % of equity;
    - 2026 LF 2026 CGI art. 49: net interest on all debts above 20 % of EBITDA (OHADA EBE),
      exempting licensed financial institutions and insurance companies. -/
def interestAddBack (year : String) (coJ : Json) (co : Company) : Int :=
  if year == "2026" then
    let sec := TaxKernel.K.«sector».str coJ
    let finExempt := ["banking", "finance", "financial", "insurance", "microfinance"].contains sec
    let i := pos co.interestExpense
    if finExempt || i == 0 then 0
    else
      let ebitda := if co.ebitda == 0 then co.profit + co.interestExpense else co.ebitda
      let cap := divR .down (2000 * pos ebitda) 10000
      pos (i - cap)
  else
    let rpDebt := pos (TaxKernel.K.«relatedPartyDebt».int coJ)
    let rpInt := if TaxKernel.K.«relatedPartyInterest».has coJ then pos (TaxKernel.K.«relatedPartyInterest».int coJ)
                 else pos co.interestExpense
    if rpDebt == 0 || rpInt == 0 then 0
    else
      let allow := divR .down (50 * pos co.equity) 100
      divR .down (rpInt * pos (rpDebt - allow)) rpDebt

def adjust (year : String) (g : CanonGlobal) : CanonGlobal :=
  if g.entity != .company then g else
  let coJ := coJson g
  let co := g.company
  let de := dividendExempt year coJ co
  let ge := shareGainExempt coJ co
  let ia := interestAddBack year coJ co
  if de == 0 && ge == 0 && ia == 0 then g
  else
    { g with company :=
        { co with
          exemptIncome := co.exemptIncome + de + ge
          addBacks := co.addBacks + ia } }

def wrap (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map fun f =>
      if !f.isFamily CgGlobal.corporate then f else
      { f with run := fun args g ctx => f.run args (adjust (toString m.year) g) ctx } }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }

-- Unit boundary guards (both 2025 and 2026)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dividendExempt "2025" Json.null { dividendsReceived := 10000000, participationBp := 2500 } == 9000000
#guard dividendExempt "2025" Json.null { dividendsReceived := 10000000, participationBp := 2499 } == 0
#guard dividendExempt "2026" Json.null { dividendsReceived := 10000000, participationBp := 2500 } == 9500000
#guard dividendExempt "2026" Json.null { dividendsReceived := 10000000, participationBp := 2499 } == 0
#guard interestAddBack "2026" Json.null { profit := 500000, interestExpense := 9500000, ebitda := 10000000 } == 7500000
#guard interestAddBack "2026" Json.null { profit := 10000000, interestExpense := 0, ebitda := 10000000 } == 0

end CgGlobal.CorporateRules
