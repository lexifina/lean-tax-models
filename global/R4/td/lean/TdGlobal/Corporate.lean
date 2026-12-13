import R4Common
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import TdGlobal.ChargeIds

/-!
# Chad 2025: corporate income tax (1200) and withholding (generated from `R4/specs/td.json`)

Sources: CGI 2016 (`world/B08-central-africa-fr/td/law/cgi2016.raw.txt`), LF 2023 OCR (`lf2023.ocr.txt`), DGI circular on LF 2024 (`circ_lf2024.raw.txt`; the LF 2024 PDF itself is unreadable), LF 2025 OCR (`lf2025.ocr.txt`).

DGI, CGI édition officielle 2025, arts. 143–144, 149–152 ; LF 031/PT/2023, arts. 3–5. Art. 143 : « toute fraction du bénéfice imposable inférieure à 20.000 Francs CFA est négligée » ; « Le taux de l’impôt est fixé à 30 % ». Art. 144 : « ramené à 25% » dans les secteurs visés. Art. 151 : « Son taux est fixé à 2 % » du chiffre d’affaires hors taxes du mois, « y compris les produits divers ou accessoires ». Art. 152 II : « le minimum fiscal est définitivement acquis au Trésor ». Le renvoi de 152 IV à 151 ne chiffre pas un second minimum annuel. LF 2026 art. 1er : perception « conformément aux textes en vigueur » ; régimes spéciaux distincts.

LF 2025 art. 19 quotes art. 26 as in force before 1 Jan 2025: "Les frais d'études, de siège, d'assistance technique, financière, comptable ... versées aux sociétés non-résidentes ... sont soumis à un prélèvement libératoire retenu à la source, au taux de 18 %" (the 25 % paragraph is the LF 2024 struck wording: the DGI circular, para. 25, says LF 2024 brought it 'de 25 % à 18 %' for contracts from 1 Jan 2024; the art. 26 (nouveau) of LF 2025 restates the deduction limits and leaves this paragraph unchanged). LF 2025 art. 23, art. 82 (nouveau): "Les revenus des capitaux mobiliers entrant dans les provisions des articles 74 à 78 donnent lieu à l'application d'une retenue à la source au taux est de 18 %". Circular para. 23: art. 84 interest to persons without a professional establishment 'de 25 % à 18 %'. Twelfth pass (kernel 2.3.0 grade-C withholding): royalty 25 %: CGI 2016 art. 59, 857 I (retenue 25 % on sums paid to persons without a professional installation in Chad); the LF 2024 cut to 18 % (art. 857) lists services, studies, head-office and assistance fees, medical services and interconnection charges only (DGI circular LF 2024 para 25): royalties kept at 25 % (flag)
-/

namespace TdGlobal
open TaxKernel TaxKernel.Global

def citR : CorpRegime :=
  { name := "Impôt sur les sociétés", chargeId := some TdGlobal.ChargeIds.ImpotSurLesSocietes, sched := Schedule.flat 3000, lossFull := -1, lossExcessBp := 10000 }

-- provenance: property (well-formedness of the parameter record)
theorem citR_valid : TaxKernel.Global.CorpRegime.wf citR = true := by decide

def minT : R4.MinTax := { bp := 200, fixed := 0, floor := 0, cap := -1, onAssets := false }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard R4.corpTax citR minT { profit := 10000999, turnover := 100000000, lossesForward := 0 } 20000 == 3000000
#guard R4.corpTax citR minT { profit := 0, turnover := 1000000000, lossesForward := 0 } 20000 == 20000000
#guard R4.corpTax citR minT { profit := 5000000, turnover := 20000000, lossesForward := 30000000 } 20000 == 400000
#guard R4.corpTax citR minT { profit := 1000000, turnover := 400000000, lossesForward := 0 } 20000 == 8000000
def whtR : Wht :=
  { name := "Retenues à la source (non-résidents)",
    rules := [{ kind := .services, rateBp := 1800, statute := "CGI art. 26 (18 %, LF 2024)" },
              { kind := .dividend, rateBp := 1800, statute := "CGI art. 82 (nouveau), LF 2025 art. 23 (18 %)" },
              { kind := .interest, rateBp := 1800, statute := "CGI art. 84 (18 %, LF 2024 per the DGI circular)" },
              { kind := .royalty, rateBp := 2500, statute := "CGI 2016 art. 59, 857 I (retenue 25 % on sums paid to persons without a professional installation in Chad); the LF 2024 cut to 18 % (art. 857) lists services, studies, head-office and assistance fees, medical services and interconnection charges only (DGI circular LF 2024 para 25): royalties kept at 25 % (flag)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem whtR_valid : TaxKernel.Global.Wht.wf whtR = true := by decide
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard whtR.amount { kind := .services, amount := 1000000 } == 180000
#guard whtR.amount { kind := .dividend, amount := 1000000 } == 180000
#guard whtR.amount { kind := .interest, amount := 1000000 } == 180000
#guard whtR.amount { kind := .royalty, amount := 1000000 } == 250000
/-- Code Général des Impôts art. 139 I (official 2025 edition, unchanged by the loi de finances 2026): "Les intérêts servis
aux associés ou actionnaires à raison des sommes versées par eux dans la caisse sociale en sus de leur part du capital
ne sont admis dans les charges déductibles ... que dans la limite de ceux calculés au taux des avances de la banque
d'émission majoré de deux (2) points." Company keys: `relatedLoanInterest` (interest paid to the partners, as deducted
in the stated profit), `relatedLoanPrincipal` and `marketInterestRateBp` (the BEAC advances rate plus two points, basis
points). The interest above principal x that rate is added back. The limit of II for managing owners (sums up to half
the paid-up capital) is not computed. Without the keys nothing changes. -/
def relatedInterestExcess (g : CanonGlobal) : Int :=
  if g.entity != .company then 0 else
  let co := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Lean.Json.null
  let interest := max (TaxKernel.K.«relatedLoanInterest».int co) 0
  let principal := max (TaxKernel.K.«relatedLoanPrincipal».int co) 0
  match co.getObjVal? TaxKernel.K.«marketInterestRateBp».name with
  | .ok _ => if principal > 0 then min interest (max (interest - principal * max (TaxKernel.K.«marketInterestRateBp».int co) 0 / 10000) 0) else 0
  | _ => 0

def corporate : Family := Family.withFamilyId (
  { name := "1200 Impôt sur les sociétés", covers := [.cit],
    run := fun _ g _ => if g.entity != .company then [] else [R4.citCharge citR minT { g.company with addBacks := g.company.addBacks + relatedInterestExcess g } "CGI arts. 143, 149–152 : IS ordinaire à 30 % du bénéfice imposable par tranches entières de 20 000 FCFA ; minimum fiscal de 2 % du chiffre d’affaires HT, produits divers ou accessoires compris, imputable au titre de la même année." (step := 20000)] ++ whtR.charges g.company }) ⟨"TdGlobal.corporate"⟩

def corporateNotes (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  ["CGI arts. 143–152: annual ordinary resident company assessment; turnover represents total qualifying domestic receipts before VAT, including incidental receipts. No instalment or payment-date calculation. Concessions, special exemptions and mixed activities need their own facts.", "the 25 % vs 18 % pair in LF 2025's quotation of the old art. 26 is the LF 2024 amendment (25 % struck, 18 % in force from 1 Jan 2024): 18 % applied"]

end TdGlobal
