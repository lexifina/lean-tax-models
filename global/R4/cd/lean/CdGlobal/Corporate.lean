import R4Common
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import CdGlobal.FamilyIds

/-!
# DR Congo 2025: corporate income tax (1200) and withholding (generated from `R4/specs/cd.json`)

Sources: Code des impôts 2023 (`world/B08-central-africa-fr/cd/law/CODE-DES-IMPOTS-2023.txt`). Pass 11: Code des accises (Ordonnance-loi n° 18/002 du 8 mars 2018) from droitcongolais.info (file 621.03.18-Code-des-accises.pdf, R4/fetch/cd11, SHA256SUMS); finance laws 2019-2025 not read for later changes.

art. 83: "Le taux de l'impôt professionnel est fixé à 30% sur les bénéfices et profits des personnes morales et physiques soumises au régime de droit commun. Le taux de l'impôt professionnel est fixé à 14% sur les sommes payées en rémunération des prestations de services de toute nature fournies par des personnes physiques ou morales non établies en République Démocratique du Congo." Code des impôts 2023 edition; LF 2024-2025 not held: grade B.

art. 83 al. 2 (see the CIT entry): 14 % on payments for services of any kind supplied by persons not established in the DRC. Twelfth pass (kernel 2.3.0 grade-C withholding): dividend 20 %: Code des impôts 2023, Livre I IIe partie art. 13 1°, art. 26 (impôt mobilier 20 %); interest 20 %: Code des impôts 2023, Livre I IIe partie art. 13 3°, art. 26 (impôt mobilier 20 % on interest on capital borrowed by DRC companies); royalty 14 %: Code des impôts 2023, Livre I IIe partie art. 13 8°, art. 26 (20 % of the net royalty; charges fixed at 30 % of the gross absent evidence: 14 % of the gross)
-/

namespace CdGlobal
open TaxKernel TaxKernel.Global

/-- L057 (reviewer D9): the royalty withholding (Code des impôts art. 13 8°), which the 2026 model drops (Loi 23/053); typed, never printed (`Charge.toJson_withIdOpt`). -/
def royaltyWhtId : ChargeId := ⟨"cd.wht.royalty.art13-8"⟩


def citR : CorpRegime :=
  { name := "Impôt professionnel sur les bénéfices", sched := Schedule.flat 3000, lossFull := -1, lossExcessBp := 10000 }

-- provenance: property (well-formedness of the parameter record)
theorem citR_valid : TaxKernel.Global.CorpRegime.wf citR = true := by decide

def minT : R4.MinTax := { bp := 0, fixed := 0, floor := 0, cap := -1, onAssets := false }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard R4.corpTax citR minT { profit := 10000999, turnover := 100000000, lossesForward := 0 } 1 == 3000299
#guard R4.corpTax citR minT { profit := 0, turnover := 1000000000, lossesForward := 0 } 1 == 0
#guard R4.corpTax citR minT { profit := 5000000, turnover := 20000000, lossesForward := 30000000 } 1 == 0
#guard R4.corpTax citR minT { profit := 1000000, turnover := 400000000, lossesForward := 0 } 1 == 300000
/-- 2025, Code art26: « L'impôt mobilier est fixé à20% ».
Art13(8): « A défaut d'éléments probants, les dépenses ou charges sont fixées
forfaitairement à30% du montant brut des redevances ». DGI Août2025 confirms
these figures. Royalty rates take the statutory net base; company payment amounts
are gross. The default taxable share is100%-30%=70% in whole-CDF representation.
A supplied `cdDocumentedRoyaltyCharges` record asserts documented qualifying
acquisition/conservation charges; that non-default treatment remains unmodelled.
The 2026 model removes this old royalty levy (Law23/053 arts152,153) and uses
its separately read gross passive-income rule.
Official Code2023 (art13(8),26):
https://dgi.gouv.cd/wp-content/uploads/2025/10/CODE-DES-IMPOTS-2023.pdf
SHA25623713ec47640b9e7e198f1a6d8b3e8096dd9b94146b07460a6cb424bba89272b.
DGI IM, Août2025:
https://dgi.gouv.cd/wp-content/uploads/2025/10/IM-CORRIGE.pdf
SHA2562dea9f3d48bf3cf3bce8a701fc9019ddb8b0827fb6e79522b9000f732220e4f8. -/
def whtR : Wht :=
  { name := "Impôt professionnel sur les prestations des non-résidents",
    rules := [{ kind := .services, rateBp := 1400, statute := "art. 83 al. 2 (14 %)" },
              { kind := .dividend, rateBp := 2000, statute := "Code des impôts 2023, Livre I IIe partie art. 13 1°, art. 26 (impôt mobilier 20 %)" },
              { kind := .interest, rateBp := 2000, statute := "Code des impôts 2023, Livre I IIe partie art. 13 3°, art. 26 (impôt mobilier 20 % on interest on capital borrowed by DRC companies)" },
              { kind := .royalty, rateBp := 2000, statute := "Code des impôts 2023, Livre I IIe partie art. 13 8°, art. 26 (20 % of the net royalty; charges fixed at 30 % of the gross absent evidence: 14 % of the gross)", chargeId := some royaltyWhtId }] }

-- provenance: property (well-formedness of the parameter record)
theorem whtR_valid : TaxKernel.Global.Wht.wf whtR = true := by decide
/-- Raw documentary-charge input for an outward payment. -/
def royaltyPaymentRaw (g : CanonGlobal) (i : Nat) : Lean.Json :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with
  | .ok co => ((TaxKernel.K.«paymentsAbroad».arr co)[i]?).getD Lean.Json.null
  | _ => Lean.Json.null

/-- Art13(8) default: «30% du montant brut», hence the70% statutory net base.
Documented-charge treatment is outside this default; a null field supplies no
probative elements. The ordinary default needs no confirmation input. -/
def royaltyNetBase25 (g : CanonGlobal) (p : Payment) (i : Nat) : Option Int :=
  let defaultBase := divR .down (7000 * pos p.amount) BP
  match (royaltyPaymentRaw g i).getObjVal? TaxKernel.K.«cdDocumentedRoyaltyCharges».name with
  | .ok (.null) => some defaultBase
  | .ok _ => none
  | .error _ => some defaultBase

def corporateWhtCharges (g : CanonGlobal) : List Charge :=
  g.company.paymentsAbroad.zipIdx.flatMap fun (p, i) =>
    if p.kind != .royalty then [whtR.chargeOf p i] else
    match royaltyNetBase25 g p i with
    | none => []
    | some taxable =>
      let st := match whtR.ruleFor p with | some r => r.statute | none => noWhtRule
      let netPayment := { p with amount := taxable }
      [(charge (if p.toCompany then .cit else .pit)
        "Impôt mobilier sur les redevances" p.amount (fun _ => taxable)
        (fun _ => whtR.amount netPayment)
        (event := s!"payment {i + 1} ({p.kind.name})")
        (bearer := .withheld) (statute := st)).withIdOpt (match whtR.ruleFor p with | some r => r.chargeId | none => some noWhtRuleId)]

def documentedRoyaltyNotes (g : CanonGlobal) : List String :=
  g.company.paymentsAbroad.zipIdx.filterMap fun (p, i) =>
    if p.kind == .royalty && (royaltyNetBase25 g p i).isNone then
      some s!"Code art13(8), payment {i + 1}: supplied documented royalty-charge treatment is not modelled; the30%default is not applied to that record."
    else none

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard whtR.amount { kind := .services, amount := 1000000 } == 140000
#guard whtR.amount { kind := .dividend, amount := 1000000 } == 200000
#guard whtR.amount { kind := .interest, amount := 1000000 } == 200000
-- Art26:20% applied to the700000 net base under art13(8).
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard whtR.amount { kind := .royalty, amount := 700000 } == 140000
def royaltyT : CanonGlobal :=
  { id := "royalty", entity := .company, household := { id := "royalty" },
    company := { paymentsAbroad := [{ kind := .royalty, amount := 1000000 }] } }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((corporateWhtCharges royaltyT).map (·.base)) == [1000000]
#guard ((corporateWhtCharges royaltyT).map (·.relieved)) == [700000]
#guard ((corporateWhtCharges royaltyT).map (·.due)) == [140000]
-- L057 (reviewer D9): the royalty charge carries the rule's typed id (the 2026 model drops it by this id)
#guard ((corporateWhtCharges royaltyT).map (·.isId royaltyWhtId)) == [true]
def corporate : Family :=
  { name := "1200 Impôt professionnel sur les bénéfices", id := some CdGlobal.FamilyIds.fam1200ImpotProfessionnelSurLesBenefices, covers := [.cit],
    run := fun _ g _ => if g.entity != .company then [] else [R4.citCharge citR minT g.company "Code des impôts 2023, Ordonnance-loi 69/009 art. 83 (30 %, as amended to LF 18/025)" (step := 1)] ++ corporateWhtCharges g }

def corporateNotes (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  ["art. 83: 30 %; minimum tax and loss rules not read"] ++ documentedRoyaltyNotes g

end CdGlobal
