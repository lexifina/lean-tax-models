import CmGlobal.Model
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Cameroon 2026: Stay-of-payment security deposit on disputed tax assessments (CGI LPF arts. L 119, L 121, L 121 bis; art. L 129 repealed)

Model fix mfx34 for tax year 2026 only (wired into `CmGlobal.Y2026.plan`).

## Official source
* Code Général des Impôts — Edition 2026 (Direction Générale des Impôts, French text, updated to 1 January 2026,
  incorporates LF 2026).
  URL: `https://www.impots.cm/sites/default/files/documents/CODE%20GENERAL%20DES%20IMPOTS%202026%20SITE%20DGI%20VERSION%20FRANCAISE.pdf`
  Held copy: `exchange/law/CM/CM_CGI_2026.pdf`
  SHA-256: `374c1d95ba2843dc0d8288cda11b681aed0ebee00bb1730aa9a7d345026025c5`
  Index date: 2026-11-27.

## Statutory provisions (Livre des Procédures Fiscales — LPF, pp. 216–220 of CGI 2026)
* **Art. L 116 (1)-(3)** (p. 216): first-level contentious claim before Chef de Centre Régional des Impôts (CRI),
  Directeur des Grandes Entreprises (DGE) or Directeur Général des Impôts (DGI) requires proof of payment of the
  uncontested portion (« justificatifs de paiement de la partie non contestée de l’impôt »).
* **Art. L 119** (p. 217): *recours gracieux préalable* before the Ministre chargé des Finances must, à peine
  d'irrecevabilité, « être appuyée de justificatifs de paiement de la partie non contestée de l’impôt ou du droit, et de
  15 % supplémentaires de la partie contestée ».
* **Art. L 121 (nouveau)** (pp. 217–218), *Sous-section III : Sursis de paiement*:
  - `(1)(a)` Réclamation devant le CRI, le DGE ou le DGI : **0 %** of contested portion; taxpayer must furnish claim
    references, proof of payment of the uncontested portion, have no other tax arrears (« ne pas avoir d’arriérés
    fiscaux autres que ceux contestés »), and not be under criminal prosecution for tax fraud (« ne pas faire l’objet de
    poursuites pénales pour fraude fiscale »).
  - `(1)(b)` Réclamation devant le Ministre des Finances : **15 %** of contested portion (« fournir les références du
    paiement de 15% de la partie contestée visée à l’article L 119 ci-dessus ») plus the same four conditions.
  - `(1)(c)` Réclamation devant le juge administratif (Tribunal administratif, arts. L 126–L 128) : **35 % additional**
    (« fournir les références du paiement de 35% supplémentaire de la partie contestée »), i.e. **50 % cumulative**
    (15 % at MINFI + 35 % additional) plus the same four conditions.
  - `(5)` Post-first-instance administrative court decision : « n’est recevable qu’après acquittement de 50% du montant
    des impositions contestées et consignation de 50% de la partie restante » -> 50 % + 50 % × 50 % = **75 % cumulative**
    (25 % additional consignment if 50 % was already paid at stage (1)(c)).
  - `(6)` Judicial aid (*assistance judiciaire*, Law n° 2009/004 art. 5(2-b)): « Sauf le cas des contribuables relevant
    de l’impôt libératoire, l’assistance judiciaire ... ne s’applique pas aux consignations fiscales fixées au présent
    article pour la saisine des juridictions administratives. » Only taxpayers under *impôt libératoire* granted
    judicial aid are exempted from administrative-court fiscal consignations.
* **Art. L 121 bis (1)** (p. 218): « Nonobstant les dispositions de l’article L 121 (nouveau) ci-dessus, bénéficient
  d’un sursis de paiement, les contribuables qui sollicitent : - le dégrèvement d’office des impositions émises à leur
  charge suite à une erreur matérielle imputable au système informatique de l’administration fiscale ... ; - une remise
  gracieuse des pénalités ou un moratoire. » -> **0 %** deposit.
* **Art. L 129** (p. 220): « Article L 129.- Supprimé. » Repealed in the 2026 official CGI (already repealed in the 2024
  edition); all stay-of-payment deposit percentages are governed exclusively by arts. L 119, L 121 (nouveau), and L 121 bis.
* **Arts. 470 bis & 557 bis** (pp. 151, 171): stay-of-payment requests are separately subject to a specific stamp duty
  (*droit de timbre spécifique*) of XAF 25,000 per request (reported in `unsupported` notes; not combined into the L 121
  percentage deposit).

## Input keys (`cmTaxDispute` or `taxDispute` object on `company`, `household`, or top-level JSON)
* `contestedAmount` (Int, XAF): contested tax assessment amount; charge is emitted only when `> 0`.
* `stage` (String):
  - `"cri"` | `"dge"` | `"dgi"` | `"first_admin"` -> art. L 121 (1)(a), 0 %
  - `"minfi"` | `"minister"` -> arts. L 119 & L 121 (1)(b), 15 %
  - `"administrative_court"` | `"tribunal_administratif"` | `"judge"` -> art. L 121 (1)(c), 50 % cumulative (+35 % over MINFI)
  - `"post_first_instance"` | `"appeal"` -> art. L 121 (5), 75 % cumulative (50 % paid + 50 % of remaining 50 % consigned)
* `alreadyPaidOnContested` (Int, XAF, default `0`): prior statutory payments/deposits on the contested portion credited
  against the cumulative deposit required at the current stage.
* `uncontestedPaid` (Bool, default `true`): proof of payment of the uncontested portion (art. L 121 (1)).
* `hasOtherTaxArrears` (Bool, default `false`): other uncontested tax arrears bar stay eligibility (art. L 121 (1)).
* `criminalTaxFraudProceedings` (Bool, default `false`): criminal tax-fraud prosecution bars stay eligibility (art. L 121 (1)).
* `itSystemMaterialError` (Bool, default `false`): art. L 121 bis (1) automatic stay (0 % deposit).
* `penaltyWaiverOrMoratorium` (Bool, default `false`): art. L 121 bis (1) automatic stay (0 % deposit).
* `impotLiberatoire` (Bool, default `false`) & `judicialAid` (Bool, default `false`): art. L 121 (6) judicial aid
  exemption on administrative-court consignations (applies only when both are true).
-/

namespace CmGlobal.Y2026.Req34StayDeposit
open TaxKernel TaxKernel.Global

inductive Stage where
  | firstAdmin
  | minfi
  | administrativeCourt
  | postFirstInstance
  deriving Repr, DecidableEq, BEq

def parseStage (s : String) : Option Stage :=
  match s.toLower with
  | "cri" | "dge" | "dgi" | "first_admin" | "firstadmin" => some .firstAdmin
  | "minfi" | "minister" | "ministre" => some .minfi
  | "administrative_court" | "administrativecourt" | "tribunal_administratif" | "judge" | "juge_administratif" =>
      some .administrativeCourt
  | "post_first_instance" | "postfirstinstance" | "appeal" | "appel" => some .postFirstInstance
  | _ => none

def stageLabel : Stage → String
  | .firstAdmin => "first_admin"
  | .minfi => "minfi"
  | .administrativeCourt => "administrative_court"
  | .postFirstInstance => "post_first_instance"

def objVal? (j : Lean.Json) (k : String) : Option Lean.Json :=
  match j.getObjVal? k with
  | .ok (.obj m) => some (.obj m)
  | _ => none

def disputeObj (g : CanonGlobal) : Option Lean.Json :=
  let subKey := if g.entity == .company then "company" else "household"
  let sub := match g.raw.getObjVal? subKey with
    | .ok j => j
    | .error _ => Lean.Json.mkObj []
  objVal? sub "cmTaxDispute"
    <|> objVal? sub "taxDispute"
    <|> objVal? g.raw "cmTaxDispute"
    <|> objVal? g.raw "taxDispute"

def hasKey (j : Lean.Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok _ => true
  | .error _ => false

def isL121Bis (j : Lean.Json) : Bool :=
  TaxKernel.K.«itSystemMaterialError».bool j false || TaxKernel.K.«penaltyWaiverOrMoratorium».bool j false

def isIneligible (j : Lean.Json) : Bool :=
  !TaxKernel.K.«uncontestedPaid».bool j true
    || TaxKernel.K.«hasOtherTaxArrears».bool j false
    || TaxKernel.K.«criminalTaxFraudProceedings».bool j false

def isJudicialAidExempt (j : Lean.Json) (st : Stage) : Bool :=
  TaxKernel.K.«impotLiberatoire».bool j false && TaxKernel.K.«judicialAid».bool j false &&
    (st == .administrativeCourt || st == .postFirstInstance)

/-- Statutory cumulative deposit/consignation on the contested amount (XAF).
    * firstAdmin (L 121 (1)(a)): 0 %
    * minfi (L 119, L 121 (1)(b)): 15 %
    * administrativeCourt (L 121 (1)(c)): 15 % + 35 % = 50 % cumulative
    * postFirstInstance (L 121 (5)): 50 % payment + 50 % consignment of the remaining 50 % (= 75 % cumulative) -/
def requiredCumulative (contested : Int) (st : Stage) : Int :=
  let c := pos contested
  match st with
  | .firstAdmin => 0
  | .minfi => divR .down (1500 * c) BP
  | .administrativeCourt => divR .down (5000 * c) BP
  | .postFirstInstance =>
      let paid50 := divR .down (5000 * c) BP
      let remaining := c - paid50
      let consigned := divR .down (5000 * remaining) BP
      paid50 + consigned

def chargeName : String :=
  "Sursis de paiement — acompte/consignation contentieux (LPF art. L 121)"

def stageStatute : Stage → String
  | .firstAdmin =>
      "CGI 2026 LPF art. L 121 (1)(a): sursis de paiement devant le CRI, le DGE ou le DGI — 0 % de la partie contestée (paiement de la partie non contestée requis; art. L 129 supprimé)"
  | .minfi =>
      "CGI 2026 LPF arts. L 119 & L 121 (1)(b): sursis de paiement devant le Ministre des Finances — 15 % de la partie contestée (art. L 129 supprimé)"
  | .administrativeCourt =>
      "CGI 2026 LPF art. L 121 (1)(c): sursis de paiement devant le juge administratif — 35 % supplémentaire après les 15 % de l'art. L 119, soit 50 % cumulés de la partie contestée (art. L 129 supprimé)"
  | .postFirstInstance =>
      "CGI 2026 LPF art. L 121 (5): sursis de paiement au terme de la décision en premier ressort du juge administratif — acquittement de 50 % des impositions contestées et consignation de 50 % de la partie restante, soit 75 % cumulés (art. L 129 supprimé)"

def stayCharge (j : Lean.Json) : Option Charge :=
  let contested := pos (TaxKernel.K.«contestedAmount».int j 0)
  if contested <= 0 then none
  else if isL121Bis j then
    some {
      oecd := .other,
      tax := chargeName,
      event := "l121bis",
      level := .central,
      bearer := .entity,
      base := contested,
      relieved := 0,
      gross := 0,
      credit := 0,
      due := 0,
      statute := "CGI 2026 LPF art. L 121 bis (1): sursis de paiement de plein droit (0 %) pour erreur matérielle imputable au système informatique de l'administration fiscale, remise gracieuse des pénalités ou moratoire"
    }
  else
    match parseStage (TaxKernel.K.«stage».str j "") with
    | none => none
    | some st =>
        if isIneligible j then none
        else if isJudicialAidExempt j st then
          some {
            oecd := .other,
            tax := chargeName,
            event := stageLabel st ++ " (assistance judiciaire)",
            level := .central,
            bearer := .entity,
            base := contested,
            relieved := 0,
            gross := 0,
            credit := 0,
            due := 0,
            statute := "CGI 2026 LPF art. L 121 (6): contribuable relevant de l'impôt libératoire admis à l'assistance judiciaire (loi n° 2009/004 art. 5(2-b)) — exonération des consignations fiscales devant les juridictions administratives (0 %)"
          }
        else
          let gross := requiredCumulative contested st
          let prior := pos (TaxKernel.K.«alreadyPaidOnContested».int j 0)
          let credit := min prior gross
          let due := gross - credit
          some {
            oecd := .other,
            tax := chargeName,
            event := stageLabel st,
            level := .central,
            bearer := .entity,
            base := contested,
            relieved := contested,
            gross := gross,
            credit := credit,
            due := due,
            statute := stageStatute st
          }

def stayCharges (g : CanonGlobal) : List Charge :=
  match disputeObj g with
  | none => []
  | some j =>
      match stayCharge j with
      | none => []
      | some c => [c]

def family : Family :=
  { name := "6000 sursis de paiement — consignation contentieuse (LPF art. L 121, 2026)",
    covers := [],
    run := fun _ g _ => stayCharges g }

def unsupported (g : CanonGlobal) : List String :=
  match disputeObj g with
  | none => []
  | some j =>
      let contested := pos (TaxKernel.K.«contestedAmount».int j 0)
      if contested <= 0 then []
      else
        let stampNote :=
          ["6000 sursis de paiement (CGI 2026 arts. 470 bis & 557 bis): un droit de timbre spécifique distinct de 25 000 F CFA par demande de sursis de paiement s'ajoute séparément (non inclus dans l'acompte L 121)"]
        let l121Bis := isL121Bis j
        let stageRaw := TaxKernel.K.«stage».str j ""
        let stageNote :=
          if !l121Bis && (parseStage stageRaw).isNone then
            [s!"6000 sursis de paiement: stage '{stageRaw}' non reconnu (attendu: cri, dge, dgi, first_admin, minfi, minister, administrative_court, tribunal_administratif, judge, post_first_instance, appeal); aucun acompte calculé"]
          else []
        let ineligNote :=
          if !l121Bis && (parseStage stageRaw).isSome && isIneligible j then
            let reasons :=
              (if !TaxKernel.K.«uncontestedPaid».bool j true then ["partie non contestée impayée"] else [])
              ++ (if TaxKernel.K.«hasOtherTaxArrears».bool j false then ["autres arriérés fiscaux non contestés"] else [])
              ++ (if TaxKernel.K.«criminalTaxFraudProceedings».bool j false then ["poursuites pénales pour fraude fiscale"] else [])
            [s!"6000 sursis de paiement (CGI 2026 LPF art. L 121 (1)): demande irrecevable ({String.intercalate ", " reasons}); aucun sursis accordé et la totalité de l'imposition reste exigible"]
          else []
        let aidNote :=
          if !l121Bis && TaxKernel.K.«judicialAid».bool j false && !TaxKernel.K.«impotLiberatoire».bool j false then
            ["6000 sursis de paiement (CGI 2026 LPF art. L 121 (6)): l'assistance judiciaire ne dispense des consignations fiscales devant les juridictions administratives que pour les contribuables relevant de l'impôt libératoire"]
          else []
        let stageCondNote :=
          if !l121Bis && (parseStage stageRaw).isSome && !isIneligible j && !TaxKernel.K.«uncontestedPaid».hasEntry j then
            ["6000 sursis de paiement (CGI 2026 LPF art. L 121 (1)): paiement de la partie non contestée, absence d'autres arriérés fiscaux et absence de poursuites pénales supposés satisfaits sauf indication contraire dans cmTaxDispute"]
          else []
        stageNote ++ ineligNote ++ aidNote ++ stageCondNote ++ stampNote

-- Unit checks on statutory percentages (contested = 100 000 000 XAF)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard requiredCumulative 100000000 .firstAdmin == 0
#guard requiredCumulative 100000000 .minfi == 15000000
#guard requiredCumulative 100000000 .administrativeCourt == 50000000
#guard requiredCumulative 100000000 .postFirstInstance == 75000000

-- Incremental deposit at administrative court after 15 % paid at MINFI -> 35 000 000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (stayCharge (Lean.Json.mkObj [
  ("contestedAmount", Lean.toJson (100000000 : Int)),
  ("stage", Lean.toJson "administrative_court"),
  ("alreadyPaidOnContested", Lean.toJson (15000000 : Int))
])).map (·.due) == some 35000000

-- Incremental consignment post first-instance after 50 % paid -> 25 000 000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (stayCharge (Lean.Json.mkObj [
  ("contestedAmount", Lean.toJson (100000000 : Int)),
  ("stage", Lean.toJson "post_first_instance"),
  ("alreadyPaidOnContested", Lean.toJson (50000000 : Int))
])).map (·.due) == some 25000000

-- Art. L 121 bis (1): IT material error -> 0
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (stayCharge (Lean.Json.mkObj [
  ("contestedAmount", Lean.toJson (100000000 : Int)),
  ("stage", Lean.toJson "minfi"),
  ("itSystemMaterialError", Lean.toJson true)
])).map (·.due) == some 0

-- Art. L 121 (6): impot liberatoire + judicial aid at administrative court -> 0; non-impot liberatoire -> 50 000 000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (stayCharge (Lean.Json.mkObj [
  ("contestedAmount", Lean.toJson (100000000 : Int)),
  ("stage", Lean.toJson "administrative_court"),
  ("impotLiberatoire", Lean.toJson true),
  ("judicialAid", Lean.toJson true)
])).map (·.due) == some 0
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (stayCharge (Lean.Json.mkObj [
  ("contestedAmount", Lean.toJson (100000000 : Int)),
  ("stage", Lean.toJson "administrative_court"),
  ("impotLiberatoire", Lean.toJson false),
  ("judicialAid", Lean.toJson true)
])).map (·.due) == some 50000000

-- Ineligible under art. L 121 (1): other arrears -> none
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (stayCharge (Lean.Json.mkObj [
  ("contestedAmount", Lean.toJson (100000000 : Int)),
  ("stage", Lean.toJson "minfi"),
  ("hasOtherTaxArrears", Lean.toJson true)
])).isNone

end CmGlobal.Y2026.Req34StayDeposit
