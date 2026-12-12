import CmGlobal.Model
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Cameroon 2026: Fiscal-stamp reuse penalty (100x) and general stamp infraction charges (CGI arts. 476, 477, 491, 494, 496, 497, 547)

Model fix mfx41 for tax year 2026 only (wired into `CmGlobal.Y2026.plan`).

## Official source
* Code Général des Impôts — Édition 2026 (Direction Générale des Impôts du Cameroun, French text, updated to
  1 January 2026, incorporates LF 2026).
  URL: `https://www.impots.cm/sites/default/files/documents/CODE%20GENERAL%20DES%20IMPOTS%202026%20SITE%20DGI%20VERSION%20FRANCAISE.pdf`
  Held copy: `exchange/law/CM/CM_CGI_2026.pdf`
  SHA-256: `374c1d95ba2843dc0d8288cda11b681aed0ebee00bb1730aa9a7d345026025c5`
  Index date: 2026-11-27.

## Statutory provisions verified verbatim (Livre I, Titre VI — Enregistrement, Timbre et Curatelle)
* **Art. 476** (p. 151, in force 2026):
  « Le timbre ou le papier timbré qui a été employé à un acte quelconque ne peut servir pour un autre acte, quand bien
  même le papier n’aurait pas été achevé. »
  Conditions:
  - Prior use of a fiscal stamp (`timbre`) or stamped paper (`papier timbré`) for another act: **input flag / value**
    (`reusedStampValue`, `reusedStampCount`, `reusedDimensionSheets`, `usedStampedPaper`).
  - Unfinished prior act (« quand bien même le papier n’aurait pas été achevé ») does not excuse reuse: **modelled**
    (`unfinishedPriorAct` flag preserves full penalty).
* **Art. 497** (p. 152, in force 2026):
  « Toute infraction à l’Article 476 ci-dessus est passible d’une amende égale au centuple de la valeur des timbres
  ayant déjà servi avec un minimum de 10 000 F CFA. »
  Conditions:
  - Multiplier `100` (« centuple de la valeur des timbres ayant déjà servi »): **modelled**.
  - Statutory floor `10 000 F CFA` (« avec un minimum de 10 000 F CFA »): **modelled** (`max (100 * V) 10000`).
  - Statutory cross-reference / wording note: art. 476 covers both *« le timbre ou le papier timbré »*, whereas art. 497
    refers to *« la valeur des timbres ayant déjà servi »* and imposes 100x (min 10,000 F CFA) on any breach of art. 476,
    compared with the general 1x *droit en sus* (min 10,000 F CFA) under art. 496 for other stamp infractions.
* **Art. 477** (p. 151, in force 2026):
  Prohibits writing two sequential acts on the same stamped sheet, with listed statutory exemptions (ratifications in
  absentia, purchase-price and repayment receipts, seal-lifting records and bailiff notifications on interlocutory
  judgments, authenticated/public-accountant instalment receipts for a single claim or rent term): **input flag**
  (`art477ExemptSequentialAct`, applicable only when loose cancelled stamps are not detached/reused).
* **Art. 491** (p. 152, in force 2026):
  Tax officers may retain contravening instruments unless the offender signs the procès-verbal or pays on the spot
  « l’amende encourue et le droit de timbre »: **input flag** (`includeReplacementDuty`, adds the replacement stamp duty `V`).
* **Art. 494** (p. 152, in force 2026):
  « Pour les droits de timbre perçus par le Service chargé de l’Enregistrement qui ne sont pas majorés de pénalités de
  retard par les textes en vigueur, il est ajouté à compter de la date de la contrainte, des intérêts moratoires calculés
  au taux de 6 % par mois de retard sur la somme reconnue exigible. Tout mois commencé est compté pour un mois entier. »
  **Modelled** when `unpaidStampDutyAfterContrainte > 0` and `monthsAfterContrainte > 0` and
  `alreadySubjectToLatePenalties == false`.
* **Art. 496** (p. 152, in force 2026):
  « Toute infraction à la réglementation sur le timbre est passible d’un droit en sus avec un minimum de F CFA 10 000. »
  **Modelled** (`max V_other 10000`) when `otherInfractionStampValue > 0`.
* **Art. 547 & Sous-Titre II Chapitre II intro** (p. 163, national Cameroonian tariff in force 2026):
  National floor/ceiling 1,000–1,500 F CFA (overriding CEMAC art. 445); standard *timbre de dimension* tariff is
  **1 500 F CFA** across all three formats (`papier registre 42x54`, `papier normal 29,7x42`, `demi-feuille 21x29,7`):
  **modelled** (`dimensionStampTariff = 1500` for `reusedDimensionSheets`).
* **Art. 7(C)(3)** (p. 21, in force 2026):
  « Ne sont pas admises en déduction des bénéfices soumis à l’impôt : les transactions, amendes, confiscations,
  pénalités de toute nature mises à la charge des contrevenants aux dispositions légales, économiques et fiscales. »
  Reported in `unsupported` notes for companies (IS profit is supplied pre-computed in `company.profit`).
* **Art. 425** (p. 143, in force 2026): joint and several liability (*solidarité*) among co-signatories and officers:
  **not modelled** (single-entity model; noted when applicable).

## Input keys (`cmFiscalStamp` or `fiscalStamp` object on `company`, `household`, or top-level JSON)
* `reusedStampValue` (Int, XAF, default `0`): face value of previously used fiscal stamps (unit value if
  `reusedStampCount` is present, or total face value if `reusedStampCount` is omitted).
* `reusedStampCount` (Int, optional, default `1` when omitted): count of reused stamps of face value `reusedStampValue`.
* `reusedDimensionSheets` (Int, default `0`): count of standard Cameroonian *timbre de dimension* sheets (1,500 F CFA
  each under CGI art. 547) reused in breach of art. 476.
* `unfinishedPriorAct` (Bool, default `false`): records that the prior act was unfinished (no exemption under art. 476).
* `usedStampedPaper` (Bool, default `false`): records that reused material was *papier timbré* rather than loose stamps.
* `art477ExemptSequentialAct` (Bool, default `false`): statutory art. 477 exemption for permitted consecutive acts on one
  stamped sheet (0 fine unless `detachedLooseStamps` is `true`).
* `detachedLooseStamps` (Bool, default `false`): loose previously cancelled stamps were detached/reused (bars art. 477
  sequential-act exemption).
* `includeReplacementDuty` (Bool, default `false`): when `true`, also emits the CGI art. 491 replacement stamp duty (`V`).
* `otherInfractionStampValue` (Int, XAF, default `0`): stamp value subject to the general art. 496 *droit en sus*
  (`max V 10000`).
* `unpaidStampDutyAfterContrainte` (Int, XAF, default `0`) & `monthsAfterContrainte` (Int, default `0`): base and
  started months for CGI art. 494 moratory interest (6 % per month), applied only when `alreadySubjectToLatePenalties`
  (Bool, default `false`) is `false`.
-/

namespace CmGlobal.Y2026.Req41StampReusePenalty
open TaxKernel TaxKernel.Global

/-- CGI art. 497: fine equals 100 times (`centuple`) the value of previously used stamps. -/
def reusePenaltyMultiplier : Int := 100

/-- CGI arts. 496 & 497: statutory minimum fine of 10,000 F CFA. -/
def minimumFine : Int := 10000

/-- CGI art. 547 (Cameroon 2026): standard timbre de dimension tariff across all three paper formats. -/
def dimensionStampTariff : Int := 1500

/-- CGI art. 494: moratory interest of 6 % (600 bps) per started month after contrainte. -/
def moratoryMonthlyBps : Int := 600

def reusePenaltyName : String :=
  "Amende pour réutilisation de timbres fiscaux (CGI arts. 476 & 497)"

def replacementDutyName : String :=
  "Droit de timbre de régularisation (CGI art. 491)"

def generalInfractionName : String :=
  "Droit en sus pour infraction à la réglementation sur le timbre (CGI art. 496)"

def moratoryInterestName : String :=
  "Intérêts moratoires sur droits de timbre après contrainte (CGI art. 494)"

def objVal? (j : Lean.Json) (k : String) : Option Lean.Json :=
  match j.getObjVal? k with
  | .ok (.obj m) => some (.obj m)
  | _ => none

def hasKey (j : Lean.Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok _ => true
  | .error _ => false

def stampObj (g : CanonGlobal) : Option Lean.Json :=
  let subKey := if g.entity == .company then "company" else "household"
  let sub := match g.raw.getObjVal? subKey with
    | .ok j => j
    | .error _ => Lean.Json.mkObj []
  objVal? sub "cmFiscalStamp"
    <|> objVal? sub "fiscalStamp"
    <|> objVal? g.raw "cmFiscalStamp"
    <|> objVal? g.raw "fiscalStamp"

/-- Total face value (XAF) of previously used stamps and/or stamped dimension sheets in an art. 476 event. -/
def totalReusedValue (j : Lean.Json) : Int :=
  let rawVal := pos (TaxKernel.K.«reusedStampValue».int j 0)
  let count := if TaxKernel.K.«reusedStampCount».hasEntry j then pos (TaxKernel.K.«reusedStampCount».int j 0) else 1
  let sheets := pos (TaxKernel.K.«reusedDimensionSheets».int j 0)
  rawVal * count + dimensionStampTariff * sheets

/-- CGI art. 497: `max (100 * V) 10000` for any positive reused stamp value `V`, else `0`. -/
def reuseFine (reusedVal : Int) : Int :=
  let v := pos reusedVal
  if v <= 0 then 0 else max (reusePenaltyMultiplier * v) minimumFine

/-- CGI art. 496: general stamp infraction *droit en sus* (`max V 10000`) for positive `V`, else `0`. -/
def generalInfractionFine (stampVal : Int) : Int :=
  let v := pos stampVal
  if v <= 0 then 0 else max v minimumFine

/-- CGI art. 494: 6 % per started month after contrainte on stamp duties not subject to late penalties. -/
def moratoryInterest (unpaidDuty : Int) (months : Int) : Int :=
  let b := pos unpaidDuty
  let m := pos months
  if b <= 0 || m <= 0 then 0
  else divR .down (moratoryMonthlyBps * b * m) BP

def isArt477Exempt (j : Lean.Json) : Bool :=
  TaxKernel.K.«art477ExemptSequentialAct».bool j false && !TaxKernel.K.«detachedLooseStamps».bool j false

def stampChargesFromJson (j : Lean.Json) : List Charge :=
  let reusedV := totalReusedValue j
  let art476Charges : List Charge :=
    if reusedV <= 0 then []
    else if isArt477Exempt j then
      [{
        oecd := .other,
        tax := reusePenaltyName,
        event := "art_477_exempt_sequential_act",
        level := .central,
        bearer := .entity,
        base := reusedV,
        relieved := 0,
        gross := 0,
        credit := 0,
        due := 0,
        statute := "CGI 2026 art. 477: acte consécutif sur la même feuille de papier timbré relevant d'une exemption légale (ratification, quittance de prix/remboursement, levée de scellés/signification d'huissier, ou quittances authentiques d'acompte d'une même créance ou d'un même terme de loyer) — aucune amende"
      }]
    else
      let fine := reuseFine reusedV
      let ev :=
        if TaxKernel.K.«unfinishedPriorAct».bool j false then "stamp_reuse_unfinished_act"
        else if TaxKernel.K.«usedStampedPaper».bool j false || pos (TaxKernel.K.«reusedDimensionSheets».int j 0) > 0 then
          "stamped_paper_reuse"
        else "stamp_reuse"
      let fineCharge : Charge := {
        oecd := .other,
        tax := reusePenaltyName,
        event := ev,
        level := .central,
        bearer := .entity,
        base := reusedV,
        relieved := reusedV,
        gross := fine,
        credit := 0,
        due := fine,
        statute := "CGI 2026 arts. 476 & 497 (Édition officielle DGI 2026): interdiction de réutiliser un timbre ou papier timbré ayant déjà servi à un autre acte, même inachevé (art. 476); amende égale au centuple (100x) de la valeur des timbres ayant déjà servi avec un minimum de 10 000 F CFA (art. 497)"
      }
      let replCharges : List Charge :=
        if TaxKernel.K.«includeReplacementDuty».bool j false then
          [{
            oecd := .other,
            tax := replacementDutyName,
            event := "replacement_stamp_duty",
            level := .central,
            bearer := .entity,
            base := reusedV,
            relieved := reusedV,
            gross := reusedV,
            credit := 0,
            due := reusedV,
            statute := "CGI 2026 arts. 491 & 547: régularisation sur le champ exigeant l'acquittement du droit de timbre en sus de l'amende encourue (tarif national du timbre de dimension : 1 500 F CFA par feuille)"
          }]
        else []
      fineCharge :: replCharges
  let otherV := pos (TaxKernel.K.«otherInfractionStampValue».int j 0)
  let art496Charges : List Charge :=
    if otherV <= 0 then []
    else
      let fine := generalInfractionFine otherV
      [{
        oecd := .other,
        tax := generalInfractionName,
        event := "general_stamp_infraction",
        level := .central,
        bearer := .entity,
        base := otherV,
        relieved := otherV,
        gross := fine,
        credit := 0,
        due := fine,
        statute := "CGI 2026 art. 496 (Édition officielle DGI 2026): toute infraction à la réglementation sur le timbre est passible d'un droit en sus (100 %) avec un minimum de 10 000 F CFA"
      }]
  let mBase := pos (TaxKernel.K.«unpaidStampDutyAfterContrainte».int j 0)
  let mMonths := pos (TaxKernel.K.«monthsAfterContrainte».int j 0)
  let art494Charges : List Charge :=
    if mBase <= 0 || mMonths <= 0 || TaxKernel.K.«alreadySubjectToLatePenalties».bool j false then []
    else
      let interest := moratoryInterest mBase mMonths
      [{
        oecd := .other,
        tax := moratoryInterestName,
        event := "contrainte_moratory_interest",
        level := .central,
        bearer := .entity,
        base := mBase,
        relieved := mBase,
        gross := interest,
        credit := 0,
        due := interest,
        statute := "CGI 2026 art. 494: intérêts moratoires de 6 % par mois de retard (tout mois commencé compté entier) à compter de la date de la contrainte sur les droits de timbre non majorés de pénalités de retard"
      }]
  art476Charges ++ art496Charges ++ art494Charges

def stampCharges (g : CanonGlobal) : List Charge :=
  match stampObj g with
  | none => []
  | some j => stampChargesFromJson j

def family : Family :=
  { name := "6000 amende pour réutilisation de timbres fiscaux (CGI arts. 476 & 497, 2026)",
    covers := [],
    run := fun _ g _ => stampCharges g }

def unsupported (g : CanonGlobal) : List String :=
  match stampObj g with
  | none => []
  | some j =>
      let reusedV := totalReusedValue j
      let otherV := pos (TaxKernel.K.«otherInfractionStampValue».int j 0)
      let exempt477 := isArt477Exempt j
      let hasPenalty := (reusedV > 0 && !exempt477) || otherV > 0
      let isNonDeductibleNote :=
        if g.entity == .company && hasPenalty then
          ["6000 timbres fiscaux (CGI 2026 art. 7(C)(3)): les amendes et pénalités fiscales (arts. 496 et 497) ne sont pas admises en déduction des bénéfices soumis à l'IS"]
        else []
      let replNote :=
        if reusedV > 0 && !exempt477 && !TaxKernel.K.«includeReplacementDuty».bool j false then
          ["6000 timbres fiscaux (CGI 2026 art. 491): la régularisation de l'acte en contravention requiert le paiement du droit de timbre de remplacement en plus de l'amende de l'art. 497 (passer includeReplacementDuty: true pour l'inclure)"]
        else []
      let paperWordingNote :=
        if reusedV > 0 && !exempt477 && (TaxKernel.K.«usedStampedPaper».bool j false || pos (TaxKernel.K.«reusedDimensionSheets».int j 0) > 0) then
          ["6000 timbres fiscaux (CGI 2026 arts. 476 & 497): l'art. 476 vise à la fois le timbre et le papier timbré alors que l'art. 497 mentionne la valeur des timbres ayant déjà servi (100x, min 10 000 F CFA), par opposition au droit en sus (1x, min 10 000 F CFA) de l'art. 496"]
        else []
      let solidarityNote :=
        if hasPenalty then
          ["6000 timbres fiscaux (CGI 2026 art. 425): la solidarité entre signataires d'actes synallagmatiques, prêteurs/emprunteurs et officiers ministériels pour le paiement des droits et amendes n'est pas ventilée entre codébiteurs"]
        else []
      isNonDeductibleNote ++ replNote ++ paperWordingNote ++ solidarityNote

-- Unit checks on statutory formulas (CGI 2026 arts. 476, 477, 491, 494, 496, 497, 547)
-- Art. 497 floor (10 000 F CFA) binds up to 100 F CFA; 100x binds from 101 F CFA upward
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard reuseFine 0 == 0
#guard reuseFine 50 == 10000
#guard reuseFine 100 == 10000
#guard reuseFine 101 == 10100
#guard reuseFine 1500 == 150000
#guard reuseFine 100000 == 10000000

-- Standard Cameroonian timbre de dimension (1 500 F CFA, art. 547): 1 sheet -> 150 000 F CFA; 6 sheets -> 900 000 F CFA
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (stampChargesFromJson (Lean.Json.mkObj [
  ("reusedDimensionSheets", Lean.toJson (1 : Int))
])).map (·.due) == [150000]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (stampChargesFromJson (Lean.Json.mkObj [
  ("reusedDimensionSheets", Lean.toJson (6 : Int))
])).map (·.due) == [900000]

-- Unit value * count: 10 stamps of 1 500 F CFA = 15 000 F CFA -> 1 500 000 F CFA fine
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (stampChargesFromJson (Lean.Json.mkObj [
  ("reusedStampValue", Lean.toJson (1500 : Int)),
  ("reusedStampCount", Lean.toJson (10 : Int))
])).map (·.due) == [1500000]

-- Unfinished prior act still incurs full 100x penalty under art. 476
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (stampChargesFromJson (Lean.Json.mkObj [
  ("reusedStampValue", Lean.toJson (1500 : Int)),
  ("unfinishedPriorAct", Lean.toJson true)
])).map (·.due) == [150000]

-- Art. 477 statutory exemption for permitted consecutive acts -> 0 fine; barred if detachedLooseStamps = true
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (stampChargesFromJson (Lean.Json.mkObj [
  ("reusedDimensionSheets", Lean.toJson (1 : Int)),
  ("art477ExemptSequentialAct", Lean.toJson true)
])).map (·.due) == [0]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (stampChargesFromJson (Lean.Json.mkObj [
  ("reusedStampValue", Lean.toJson (1500 : Int)),
  ("art477ExemptSequentialAct", Lean.toJson true),
  ("detachedLooseStamps", Lean.toJson true)
])).map (·.due) == [150000]

-- Art. 491 replacement duty combined with art. 497 fine
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (stampChargesFromJson (Lean.Json.mkObj [
  ("reusedStampValue", Lean.toJson (1500 : Int)),
  ("includeReplacementDuty", Lean.toJson true)
])).map (·.due) == [150000, 1500]

-- Art. 496 general stamp infraction: floor 10 000 F CFA vs 1x droit en sus
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard generalInfractionFine 0 == 0
#guard generalInfractionFine 1500 == 10000
#guard generalInfractionFine 25000 == 25000

-- Art. 494 moratory interest: 6 % per month * 3 months on 100 000 F CFA = 18 000 F CFA
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard moratoryInterest 100000 3 == 18000

end CmGlobal.Y2026.Req41StampReusePenalty
