import FrGlobal.Other
import TaxKernel.Keys

/-!
# FR 2026: Indirect-tax penalties for ticketing infractions (CGI art. 1791 bis I) and rum-quota diversion (CGI art. 1795 bis)

## Official 2026 sources (held Légifrance consolidated texts & official DGFIP / DGDDI pages)
1. **Code général des impôts (CGI)**, arts. 290 quater, 362, 363, 1724, 1791-0, 1791 bis I, 1795 bis:
   Légifrance consolidated text (`https://www.legifrance.gouv.fr/codes/texte_lc/LEGITEXT000006069577/`),
   held copy `global/gitlaw/text/france-law/codes/code-general-des-impots-cgi/@HEAD.txt`,
   SHA-256 `bb6d586d20cefeb8e866ff7088d9715225b8e074733bc548866e6a9b856847d6`.
   - Year in force: **2026**.
   - `CGI art. 1791`: **absent** from 2026 consolidated HEAD (repealed effective 1 May 2026 by
     Ordonnance n° 2026-265 du 8 avril 2026, art. 11).
   - `CGI art. 1791-0` (eff. 1 May 2026, Ord. n° 2026-265 art. 11):
     « Les infractions réprimées par les dispositions du présent C sont recherchées, constatées,
     poursuivies et jugées dans les conditions prévues par les dispositions du code des douanes. »
   - `CGI art. 1791 bis I` (eff. 1 May 2026, Ord. n° 2026-265 art. 11):
     « I. - Pour les infractions à l'article 290 quater, le montant de l'amende prévue au 1° de
     l'article 1791 est compris entre 15 € et 30 €. »
   - `CGI art. 1795 bis` (eff. 1 July 2025, Ord. n° 2023-1210 du 20 décembre 2023, art. 43):
     « Toute manœuvre ayant pour but ou pour résultat de détourner le régime contingentaire des
     rhums et tafias prévu à l'article 362 et aux textes d'application est punie des sanctions
     prévues à l'article 1791. »
   - `CGI art. 290 quater` (in force throughout 2026; repealed 1 Jan 2027 by Ord. n° 2025-1247):
     I: « Sur les lieux où sont organisés des spectacles comportant un prix d'entrée, les exploitants
     doivent délivrer un billet à chaque spectateur ou enregistrer et conserver dans un système
     informatisé les données relatives à l'entrée, avant l'accès au lieu du spectacle. »
     II: « Lorsqu'ils ne délivrent pas de billets d'entrée et qu'ils ne disposent pas d'un système
     informatisé prévu au I, les exploitants de discothèques et de cafés-dansants sont tenus de
     remettre à leurs clients un ticket émis par une caisse enregistreuse. »
     III: « Les infractions aux dispositions du présent article ainsi qu'aux textes pris pour leur
     application sont recherchées, constatées, poursuivies et sanctionnées comme en matière de
     contributions indirectes. »
   - `CGI art. 362`: « Peuvent être exportés des départements français d'outre-mer vers la France
     métropolitaine en exemption de la soulte et jusqu'à concurrence d'une quantité annuelle de
     153 000 hectolitres d'alcool pur les rhums et tafias traditionnels qui répondent aux conditions
     de l'article 3 du décret n° 88-416 du 22 avril 1988 et ne titrant pas plus de 90 % vol. »
   - `CGI art. 363`: « Les infractions aux prescriptions des textes législatifs ou réglementaires
     relatifs au régime du rhum sont constatées et poursuivies selon les règles du code des douanes
     applicables aux contributions indirectes. »
   - `CGI art. 1724`: rounding to the nearest euro (`divR .halfUp`).

2. **Code des impositions sur les biens et services (CIBS)**, arts. L. 313-15, L. 313-20, L. 313-24 à L. 313-26:
   Légifrance consolidated text (`https://www.legifrance.gouv.fr/codes/texte_lc/LEGITEXT000044595989/`),
   held copy `global/gitlaw/text/france-law/codes/code-des-impositions-sur-les-biens-et-services/@HEAD.txt`,
   SHA-256 `6fec66a4d2190e08863b516f6b427c0f33fe1579dace2a2874d5a2d2d1b8847e`.
   Reduced excise rate on traditional DOM rum within the 153 000 hlap/year quota vs standard alcohol rate.

3. **Official DGDDI 2026 alcohol excise tariffs** (Arrêté du 24 décembre 2025):
   `https://www.douane.gouv.fr/fiche/droits-des-alcools-et-boissons-alcooliques` (updated 08/10/2026,
   SHA-256 `8843e6e0d6554145337b65f89dd1222049d9069caa9546fa7c4a9e12454e6605`):
   - « Rhums des DOM » (`CIBS L. 313-24, L. 313-25`): **966,75 €/hlap** (2026).
   - « Autres alcools » (`CIBS L. 313-15, L. 313-20`): **1 932,42 €/hlap** (2026).
   - 2026 excise rate differential on diverted DOM traditional rum: `1 932,42 - 966,75 = 965,67 €/hlap`
     (`96567` euro-cents per hlap).

4. **Official DGFIP BOFiP `BOI-CF-IOR-60-60`** (in force since 12/09/2012):
   `https://bofip.impots.gouv.fr/bofip/4923-PGP.html/identifiant=BOI-CF-IOR-60-60-20120912`
   (SHA-256 `c8be5da7fd033477954000ba136cb750dbdacff6c2d341c10d1ac9c44baec615`):
   - §80: « Les infractions à la législation sur la billetterie sont punies d'une amende, d'une pénalité
     dont le montant est compris entre une et trois fois celui des droits, taxes, redevances, soultes ou
     autres impositions fraudés ou compromis, sans préjudice de la confiscation des objets, produits ou
     marchandises saisis en contravention, ainsi que de la confiscation des biens et avoirs qui sont le
     produit direct ou indirect de l'infraction prévues à l'article 1791 du CGI. Le calcul de la pénalité
     proportionnelle s'effectue à partir de la TVA réellement fraudée, ou plus généralement, de la TVA
     susceptible d'avoir été éludée (droits compromis) par billet en infraction. »
   - §90: « La saisie préalable à la confiscation porte sur la recette correspondant aux entrées
     irrégulières déterminées par les verbalisants. »

## Cross-reference status from 1 May 2026
Ordonnance n° 2026-265 du 8 avril 2026 (art. 11, effective 1 May 2026) repealed CGI art. 1791 while
leaving active cross-references to art. 1791 in CGI arts. 1791 bis I (« l'amende prévue au 1° de
l'article 1791 ») and 1795 bis (« les sanctions prévues à l'article 1791 »).
- `cgi1791ApplyLiteralPostMay2026 = false` (default): computes the substantive penalties referenced by
  arts. 1791 bis I and 1795 bis (pre-1-May-2026 / substantive operation).
- `cgi1791ApplyLiteralPostMay2026 = true`: reflects the literal post-1-May-2026 CGI text where art. 1791
  no longer exists in the CGI, returning 0 EUR for both provisions.

## Conditions audit
- Taxable entity (company, 2026): modelled (`g.entity == .company && g.year == 2026`).
- Ticketing infraction under CGI art. 290 quater (live-show venues I, discothèques/cafés-dansants II):
  input flag (`cgi1791TicketingBreaches`, `cgi1791TicketingEvadedVatEur`, `cgi1791TicketingConfiscationEur`).
- Ticketing fixed fine range 15 €–30 € (`CGI art. 1791 bis I`): modelled (clamped `[15, 30]`).
- Proportional penalty range 1×–3× (`BOI-CF-IOR-60-60` §80): modelled (clamped `[1, 3]`).
- Rum-quota diversion under CGI art. 362 / CIBS L. 313-24..26 (153 000 hlap/yr DOM quota, <= 90 % vol):
  input flag (`cgi1795RumDivertedHlap` / `cgi1795RumDivertedLitresAp`, `cgi1795RumEvadedDutyEur`,
  `cgi1795RumEvadedSoulteEur`, `cgi1795RumConfiscationEur`); 2026 excise differential `965,67 €/hlap` modelled.
- General fixed fine under pre-repeal CGI art. 1791 1° for art. 1795 bis: not hardcoded because repealed
  art. 1791 is absent from held 2026 CGI HEAD; accepted as an explicit input `cgi1795RumFixedFinePerBreach`.
- Judicial / customs procedural mitigation and administrative transactions (Code des douanes, art. 1791-0):
  not modelled (selectable via `cgi1791PenaltyLevel` `"min"` / `"max"` or explicit multiplier / fine).

## Input keys (read from `company`, falling back to top-level JSON)
- `cgi1791PenaltyLevel` (String, default `"max"`): `"min"` (15 EUR/breach, 1x proportional) or `"max"` (30 EUR/breach, 3x proportional).
- `cgi1791ProportionalMult` (Int, default `0` = from `cgi1791PenaltyLevel`): explicit proportional multiplier clamped to `[1, 3]`.
- `cgi1791ApplyLiteralPostMay2026` (Bool, default `false`): `true` models the post-1-May-2026 repealed art. 1791 cross-reference (0 EUR).
- `cgi1791TicketingBreaches` (Int, default `0`): number of CGI art. 290 quater ticketing infractions.
- `cgi1791TicketingFinePerBreach` (Int, default `0` = from `cgi1791PenaltyLevel`): fixed fine per breach in EUR, clamped to `[15, 30]`.
- `cgi1791TicketingEvadedVatEur` (Int, default `0`): evaded or compromised VAT in EUR (`BOI-CF-IOR-60-60` §80).
- `cgi1791TicketingConfiscationEur` (Int, default `0`): irregular entry receipts seized for confiscation in EUR (`BOI-CF-IOR-60-60` §80-90).
- `cgi1795RumDivertedHlap` (Int, default `0`): diverted DOM traditional rum volume in hectolitres of pure alcohol (`hlap`).
- `cgi1795RumDivertedLitresAp` (Int, default `0`): diverted DOM traditional rum volume in litres of pure alcohol (`1 hlap = 100 L ap`).
- `cgi1795RumEvadedDutyEur` (Int, default `0`): additional explicit evaded/compromised excise duties in EUR.
- `cgi1795RumEvadedSoulteEur` (Int, default `0`): evaded/compromised `soulte` under CGI art. 362 in EUR.
- `cgi1795RumBreaches` (Int, default `0`): number of CGI art. 1795 bis infractions (used with `cgi1795RumFixedFinePerBreach`).
- `cgi1795RumFixedFinePerBreach` (Int, default `0`): explicit fixed fine per rum-quota infraction in EUR.
- `cgi1795RumConfiscationEur` (Int, default `0`): value of seized goods or direct/indirect proceeds in EUR (`BOI-CF-IOR-60-60` §80).
-/

namespace FrGlobal.Y2026.Req92IndirectPenalties
open TaxKernel TaxKernel.Global

/-- 2026 DGDDI standard alcohol excise tariff in euro-cents per hlap (`CIBS L. 313-15, L. 313-20`: 1 932,42 €/hlap). -/
def standardAlcoholRateCentsPerHlap2026 : Int := 193242

/-- 2026 DGDDI DOM traditional rum quota tariff in euro-cents per hlap (`CIBS L. 313-24, L. 313-25`: 966,75 €/hlap). -/
def domRumQuotaRateCentsPerHlap2026 : Int := 96675

/-- 2026 excise rate differential on diverted DOM traditional rum in euro-cents per hlap (965,67 €/hlap). -/
def domRumDiffCentsPerHlap2026 : Int :=
  standardAlcoholRateCentsPerHlap2026 - domRumQuotaRateCentsPerHlap2026

/-- CGI art. 1791 bis I statutory ticketing fine bounds (EUR per breach). -/
def ticketingFineMinEur : Int := 15
def ticketingFineMaxEur : Int := 30

/-- CGI art. 1791 / BOI-CF-IOR-60-60 §80 proportional penalty multiplier bounds. -/
def proportionalMultMin : Int := 1
def proportionalMultMax : Int := 3

inductive PenaltyLevel where
  | min
  | max
  deriving BEq, Repr

private def trimStr (s : String) : String :=
  let cs := (s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace
  String.ofList cs.reverse

def parsePenaltyLevel (s : String) : PenaltyLevel :=
  match (trimStr s).toLower with
  | "min" | "minimum" | "low" => .min
  | _ => .max

def clampInt (lo hi x : Int) : Int :=
  if x < lo then lo else if x > hi then hi else x

structure IndirectPenaltiesInput where
  penaltyLevel : PenaltyLevel := .max
  proportionalMultOverride : Int := 0
  applyLiteralPostMay2026 : Bool := false
  ticketingBreaches : Int := 0
  ticketingFineOverride : Int := 0
  ticketingEvadedVatEur : Int := 0
  ticketingConfiscationEur : Int := 0
  rumDivertedHlap : Int := 0
  rumDivertedLitresAp : Int := 0
  rumEvadedDutyEur : Int := 0
  rumEvadedSoulteEur : Int := 0
  rumBreaches : Int := 0
  rumFixedFinePerBreach : Int := 0
  rumConfiscationEur : Int := 0
  deriving Repr

def effectiveTicketingFinePerBreach (inp : IndirectPenaltiesInput) : Int :=
  if inp.ticketingFineOverride > 0 then
    clampInt ticketingFineMinEur ticketingFineMaxEur inp.ticketingFineOverride
  else
    match inp.penaltyLevel with
    | .min => ticketingFineMinEur
    | .max => ticketingFineMaxEur

def effectiveProportionalMult (inp : IndirectPenaltiesInput) : Int :=
  if inp.proportionalMultOverride > 0 then
    clampInt proportionalMultMin proportionalMultMax inp.proportionalMultOverride
  else
    match inp.penaltyLevel with
    | .min => proportionalMultMin
    | .max => proportionalMultMax

/-- 2026 alcohol excise differential (EUR, rounded half-up per CGI art. 1724) on diverted DOM rum volume. -/
def rumExciseDiffEur (hlap litresAp : Int) : Int :=
  let totalLitresAp := max 0 hlap * 100 + max 0 litresAp
  if totalLitresAp ≤ 0 then 0
  else divR .halfUp (totalLitresAp * domRumDiffCentsPerHlap2026) 10000

/-- Total evaded/compromised duties and soulte base (EUR) for CGI art. 1795 bis. -/
def rumEvadedBaseEur (inp : IndirectPenaltiesInput) : Int :=
  rumExciseDiffEur inp.rumDivertedHlap inp.rumDivertedLitresAp
    + max 0 inp.rumEvadedDutyEur
    + max 0 inp.rumEvadedSoulteEur

/-- Compute all CGI art. 1791 bis I and art. 1795 bis charges for a 2026 company record. -/
def computeCharges (inp : IndirectPenaltiesInput) : List Charge :=
  if inp.applyLiteralPostMay2026 then
    -- Post-1-May-2026 literal CGI text: Ord. n° 2026-265 art. 11 repealed CGI art. 1791 while
    -- arts. 1791 bis I and 1795 bis still cross-reference art. 1791 -> 0 EUR.
    []
  else
    let mult := effectiveProportionalMult inp
    let tickFineRate := effectiveTicketingFinePerBreach inp
    let tickBreaches := max 0 inp.ticketingBreaches
    let tickFixed :=
      if tickBreaches ≤ 0 then []
      else
        let due := tickBreaches * tickFineRate
        [flatCharge .excise "5121 Amende billetterie (CGI art. 1791 bis I, 290 quater)" due
          (base := tickBreaches)
          (statute := "CGI art. 1791 bis I, art. 290 quater (amende 15-30 EUR/infraction; renvoi art. 1791 1° abroge 1.5.2026 Ord. 2026-265 art. 11)")]
    let tickVat := max 0 inp.ticketingEvadedVatEur
    let tickProp :=
      if tickVat ≤ 0 then []
      else
        let due := tickVat * mult
        [flatCharge .excise "5121 Penalite proportionnelle billetterie (CGI art. 1791 bis I, 1791)" due
          (base := tickVat)
          (statute := "CGI art. 1791 bis I, art. 290 quater III, BOI-CF-IOR-60-60 §80 (1x-3x TVA fraudee ou compromise)")]
    let tickConf := max 0 inp.ticketingConfiscationEur
    let tickConfList :=
      if tickConf ≤ 0 then []
      else
        [flatCharge .excise "5121 Confiscation recettes billetterie (CGI art. 1791 bis I, 1791)" tickConf
          (base := tickConf)
          (statute := "CGI art. 1791 bis I, art. 290 quater III, BOI-CF-IOR-60-60 §80-90 (confiscation recettes irregulieres)")]
    let rumBase := rumEvadedBaseEur inp
    let rumProp :=
      if rumBase ≤ 0 then []
      else
        let due := rumBase * mult
        [flatCharge .excise "5121 Penalite proportionnelle detournement contingent rhum (CGI art. 1795 bis, 362)" due
          (base := rumBase)
          (statute := "CGI art. 1795 bis, art. 362, CIBS L. 313-15/20/24-26, DGDDI 2026 (965,67 EUR/hlap = 1932,42 - 966,75; 1x-3x droits/soulte; renvoi art. 1791 abroge 1.5.2026 Ord. 2026-265 art. 11)")]
    let rumFixedRate := max 0 inp.rumFixedFinePerBreach
    let rumFixed :=
      if rumFixedRate ≤ 0 then []
      else
        let count := if inp.rumBreaches > 0 then inp.rumBreaches else 1
        let due := count * rumFixedRate
        [flatCharge .excise "5121 Amende detournement contingent rhum (CGI art. 1795 bis)" due
          (base := count)
          (statute := "CGI art. 1795 bis, art. 362 (amende art. 1791 1° fournie en parametre; art. 1791 abroge 1.5.2026 Ord. 2026-265 art. 11)")]
    let rumConf := max 0 inp.rumConfiscationEur
    let rumConfList :=
      if rumConf ≤ 0 then []
      else
        [flatCharge .excise "5121 Confiscation detournement contingent rhum (CGI art. 1795 bis, 1791)" rumConf
          (base := rumConf)
          (statute := "CGI art. 1795 bis, art. 362, BOI-CF-IOR-60-60 §80 (confiscation marchandises/produits saisis)")]
    tickFixed ++ tickProp ++ tickConfList ++ rumProp ++ rumFixed ++ rumConfList

def totalDue (inp : IndirectPenaltiesInput) : Int :=
  (computeCharges inp).foldl (fun acc c => acc + c.due) 0

private def hasKey (j : Lean.Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

private def strField2 (co raw : Lean.Json) (k : String) : String :=
  if hasKey co k then (co.getObjValD k).getStr?.toOption.getD ""
  else (raw.getObjValD k).getStr?.toOption.getD ""

private def intField2 (co raw : Lean.Json) (k : String) (dflt : Int := 0) : Int :=
  if hasKey co k then intField co k dflt
  else if hasKey raw k then intField raw k dflt
  else dflt

private def boolField2 (co raw : Lean.Json) (k : String) (dflt : Bool := false) : Bool :=
  if hasKey co k then boolField co k dflt
  else if hasKey raw k then boolField raw k dflt
  else dflt

def family : Family :=
  { name := "5121 Sanctions contributions indirectes billetterie et contingent rhum (CGI art. 1791 bis I, 1795 bis)",
    covers := [.excise],
    run := fun _ g _ =>
      if g.entity != .company || g.year != 2026 then [] else
      let co := g.raw.getObjValD TaxKernel.K.«company».name
      let inp : IndirectPenaltiesInput :=
        { penaltyLevel := parsePenaltyLevel (strField2 co g.raw "cgi1791PenaltyLevel"),
          proportionalMultOverride := intField2 co g.raw "cgi1791ProportionalMult" 0,
          applyLiteralPostMay2026 := boolField2 co g.raw "cgi1791ApplyLiteralPostMay2026" false,
          ticketingBreaches := intField2 co g.raw "cgi1791TicketingBreaches" 0,
          ticketingFineOverride := intField2 co g.raw "cgi1791TicketingFinePerBreach" 0,
          ticketingEvadedVatEur := intField2 co g.raw "cgi1791TicketingEvadedVatEur" 0,
          ticketingConfiscationEur := intField2 co g.raw "cgi1791TicketingConfiscationEur" 0,
          rumDivertedHlap := intField2 co g.raw "cgi1795RumDivertedHlap" 0,
          rumDivertedLitresAp := intField2 co g.raw "cgi1795RumDivertedLitresAp" 0,
          rumEvadedDutyEur := intField2 co g.raw "cgi1795RumEvadedDutyEur" 0,
          rumEvadedSoulteEur := intField2 co g.raw "cgi1795RumEvadedSoulteEur" 0,
          rumBreaches := intField2 co g.raw "cgi1795RumBreaches" 0,
          rumFixedFinePerBreach := intField2 co g.raw "cgi1795RumFixedFinePerBreach" 0,
          rumConfiscationEur := intField2 co g.raw "cgi1795RumConfiscationEur" 0 }
      computeCharges inp }

/-! ### Statutory verification guards (2026 CGI arts. 1791 bis I, 1795 bis, 362 & DGDDI 2026 alcohol tariffs) -/

-- Empty input produces no charges (bare FR_exc1791 unaffected)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (computeCharges {}).map (·.due) == []

-- 2026 DGDDI rum excise rate differential (1 932,42 - 966,75 = 965,67 €/hlap)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard domRumDiffCentsPerHlap2026 == 96567
#guard rumExciseDiffEur 1 0 == 966
#guard rumExciseDiffEur 10 0 == 9657
#guard rumExciseDiffEur 100 0 == 96567
#guard rumExciseDiffEur 0 50 == 483

-- CGI art. 1791 bis I ticketing fine (15-30 EUR/breach) + BOI-CF-IOR-60-60 §80 proportional & confiscation
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard totalDue { ticketingBreaches := 1 } == 30
#guard totalDue { ticketingBreaches := 1, penaltyLevel := .min } == 15
#guard totalDue { ticketingBreaches := 10 } == 300
#guard totalDue { ticketingBreaches := 10, penaltyLevel := .min } == 150
#guard totalDue { ticketingBreaches := 10, ticketingFineOverride := 20 } == 200
#guard totalDue { ticketingBreaches := 10, ticketingFineOverride := 5 } == 150   -- clamped to 15 EUR floor
#guard totalDue { ticketingBreaches := 10, ticketingFineOverride := 100 } == 300 -- clamped to 30 EUR ceiling
#guard totalDue { ticketingBreaches := 10, ticketingEvadedVatEur := 1000, penaltyLevel := .min } == 1150
#guard totalDue { ticketingBreaches := 10, ticketingEvadedVatEur := 1000, penaltyLevel := .max } == 3300
#guard totalDue { ticketingBreaches := 10, ticketingEvadedVatEur := 1000, ticketingConfiscationEur := 5000, penaltyLevel := .max } == 8300

-- CGI art. 1795 bis rum-quota diversion: 100 hlap -> 96 567 EUR evaded excise; 1x = 96 567, 3x = 289 701
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard totalDue { rumDivertedHlap := 100, penaltyLevel := .min } == 96567
#guard totalDue { rumDivertedHlap := 100, penaltyLevel := .max } == 289701
#guard totalDue { rumDivertedHlap := 10, rumEvadedSoulteEur := 343, proportionalMultOverride := 2 } == 20000
#guard totalDue { rumDivertedHlap := 10, rumFixedFinePerBreach := 100, rumBreaches := 2, rumConfiscationEur := 5000, penaltyLevel := .min } == 14857

-- Post-1-May-2026 literal CGI reading (art. 1791 repealed by Ord. 2026-265 art. 11 -> 0 EUR)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard totalDue { ticketingBreaches := 10, ticketingEvadedVatEur := 1000, applyLiteralPostMay2026 := true } == 0
#guard totalDue { rumDivertedHlap := 100, rumEvadedSoulteEur := 5000, rumConfiscationEur := 20000, applyLiteralPostMay2026 := true } == 0

end FrGlobal.Y2026.Req92IndirectPenalties
