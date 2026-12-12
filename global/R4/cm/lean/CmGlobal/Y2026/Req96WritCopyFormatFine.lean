import CmGlobal.Model
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Cameroon 2026 — Stamp-duty paper formatting fine on writ/judgment copies and official copies
(CGI 2026 arts. 432, 434–437, 448, 450(3), 547; IS non-deductibility art. 7(C)(3); solidarity art. 425)

## Official statutory sources verified verbatim (tax year 2026; central / national Cameroon)
1. **French official edition (authoritative)**:
   *Code Général des Impôts — Édition 2026*, Direction Générale des Impôts (DGI), updated to 1 January 2026
   (incorporating Finance Law 2026).
   - URL: `https://www.impots.cm/sites/default/files/documents/CODE%20GENERAL%20DES%20IMPOTS%202026%20SITE%20DGI%20VERSION%20FRANCAISE.pdf`
   - Held copy: `exchange/law/CM/CM_CGI_2026.pdf`
   - SHA-256: `374c1d95ba2843dc0d8288cda11b681aed0ebee00bb1730aa9a7d345026025c5`
2. **English official edition**:
   *General Tax Code — 2026 Official Edition*, Directorate General of Taxation (DGT), ModDate 10 September 2026.
   - URL: `https://www.impots.cm/sites/default/files/documents/CODE%20GENERAL%20DES%20IMPOTS%202026%20DGI%20VERSION%20ANGLAISE.pdf`
   - SHA-256: `1e483cb8c69f0e6a143b1dfc5cafe08f7669e35ee2c31b3216a195608967c183`

## Verbatim provisions and conditions (in force 2026; fixed statutory amounts, not annually indexed)
* **Art. 434** (FR p. 145 / EN p. 130, in force 2026):
  FR: « Le papier à employer pour la rédaction des copies d’exploits ne peut être inférieur à la demi-feuille de papier
  normal. »
  EN: "Paper to be used for producing copies of writs may not be smaller than half the size of a normal sheet of paper."
  Condition (`subHalfSheetPaper`): **input flag** (noted in `unsupported`; art. 437 does not cite art. 434, while
  general art. 496 *droit en sus* min 10,000 F CFA may separately apply).
* **Art. 435** (FR p. 145 / EN p. 130, in force 2026):
  FR: « Les copies d’exploits, celles des significations de tous jugements, actes ou pièces doivent être correctes,
  lisibles, sans blanc ni rature et sans abréviations. »
  EN: "Copies of writs, notifications of all judgments, and of instruments or documents must be accurate, legible,
  without blanks or deletions and without abbreviations."
  Condition (`legibilityBreach`): **input flag** (triggers 0 fine under FR art. 437; triggers 2,000 F CFA/copy under
  literal EN Section 437).
* **Art. 436** (FR p. 145 / EN p. 130, in force 2026):
  FR: « Les copies d’exploits, celles des significations d’avocats-défenseurs à avocats défenseurs et des significations
  de tout jugement, actes ou pièces ne peuvent contenir, à savoir :
  - sur la demi-feuille de papier normal [plus] de trente-cinq lignes à la page et vingt-cinq syllabes à la ligne ;
  - sur le papier normal, plus de trente-cinq lignes à la page et trente-cinq syllabes à la ligne ;
  - sur le papier registre, plus de quarante lignes à la page et quarante syllabes à la ligne. »
  Conditions:
  - Paper format ceilings (`half_normal`: 35 lines/page, 25 syllables/line; `normal`: 35 lines/page, 35 syllables/line;
    `register`: 40 lines/page, 40 syllables/line): **modelled**.
  - Scope (copies of writs, counsel-to-counsel notifications, notifications of judgments/instruments/documents):
    **input flag** (`documentKind = "writ_copy"`).
* **Art. 437** (FR p. 145 / EN p. 131, in force 2026):
  FR: « Toute contravention aux dispositions de l’article qui précède est punie d’une amende de 2 000 F CFA. »
  EN: "Any infringement of the provisions of Section 435 above shall be liable to a fine of 2,000 CFAF."
  Conditions:
  - Fixed fine of **2,000 F CFA** per contravening copy: **modelled**.
  - Bilingual cross-reference difference (`textVersion = "fr"` default vs `"en"`): **modelled**. In FR, art. 437
    cross-references "l'article qui précède" (art. 436, line/syllable ceilings); in EN, Section 437 cross-references
    Section 435 (legibility/blanks/deletions/abbreviations), producing a 2,000 F CFA/copy divergence when a writ copy
    breaches line/syllable ceilings without breaching legibility (or vice versa).
* **Art. 448** (FR p. 147 / EN p. 133, in force 2026):
  FR: « Les papiers employés à des expéditions ne peuvent contenir, compensation faite d’une feuille à l’autre, plus de
  lignes par page et syllabes par ligne qu’il en est fixé à l’Article 436 du présent Code. »
  EN: "Paper used for copies may not contain, with compensation from page to page, more lines per page and syllables
  per line other than as stipulated in Section 435 above."
  Conditions:
  - Cross-sheet averaging (*compensation faite d’une feuille à l’autre*): **modelled** when `totalLines` and `pageCount`
    (and/or `totalSyllables` and `lineCount`) are supplied; falls back to `linesPerPage` / `syllablesPerLine` otherwise.
  - Bilingual cross-reference difference (`textVersion = "en"` cites Section 435, which sets no numeric ceilings):
    **modelled**.
* **Art. 450(3) & final paragraph** (FR p. 147 / EN p. 133, in force 2026):
  FR: « Il est prononcé une amende de 2 000 F CFA : ... 3) pour chaque expédition contenant un nombre de lignes
  supérieur à celui fixé à l’Article 448 du présent Code. Les contrevenants dans les cas ci-dessus payent en outre les
  droits de timbre. »
  EN: "A fine of 2,000 CFAF shall be paid for: ... 3) each copy which contains a higher number of lines per page than
  that prescribed under Section 448 of this Code. Offenders shall, in addition, pay the relevant stamp duties."
  Conditions:
  - Fixed fine of **2,000 F CFA** per *expédition* exceeding art. 448 line ceiling: **modelled**.
  - Art. 450(3) covers excess *lignes* only (not *syllabes* alone): **modelled** (syllable-only breach on an expedition
    yields 0 under art. 450(3) with an explanatory note in `unsupported`).
  - Additional stamp duties (« payent en outre les droits de timbre ») at Cameroon's **1,500 F CFA** per sheet tariff
    (CGI art. 547, p. 163, uniform across all three formats): **input flag** (`includeStampDuty`, using `sheetsPerCopy`).
* **Art. 432** (FR p. 145 / EN p. 130, in force 2026):
  FR: « ... Toute omission est punie d’une amende de 2 000 F CFA. »
  EN: "Any omission shall be punishable with a fine of 2,000 CFAF."
  Condition (`omittedFootEntries`): **input flag** (omission of sheet count or stamp duty at foot of writ/copies).
* **Art. 7(C)(3)** (FR p. 21, in force 2026) & **Art. 425** (FR p. 143, in force 2026):
  Non-deductibility of tax fines from IS taxable profit and joint/several liability (*solidarité*) among co-obligors:
  **not modelled** directly on `company.profit`; reported in `unsupported` notes when applicable.

## Input keys (`cmWritCopyFormat`, `writCopyFormat`, `cmStampFormatFine`, or `stampFormatFine` on `company`, `household`, or top-level JSON)
* `documentKind` (String, default `"writ_copy"`): `"writ_copy"` (aliases `"writ"`, `"judgment_copy"`, `"exploit"`,
  `"signification"`) for arts. 435–437, or `"expedition"` (aliases `"official_copy"`, `"expédition"`) for arts. 448 & 450(3).
* `paperFormat` (String, default `"half_normal"`): `"half_normal"` (35 lines / 25 syllables), `"normal"` (35 lines /
  35 syllables), or `"register"` (40 lines / 40 syllables).
* `linesPerPage` (Int, default `0`): maximum observed lines on a page (checked against art. 436 ceiling).
* `syllablesPerLine` (Int, default `0`): maximum observed syllables on a line (checked against art. 436 ceiling).
* `totalLines` (Int, default `0`) & `pageCount` (Int, default `0`): for `"expedition"` cross-sheet averaging under
  art. 448 (breaches when `totalLines > maxLines * pageCount`).
* `totalSyllables` (Int, default `0`) & `lineCount` (Int, default `0`): for `"expedition"` cross-sheet syllable
  averaging under art. 448 (breaches when `totalSyllables > maxSyllables * lineCount`).
* `legibilityBreach` (Bool, default `false`): breach of art. 435 legibility/accuracy/blanks/deletions/abbreviations.
* `copies` (Int, default `1`): number of copies (`copies d'exploits` or `expéditions`) evaluated.
* `breachingCopies` (Int, default `0`): optional explicit count of contravening copies when line/syllable metrics are
  omitted (or fallback copy count when `copies` is omitted).
* `textVersion` (String, default `"fr"`): `"fr"` (authoritative French CGI 2026) or `"en"` (literal English DGT 2026
  edition where Sections 437 and 448 cite Section 435 instead of Section 436).
* `includeStampDuty` (Bool, default `false`) & `sheetsPerCopy` (Int, default `1`): when `true` on a contravening
  `"expedition"`, also emits the art. 450 regularization stamp duty (`1500 * sheetsPerCopy * copies`, art. 547).
* `subHalfSheetPaper` (Bool, default `false`): paper smaller than half-sheet of normal paper (art. 434; noted).
* `omittedFootEntries` (Bool, default `false`): omission of sheet count / stamp duty at foot of writ/copies (art. 432;
  adds 2,000 F CFA per copy).
-/

namespace CmGlobal.Y2026.Req96WritCopyFormatFine
open TaxKernel TaxKernel.Global

/-- CGI arts. 432, 437 & 450(3): fixed statutory fine of 2,000 F CFA per contravening copy. -/
def formattingFinePerCopy : Int := 2000

/-- CGI art. 547 (Cameroon 2026): uniform timbre de dimension tariff across all three paper formats. -/
def dimensionStampTariff : Int := 1500

def art437FineName : String :=
  "Amende pour formatage des copies d'exploits et significations (CGI arts. 435-437)"

def art450FineName : String :=
  "Amende pour dépassement de lignes sur expéditions (CGI arts. 448 & 450(3))"

def art450StampDutyName : String :=
  "Droits de timbre de régularisation sur expéditions en contravention (CGI arts. 450 & 547)"

def art432OmissionFineName : String :=
  "Amende pour omission des mentions de feuilles et timbre au bas de l'exploit (CGI art. 432)"

inductive PaperFormat where
  | halfNormal  -- demi-feuille de papier normal (21 x 29.7 cm): 35 lines/page, 25 syllables/line
  | normal      -- papier normal (29.7 x 42 cm): 35 lines/page, 35 syllables/line
  | register    -- papier registre (42 x 54 cm): 40 lines/page, 40 syllables/line
  deriving BEq, DecidableEq, Repr

inductive DocKind where
  | writCopy    -- copies d'exploits, significations de jugements, actes ou pièces (arts. 435-437)
  | expedition  -- expéditions (arts. 448 & 450(3), cross-sheet averaging)
  deriving BEq, DecidableEq, Repr

inductive TextVersion where
  | fr  -- Authoritative French CGI 2026 (art. 437 & art. 448 -> art. 436)
  | en  -- Literal English DGT 2026 edition (sec. 437 & sec. 448 -> sec. 435)
  deriving BEq, DecidableEq, Repr

/-- CGI art. 436: statutory maximum lines per page by paper format. -/
def maxLinesPerPage : PaperFormat -> Int
  | .halfNormal => 35
  | .normal     => 35
  | .register   => 40

/-- CGI art. 436: statutory maximum syllables per line by paper format. -/
def maxSyllablesPerLine : PaperFormat -> Int
  | .halfNormal => 25
  | .normal     => 35
  | .register   => 40

def objVal? (j : Lean.Json) (k : String) : Option Lean.Json :=
  match j.getObjVal? k with
  | .ok (.obj m) => some (.obj m)
  | _ => none

def hasKey (j : Lean.Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok _ => true
  | .error _ => false

def strField (j : Lean.Json) (k : String) (dflt : String := "") : String :=
  match j.getObjVal? k with
  | .ok (.str s) => s
  | _ => dflt

def formatObj (g : CanonGlobal) : Option Lean.Json :=
  let subKey := if g.entity == .company then "company" else "household"
  let sub := match g.raw.getObjVal? subKey with
    | .ok j => j
    | .error _ => Lean.Json.mkObj []
  objVal? sub "cmWritCopyFormat"
    <|> objVal? sub "writCopyFormat"
    <|> objVal? sub "cmStampFormatFine"
    <|> objVal? sub "stampFormatFine"
    <|> objVal? g.raw "cmWritCopyFormat"
    <|> objVal? g.raw "writCopyFormat"
    <|> objVal? g.raw "cmStampFormatFine"
    <|> objVal? g.raw "stampFormatFine"

def parsePaperFormat (s : String) : PaperFormat :=
  match s.toLower with
  | "normal" | "standard" | "papier_normal" | "papier normal" => .normal
  | "register" | "registre" | "papier_registre" | "papier registre" => .register
  | _ => .halfNormal

def parseDocKind (s : String) : DocKind :=
  match s.toLower with
  | "expedition" | "expédition" | "official_copy" | "official copy" => .expedition
  | _ => .writCopy

def parseTextVersion (s : String) : TextVersion :=
  match s.toLower with
  | "en" | "english" | "ang" | "anglais" => .en
  | _ => .fr

/-- Determine line and syllable ceiling breaches under CGI art. 436 (or art. 448 with cross-sheet averaging). -/
def checkFormattingBreach (kind : DocKind) (fmt : PaperFormat) (j : Lean.Json) : (Bool × Bool) :=
  let maxL := maxLinesPerPage fmt
  let maxS := maxSyllablesPerLine fmt
  let obsL := pos (TaxKernel.K.«linesPerPage».int j 0)
  let obsS := pos (TaxKernel.K.«syllablesPerLine».int j 0)
  let totL := pos (TaxKernel.K.«totalLines».int j 0)
  let pages := pos (TaxKernel.K.«pageCount».int j 0)
  let totS := pos (TaxKernel.K.«totalSyllables».int j 0)
  let lines := pos (TaxKernel.K.«lineCount».int j 0)
  let hasMetrics :=
    TaxKernel.K.«linesPerPage».hasEntry j || TaxKernel.K.«syllablesPerLine».hasEntry j
      || (totL > 0 && pages > 0) || (totS > 0 && lines > 0)
      || TaxKernel.K.«legibilityBreach».hasEntry j
  let explicitBreach := !hasMetrics && pos (TaxKernel.K.«breachingCopies».int j 0) > 0
  let lineBreach :=
    if explicitBreach then true
    else match kind with
      | .expedition =>
          if totL > 0 && pages > 0 then totL > maxL * pages
          else obsL > maxL
      | .writCopy =>
          obsL > maxL
  let syllableBreach :=
    match kind with
    | .expedition =>
        if totS > 0 && lines > 0 then totS > maxS * lines
        else obsS > maxS
    | .writCopy =>
        obsS > maxS
  (lineBreach, syllableBreach)

def effectiveCopies (j : Lean.Json) : Int :=
  if TaxKernel.K.«copies».hasEntry j then pos (TaxKernel.K.«copies».int j 0)
  else if TaxKernel.K.«breachingCopies».hasEntry j then pos (TaxKernel.K.«breachingCopies».int j 0)
  else 1

def formatChargesFromJson (j : Lean.Json) : List Charge :=
  let kind := parseDocKind (strField j TaxKernel.K.«documentKind».name "writ_copy")
  let fmt := parsePaperFormat (strField j TaxKernel.K.«paperFormat».name "half_normal")
  let lang := parseTextVersion (strField j TaxKernel.K.«textVersion».name "fr")
  let copies := effectiveCopies j
  let (lineBreach, syllableBreach) := checkFormattingBreach kind fmt j
  let art436Breach := lineBreach || syllableBreach
  let art435Breach := TaxKernel.K.«legibilityBreach».bool j false
  let omittedFoot := TaxKernel.K.«omittedFootEntries».bool j false
  let primaryCharges : List Charge :=
    if copies <= 0 then []
    else match kind with
    | .writCopy =>
        match lang with
        | .fr =>
            if art436Breach then
              let fine := formattingFinePerCopy * copies
              [{
                oecd := .other,
                tax := art437FineName,
                event := "art_437_writ_copy_formatting_breach",
                level := .central,
                bearer := .entity,
                base := copies,
                relieved := copies,
                gross := fine,
                credit := 0,
                due := fine,
                statute := "CGI 2026 arts. 436 & 437 (Édition officielle DGI 2026, version française): contravention aux plafonds de lignes par page et syllabes par ligne sur copies d'exploits/significations — amende de 2 000 F CFA par copie"
              }]
            else
              [{
                oecd := .other,
                tax := art437FineName,
                event := if art435Breach then "art_435_legibility_outside_fr_art_437" else "art_436_compliant",
                level := .central,
                bearer := .entity,
                base := copies,
                relieved := 0,
                gross := 0,
                credit := 0,
                due := 0,
                statute :=
                  if art435Breach then
                    "CGI 2026 arts. 435 & 437 (version française): l'art. 437 sanctionne uniquement les contraventions à « l'article qui précède » (art. 436, plafonds lignes/syllabes) et non l'art. 435 (lisibilité/ratures/abréviations) — amende art. 437 nulle"
                  else
                    "CGI 2026 arts. 436 & 437 (version française): copie d'exploit conforme aux plafonds de lignes et syllabes — aucune amende"
              }]
        | .en =>
            if art435Breach then
              let fine := formattingFinePerCopy * copies
              [{
                oecd := .other,
                tax := art437FineName,
                event := "en_sec_437_legibility_breach",
                level := .central,
                bearer := .entity,
                base := copies,
                relieved := copies,
                gross := fine,
                credit := 0,
                due := fine,
                statute := "General Tax Code 2026 (DGT English Edition) secs. 435 & 437: literal English sec. 437 imposes a 2,000 CFAF fine on infringements of sec. 435 (accuracy/legibility/blanks/deletions/abbreviations), diverging from French art. 437 which cites art. 436"
              }]
            else
              [{
                oecd := .other,
                tax := art437FineName,
                event := if art436Breach then "en_sec_437_cross_reference_divergence" else "art_436_compliant",
                level := .central,
                bearer := .entity,
                base := copies,
                relieved := 0,
                gross := 0,
                credit := 0,
                due := 0,
                statute :=
                  if art436Breach then
                    "General Tax Code 2026 (DGT English Edition) secs. 436 & 437: literal English sec. 437 cites sec. 435 instead of sec. 436, yielding 0 CFAF on a sec. 436 line/syllable breach (2,000 CFAF/copy below the authoritative French art. 437)"
                  else
                    "General Tax Code 2026 (DGT English Edition) secs. 435-437: copy within statutory ceilings and legibility rules — 0 CFAF fine"
              }]
    | .expedition =>
        match lang with
        | .fr =>
            if lineBreach then
              let fine := formattingFinePerCopy * copies
              let fineCharge : Charge := {
                oecd := .other,
                tax := art450FineName,
                event := "art_450_3_expedition_excess_lines",
                level := .central,
                bearer := .entity,
                base := copies,
                relieved := copies,
                gross := fine,
                credit := 0,
                due := fine,
                statute := "CGI 2026 arts. 448 & 450(3) (Édition officielle DGI 2026, version française): expédition dépassant le plafond de lignes par page (compensation faite d'une feuille à l'autre) — amende de 2 000 F CFA par expédition"
              }
              let dutyCharges : List Charge :=
                if TaxKernel.K.«includeStampDuty».bool j false then
                  let sheetsPer := if TaxKernel.K.«sheetsPerCopy».hasEntry j then pos (TaxKernel.K.«sheetsPerCopy».int j 0) else 1
                  let totalSheets := sheetsPer * copies
                  if totalSheets <= 0 then []
                  else
                    let duty := dimensionStampTariff * totalSheets
                    [{
                      oecd := .other,
                      tax := art450StampDutyName,
                      event := "art_450_expedition_stamp_duty",
                      level := .central,
                      bearer := .entity,
                      base := totalSheets,
                      relieved := totalSheets,
                      gross := duty,
                      credit := 0,
                      due := duty,
                      statute := "CGI 2026 arts. 450 al. dernier & 547: les contrevenants payent en outre les droits de timbre de dimension (1 500 F CFA par feuille)"
                    }]
                else []
              fineCharge :: dutyCharges
            else
              [{
                oecd := .other,
                tax := art450FineName,
                event := if syllableBreach then "art_450_3_syllable_only_outside_scope" else "art_448_compliant",
                level := .central,
                bearer := .entity,
                base := copies,
                relieved := 0,
                gross := 0,
                credit := 0,
                due := 0,
                statute :=
                  if syllableBreach then
                    "CGI 2026 arts. 448 & 450(3): l'art. 450(3) vise uniquement un nombre de lignes supérieur à celui fixé à l'art. 448 (et non le dépassement des seules syllabes) — amende art. 450(3) nulle"
                  else
                    "CGI 2026 arts. 448 & 450(3): expédition conforme au plafond de lignes (après compensation d'une feuille à l'autre) — aucune amende"
              }]
        | .en =>
            [{
              oecd := .other,
              tax := art450FineName,
              event := if lineBreach then "en_sec_448_cross_reference_divergence" else "art_448_compliant",
              level := .central,
              bearer := .entity,
              base := copies,
              relieved := 0,
              gross := 0,
              credit := 0,
              due := 0,
              statute :=
                if lineBreach then
                  "General Tax Code 2026 (DGT English Edition) secs. 448 & 450(3): literal English sec. 448 cites sec. 435 (which contains no numeric line limits) instead of sec. 436 — 0 CFAF under literal English cross-reference (2,000 CFAF/copy below French art. 450(3))"
                else
                  "General Tax Code 2026 (DGT English Edition) secs. 448 & 450(3): copy within line ceilings — 0 CFAF fine"
            }]
  let art432Charges : List Charge :=
    if !omittedFoot || copies <= 0 then []
    else
      let fine := formattingFinePerCopy * copies
      [{
        oecd := .other,
        tax := art432OmissionFineName,
        event := "art_432_omitted_foot_entries",
        level := .central,
        bearer := .entity,
        base := copies,
        relieved := copies,
        gross := fine,
        credit := 0,
        due := fine,
        statute := "CGI 2026 art. 432: omission au bas de l'original et des copies d'exploit du nombre de feuilles employées et du montant des droits de timbre — amende de 2 000 F CFA"
      }]
  primaryCharges ++ art432Charges

def formatCharges (g : CanonGlobal) : List Charge :=
  match formatObj g with
  | none => []
  | some j => formatChargesFromJson j

def family : Family :=
  { name := "6000 amende pour formatage des copies d'exploits et expéditions (CGI arts. 435-437, 448, 450(3), 2026)",
    covers := [],
    run := fun _ g _ => formatCharges g }

def unsupported (g : CanonGlobal) : List String :=
  match formatObj g with
  | none => []
  | some j =>
      let kind := parseDocKind (strField j TaxKernel.K.«documentKind».name "writ_copy")
      let fmt := parsePaperFormat (strField j TaxKernel.K.«paperFormat».name "half_normal")
      let lang := parseTextVersion (strField j TaxKernel.K.«textVersion».name "fr")
      let copies := effectiveCopies j
      let (lineBreach, syllableBreach) := checkFormattingBreach kind fmt j
      let art436Breach := lineBreach || syllableBreach
      let art435Breach := TaxKernel.K.«legibilityBreach».bool j false
      let charges := formatChargesFromJson j
      let totalDue : Int := charges.foldl (fun acc c => acc + c.due) (0 : Int)
      let bilingualNote :=
        if copies > 0 && ((kind == .writCopy && (art436Breach != art435Breach)) || (kind == .expedition && lineBreach)) then
          ["6000 formatage copies (CGI 2026 arts. 435-437, 448): divergence entre la version française officielle (art. 437 et art. 448 renvoient à l'art. 436, plafonds lignes/syllabes) et la version anglaise DGT 2026 (secs. 437 et 448 renvoient à sec. 435, lisibilité/ratures/abréviations)"]
        else []
      let art434Note :=
        if TaxKernel.K.«subHalfSheetPaper».bool j false then
          ["6000 formatage copies (CGI 2026 art. 434): l'emploi d'un papier inférieur à la demi-feuille de papier normal enfreint l'art. 434 mais n'est pas visé par le renvoi de l'art. 437 (l'amende générale art. 496, droit en sus min. 10 000 F CFA, peut s'appliquer séparément)"]
        else []
      let art450DutyNote :=
        if kind == .expedition && lang == .fr && lineBreach && copies > 0 && !TaxKernel.K.«includeStampDuty».bool j false then
          ["6000 formatage expéditions (CGI 2026 arts. 450 al. dernier & 547): les contrevenants payent en outre les droits de timbre de dimension (1 500 F CFA/feuille — passer includeStampDuty: true pour les inclure)"]
        else []
      let art450SyllableNote :=
        if kind == .expedition && !lineBreach && syllableBreach && copies > 0 then
          ["6000 formatage expéditions (CGI 2026 arts. 448 & 450(3)): l'art. 448 plafonne lignes et syllabes mais l'art. 450(3) ne sanctionne littéralement que l'excès de lignes (l'art. 496 peut être invoqué pour les autres infractions au timbre)"]
        else []
      let isNonDeductibleNote :=
        if g.entity == .company && totalDue > 0 then
          ["6000 formatage copies (CGI 2026 art. 7(C)(3)): les amendes fiscales (arts. 432, 437 et 450(3)) ne sont pas admises en déduction des bénéfices soumis à l'IS"]
        else []
      let solidarityNote :=
        if totalDue > 0 then
          ["6000 formatage copies (CGI 2026 art. 425): la solidarité entre officiers ministériels et parties pour le paiement des droits et amendes de timbre n'est pas ventilée entre codébiteurs"]
        else []
      bilingualNote ++ art434Note ++ art450DutyNote ++ art450SyllableNote ++ isNonDeductibleNote ++ solidarityNote

-- Unit checks on statutory formulas (CGI 2026 arts. 432, 435-437, 448, 450(3), 547)
-- 1. Art. 436 boundary compliance on all three formats -> 0 fine
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (formatChargesFromJson (Lean.Json.mkObj [
  ("paperFormat", Lean.toJson "half_normal"),
  ("linesPerPage", Lean.toJson (35 : Int)),
  ("syllablesPerLine", Lean.toJson (25 : Int))
])).map (·.due) == [0]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (formatChargesFromJson (Lean.Json.mkObj [
  ("paperFormat", Lean.toJson "normal"),
  ("linesPerPage", Lean.toJson (35 : Int)),
  ("syllablesPerLine", Lean.toJson (35 : Int))
])).map (·.due) == [0]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (formatChargesFromJson (Lean.Json.mkObj [
  ("paperFormat", Lean.toJson "register"),
  ("linesPerPage", Lean.toJson (40 : Int)),
  ("syllablesPerLine", Lean.toJson (40 : Int))
])).map (·.due) == [0]

-- 2. Art. 436 + Art. 437 (FR authoritative): 1 line or 1 syllable over ceiling -> 2,000 F CFA/copy
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (formatChargesFromJson (Lean.Json.mkObj [
  ("paperFormat", Lean.toJson "half_normal"),
  ("linesPerPage", Lean.toJson (36 : Int)),
  ("syllablesPerLine", Lean.toJson (25 : Int))
])).map (·.due) == [2000]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (formatChargesFromJson (Lean.Json.mkObj [
  ("paperFormat", Lean.toJson "half_normal"),
  ("linesPerPage", Lean.toJson (35 : Int)),
  ("syllablesPerLine", Lean.toJson (26 : Int)),
  ("copies", Lean.toJson (5 : Int))
])).map (·.due) == [10000]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (formatChargesFromJson (Lean.Json.mkObj [
  ("paperFormat", Lean.toJson "register"),
  ("linesPerPage", Lean.toJson (41 : Int)),
  ("copies", Lean.toJson (3 : Int))
])).map (·.due) == [6000]

-- 3. Bilingual divergence: EN Section 437 cites Section 435 (legibility) instead of Section 436 (lines/syllables)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (formatChargesFromJson (Lean.Json.mkObj [
  ("paperFormat", Lean.toJson "half_normal"),
  ("linesPerPage", Lean.toJson (40 : Int)),
  ("textVersion", Lean.toJson "en")
])).map (·.due) == [0]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (formatChargesFromJson (Lean.Json.mkObj [
  ("paperFormat", Lean.toJson "half_normal"),
  ("linesPerPage", Lean.toJson (30 : Int)),
  ("legibilityBreach", Lean.toJson true),
  ("textVersion", Lean.toJson "en")
])).map (·.due) == [2000]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (formatChargesFromJson (Lean.Json.mkObj [
  ("paperFormat", Lean.toJson "half_normal"),
  ("linesPerPage", Lean.toJson (30 : Int)),
  ("legibilityBreach", Lean.toJson true),
  ("textVersion", Lean.toJson "fr")
])).map (·.due) == [0]

-- 4. Art. 448 + Art. 450(3) expedition cross-sheet averaging: 70 lines / 2 pages on half_normal (avg 35) -> 0; 71 lines / 2 pages -> 2,000 + optional 1,500/sheet stamp duty
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (formatChargesFromJson (Lean.Json.mkObj [
  ("documentKind", Lean.toJson "expedition"),
  ("paperFormat", Lean.toJson "half_normal"),
  ("totalLines", Lean.toJson (70 : Int)),
  ("pageCount", Lean.toJson (2 : Int))
])).map (·.due) == [0]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (formatChargesFromJson (Lean.Json.mkObj [
  ("documentKind", Lean.toJson "expedition"),
  ("paperFormat", Lean.toJson "half_normal"),
  ("totalLines", Lean.toJson (71 : Int)),
  ("pageCount", Lean.toJson (2 : Int)),
  ("includeStampDuty", Lean.toJson true),
  ("sheetsPerCopy", Lean.toJson (2 : Int))
])).map (·.due) == [2000, 3000]

-- 5. Art. 432 foot omission fine combined with art. 437 formatting breach
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (formatChargesFromJson (Lean.Json.mkObj [
  ("paperFormat", Lean.toJson "normal"),
  ("linesPerPage", Lean.toJson (36 : Int)),
  ("omittedFootEntries", Lean.toJson true)
])).map (·.due) == [2000, 2000]

end CmGlobal.Y2026.Req96WritCopyFormatFine
