import ItGlobal.Place
import ItGlobal.Model
import ItGlobal.Y2026.Consumption
import ItGlobal.Y2026.Social
import ItGlobal.Y2026.PitLine
import ItGlobal.Y2026.Irap
import ItGlobal.Y2026.Req52ErIrapSurcharge
import ItGlobal.Y2026.Req78PiedmontSurtax
import ItGlobal.Y2026.Req82CalabriaOnlusBollo
import ItGlobal.Y2026.Req88PugliaSurtax
import TaxKernel.Keys
import TaxKernel.KeyRead
import ItGlobal.Social
import ItGlobal.Y2026.Pit.Auu

/-!
# Italy: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/it.json` (italy-law: L. 199/2025, legge di bilancio 2026, testo vigente). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/it_cfg.json`.

| 2025 family | 2026 |
|---|---|
| 5111 IVA, 5121 accise | changed: cigarettes 32,00 (builder 2), fuel 672,90 / 672,90 EUR; cigarettes C |
| 1200 IRES, ritenute (2) | unchanged |
| 2200/3000 employer contributions | unknown (IVS not read) |
| 4100 IMU (Roma) | unknown |
| 4200 IVIE (immobili all'estero) | same: L. 199/2025 full text does not amend DL 201/2011 art. 19 (grade B) |
| 4400 registro, 4300 successioni | unchanged |
| 5200 bollo | unknown |
| PIT (1.x `ITTax`) | changed: 1.x copy, `Y2026/Pit` (IRPEF 33 %, INPS 2026) |
| 2200/3000 employer contributions | changed: massimale 122.295 (`Y2026.Social`) |
| 1200 IRAP | new (30 Nov): D.Lgs. 446/1997 artt. 5, 11, 16; Emilia-Romagna l.r. 19/2006 art. 1 | `Y2026.Irap` |
-/

namespace ItGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "4100 IMU (Roma)" =>
    .same "L. 160/2019 art. 1 c. 767: no 2026 prospetto delle aliquote for Roma (H501) in the MEF register on 22.11.2026, after the 28 October deadline, so the 2025 prospetto (Deliberazione AC 182/2024) applies (research reviewer H2, B: c. 767 not re-read in a 2026 version)"
  | "1200 Imposta sul reddito delle società (IRES)" =>
    .same "TUIR art. 77 (24 %) not amended by L. 199/2025 (testo vigente read in full by keyword; grade B) (italy-law; y2026/research/it.json)"
  | "1200 Ritenuta (lavoro autonomo) (pass 8)" =>
    .same "DPR 600/1973 art. 25 (20 %) not amended by L. 199/2025 (grade B) (italy-law; y2026/research/it.json)"
  | "1200 Ritenuta (dividendi, interessi, canoni) (pass 8)" =>
    .same "DPR 600/1973 artt. 25-27; D.L. 38/2026 art. 11 cc. 2, 5, conv. L. 88/2026: art. 27 c. 3-ter (1,20 per cento), from 1 January 2026"
  | "4400 Imposta di registro (trasferimenti immobiliari)" =>
    .same "DPR 131/1986 Tariffa parte I art. 1 (9 %, 2 % prima casa) not amended by L. 199/2025 (grade B) (italy-law; y2026/research/it.json)"
  | "4300 Imposta sulle successioni e donazioni" =>
    .same "D.Lgs. 346/1990 (as recast by D.Lgs. 139/2024) rates and franchigie not amended by L. 199/2025 (grade B) (italy-law; y2026/research/it.json)"
  | "4200 IVIE (immobili all'estero)" =>
    .same "L. 199/2025, Normattiva official full text read; no IVIE/IVAFE or DL 201/2011 art. 19 amendment found (https://www.normattiva.it/uri-res/N2Ls?urn:nir:stato:legge:2025-12-30;199!vig=; whole-text keyword check, grade B)"
  | "5111 IVA, 5121 accise" => .replace Consumption.families
  | "5120 Imposta sui servizi digitali" =>
    .same "D.Lgs. 174/2024, Allegato, artt. 62-74 (Normattiva text in force in 2026: art. 64 from 1.1.2025, art. 74 unchanged)"
  | "5200 Addizionale erariale (superbollo)" =>
    .same "D.L. 98/2011 art. 23 c. 21 and D.L. 201/2011 art. 16 c. 15-ter: no amendment since 2011 in the testo vigente (italy-law art-023.md at b4029d07, 2026-07-04; art-016.md at 4653c34a, 2026-08-12; research reviewer I c2025/it.json entry 11, A)"
  | "2200/3000 employer contributions" => .replace Social.families
  | "5200 Tassa automobilistica regionale (bollo) (pass 11)" =>
    .same "Regione Lazio, tariffario 2026 (Determinazione G17596 del 22.12.2025, valid from 1.1.2026, text PDF): per-kW rates by Euro class, the 30th-year and electric exemptions and the alternative-fuel rate as in 2025 (errata H3 it 12, A)"
  | "1100 Imposta sostitutiva sulle plusvalenze (redditi diversi) (reviewer F2)" => .same "NEEDS25 (reviewer R22): Deloitte Italy Highlights 2025 (updated January 2025) and 2026 (updated March 2026), individual Capital gains: a flat 26 % applies to gains (shares, bonds) in both years; gains on Italian immovable property are miscellaneous income at the progressive IRPEF rates (or 26 % on request to the notary), exempt if held more than five years, and the main abode is exempt; crypto-asset gains 26 % in 2025 (the EUR 2,000 threshold removed) and 33 % from 1.1.2026 (budget law 2025, L. 207/2024), with exceptions keeping 26 %. (reviewer F2)"
  | _ => .unknown

/-- DPR 642/1972, Tariffa parte I, art. 13 c. 2-ter (L. 147/2013 art. 1 c. 581): stamp duty on the periodic statements of
financial products, 2 per mille a year of their market value (the EUR 14,000 cap applies only to clients other than
individuals); nota 3-ter: pension funds and health funds are not subject. Read from each `assets[]` record of an individual
household of kind listedShares, unlistedShares or bonds held at home (a region starting "FOREIGN:" falls under IVAFE,
DL 201/2011 art. 19 c. 20, not modelled here). Deposits (EUR 34.20 a year above an average EUR 5,000) are not read. -/
def bolloFinAsset (a : Asset) : Bool :=
  (a.kind == .listedShares || a.kind == .unlistedShares || a.kind == .bonds) && !(ItGlobal.ItPlace.ofText a.region).isForeign
def bolloFinBase (g : CanonGlobal) : Int := isum ((g.assets.filter bolloFinAsset).map (fun a => pos a.value))
/-- DPR 642/1972 Tariffa parte I art. 13 c. 2-ter: «2 per mille a decorrere dall' anno 2014»; basis points. -/
def bolloFinRateBp : Int := 20
def bolloFinDue (b : Int) : Int := divR .halfUp (bolloFinRateBp * pos b) BP

/-- c. 2-bis lett. a) «euro 34,20», whole euros (rounded down, the Out contract carries whole units). -/
def bolloDepositDuty : Int := 34
/-- nota 3-bis: «non è dovuta quando il valore medio di giacenza ... è complessivamente non superiore a euro 5.000». -/
def bolloDepositExemptMax : Int := 5000
/-- DPR 642/1972 Tariffa parte I art. 13 c. 2-bis (lett. a) and nota 3-bis, as read by Agenzia delle Entrate Risoluzione
84/E of 16 Sep 2014: bank and postal current account and savings-book statements of a natural person bear «euro 34,20»
a year, not due when the average balance is not above EUR 5,000; deposits that are financial products (conti deposito,
buoni fruttiferi: `itAccountKind` "time") bear the 2 per mille of c. 2-ter. Read from `assets[]` of kind `deposits`
(the value as the year's average balance) held at home; 2026. -/
def bolloDeposits (g : CanonGlobal) : List Charge :=
  if g.year != 2026 || g.entity == .company then [] else
  ((TaxKernel.K.«assets».arr g.raw).toList.zipIdx).filterMap fun (j, i) =>
    let k := TaxKernel.K.«kind».str j
    if !(k == "deposits" || k == "deposit" || k == "bankDeposit") || (TaxKernel.K.«region».str j).startsWith "FOREIGN:" then none else
    let v := pos (TaxKernel.K.«value».int j)
    if TaxKernel.K.«itAccountKind».str j == "time" then
      (if v == 0 then none else some (charge .wealth "Imposta di bollo sui prodotti finanziari (2 per mille, deposito vincolato)" v id bolloFinDue
        (event := s!"asset {i + 1}") (statute := "DPR 642/1972 Tariffa parte I art. 13 c. 2-ter: 2 per mille")))
    else if v ≤ bolloDepositExemptMax then none
    else some (flatCharge .wealth "Imposta di bollo su conto corrente / libretto (persona fisica)" bolloDepositDuty (event := s!"asset {i + 1}") (base := v)
      (statute := "DPR 642/1972 Tariffa parte I art. 13 c. 2-bis lett. a), nota 3-bis; Risoluzione 84/E 2014: euro 34,20 a year, nil at an average balance up to EUR 5,000"))

def bolloFinFamily : Family :=
  { name := "4200 Imposta di bollo sui prodotti finanziari", covers := [],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      let b := bolloFinBase g
      (if b ≤ 0 then [] else
      [charge .wealth "Imposta di bollo sui prodotti finanziari (2 per mille)" b id bolloFinDue
        (event := "financial products held")
        (statute := "DPR 642/1972 Tariffa parte I art. 13 c. 2-ter (L. 147/2013 art. 1 c. 581): 2 per mille a year of the market value; nota 3-ter: pension and health funds not subject")]) ++
      bolloDeposits g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard bolloFinDue 100000 == 200
#guard bolloFinDue 0 == 0

/-- D.Lgs. 252/2005 art. 17 c. 1 (L. 190/2014 art. 1 c. 621, vigente 2026-01-01): 20 % substitute tax on the
annual net accrued return of complementary pension funds; L. 190/2014 art. 1 c. 622 reduces the base for
12.5 % public-debt/whitelist bond income by 12.5 / 20 = 62.5 %. The caller passes the c. 622-adjusted net
return base in `itPensionFundNetReturn`. -/
def pensionFundReturnDue (b : Int) : Int := divR .halfUp (2000 * pos b) BP
def pensionFundReturnFamily : Family :=
  { name := "1100 Imposta sostitutiva risultato netto fondi pensione (20 %)", covers := [],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      let b := pos (TaxKernel.K.«itPensionFundNetReturn».int g.raw)
      if b ≤ 0 then [] else
      [charge .pit "Imposta sostitutiva fondi pensione (20 %)" b id pensionFundReturnDue
        (event := "annual net accrued return of complementary pension fund")
        (statute := "D.Lgs. 252/2005 art. 17 c. 1 (L. 190/2014 art. 1 c. 621): 20 % sul risultato netto maturato; L. 190/2014 art. 1 c. 622: titoli di Stato al 62,5 % della base")] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard pensionFundReturnDue 10000 == 2000
#guard pensionFundReturnDue 6250 == 1250
#guard pensionFundReturnDue 0 == 0

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "TUIR art. 11 c. 1 b) 33 % (L. 199/2025 art. 1 c. 3, italy-law, A); INPS 2026 band 56.224 and massimale 122.295 (INPS circ. 6/2026, A), employee 9,19 % unchanged (B); art. 16-ter c. 5-bis (440 EUR above 200.000) applies to 19 % oneri, party gifts and catastrophe insurance, none modelled; addizionale Lazio 2026 (L.R. 20/2025: 60 EUR detrazione band 28 001-30 000, A; build/b2/it_patch26_lazio.py) and Roma Capitale 0,9 % / 14 000 unchanged (no 2026 delibera, A)",
    families := familyYear,
    absent := [],
    extra := [Irap.family, Req52ErIrapSurcharge.family, Req78PiedmontSurtax.family, Req82CalabriaOnlusBollo.family, Req88PugliaSurtax.family, bolloFinFamily, pensionFundReturnFamily],
    notes := ["Italy 2026: kernel 2.10.0 dated model; family statuses in ItGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => Irap.unsupported g ++ Req52ErIrapSurcharge.unsupported g ++ Req78PiedmontSurtax.unsupported g ++ Req82CalabriaOnlusBollo.unsupported g ++ Req88PugliaSurtax.unsupported g ++ ItGlobal.Social.tfrTransferNotes g ++ ItGlobal.F2Gains0.notes26 g ++ ItGlobal.Other.sbUnsupported g ++ (if !g.vehicles.isEmpty then ["5200 bollo 2026: the region of Roma (Lazio) is taken, tariffario 2026 rates (as 2025); the 10 % reduction for payment by bank direct debit (L.R. Lazio 15/2025, from 1.1.2026) not applied"] else []) ++ Consumption.unsupported args g ++ ItGlobal.Corporate.unsupported args g ++ ItGlobal.Property.unsupported args g ++ ItGlobal.Wealth.unsupported args g ++ ([] : List String) /- f35 (2026-11-26): the note "addizionale regionale Lazio and comunale Roma Capitale 2026 not read: the 2025 rates applied" stood beside a charge that applies the 2026 rules (Y2026/Pit/Local.lean: L.R. Lazio 20/2025, detrazione band 28 001 - 30 000; Roma Capitale 0,9 % unchanged; both grade A in the charge's own statute text). Note removed; the charge is unchanged. -/ }

def model : GlobalModel := ItGlobal.Cover.wrapModel 2026 (ItGlobal.model0.forYear plan)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ItGlobal.model0.families.all (fun f => !plan.isUnknown f)
#guard model.year == 2026

/-- A household line for the guards. -/
def hh (w : Int) : Lean.Json := (Lean.Json.parse s!"\{\"id\":\"x\",\"adults\":[\{\"age\":40,\"wages\":{w}}]}").toOption.getD Lean.Json.null
-- 20 000: below 28 000, unchanged; 40 000: 2 points on 8 204 = 164; 60 000 and 130 000: INPS band / massimale 2026
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard jsonIncomeTax (pitLine26 [] (hh 20000)) == jsonIncomeTax (ItGlobal.pitLine [] (hh 20000))
#guard jsonIncomeTax (pitLine26 [] (hh 40000)) == 8766
#guard jsonIncomeTax (ItGlobal.pitLine [] (hh 40000)) == 8930
#guard jsonIncomeTax (pitLine26 [] (hh 60000)) == 17591
-- CIGS 0.30% is uncapped: D.Lgs.148/2015 art.23(1)-(1-bis),
-- "0,30 per cento a carico del lavoratore"; INPS26/2025 and6/2026 §6,
-- "La quota di retribuzione eccedente il predetto massimale e le relative
-- contribuzioni minori ... <EccedenzaMassimale>". At EUR130000 the employee
-- sums are EUR12125.37 (2025), EUR12289.62 (2026); unchanged IRPEF/Lazio/Roma
-- calculations give the integer income-tax totals below. Official source hashes
-- and URLs: owners/IT/inputs/employee_cigs_default.json (both years).
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard jsonIncomeTax (pitLine26 [] (hh 130000)) == 47554
#guard jsonIncomeTax (ItGlobal.pitLine [] (hh 130000)) == 48072

-- provenance: property (L057 reviewer D13: on every contribution def and static contribution list of the model, picking a contribution by its typed id (`isContrib`) selects exactly the contributions its name did)
#guard [ITTax26.inpsContribution, ItGlobal.Social.c0, ItGlobal.Social.c1, ItGlobal.Social.c2, ItGlobal.Social.c3, ItGlobal.Social.c4, ItGlobal.Social.c5, ItGlobal.Social.c6, ItGlobal.Social.c7, ItGlobal.Social.c8, ItGlobal.Y2026.Social.c0].all fun c => (c.name == ItGlobal.Social.c0.name) == c.isContrib ItGlobal.Social.c0
#guard (ItGlobal.Social.contribs.map (·.1)).all fun c => (c.name == ItGlobal.Social.c0.name) == c.isContrib ItGlobal.Social.c0
#guard (ItGlobal.Y2026.Social.contribs.map (·.1)).all fun c => (c.name == ItGlobal.Social.c0.name) == c.isContrib ItGlobal.Social.c0
#guard ItGlobal.Social.c0.id.isSome
#guard [ITTax26.inpsContribution, ItGlobal.Social.c0, ItGlobal.Social.c1, ItGlobal.Social.c2, ItGlobal.Social.c3, ItGlobal.Social.c4, ItGlobal.Social.c5, ItGlobal.Social.c6, ItGlobal.Social.c7, ItGlobal.Social.c8, ItGlobal.Y2026.Social.c0].all fun c => (c.name == ItGlobal.Social.c1.name) == c.isContrib ItGlobal.Social.c1
#guard (ItGlobal.Social.contribs.map (·.1)).all fun c => (c.name == ItGlobal.Social.c1.name) == c.isContrib ItGlobal.Social.c1
#guard (ItGlobal.Y2026.Social.contribs.map (·.1)).all fun c => (c.name == ItGlobal.Social.c1.name) == c.isContrib ItGlobal.Social.c1
#guard ItGlobal.Social.c1.id.isSome
#guard [ITTax26.inpsContribution, ItGlobal.Social.c0, ItGlobal.Social.c1, ItGlobal.Social.c2, ItGlobal.Social.c3, ItGlobal.Social.c4, ItGlobal.Social.c5, ItGlobal.Social.c6, ItGlobal.Social.c7, ItGlobal.Social.c8, ItGlobal.Y2026.Social.c0].all fun c => (c.name == ItGlobal.Social.c2.name) == c.isContrib ItGlobal.Social.c2
#guard (ItGlobal.Social.contribs.map (·.1)).all fun c => (c.name == ItGlobal.Social.c2.name) == c.isContrib ItGlobal.Social.c2
#guard (ItGlobal.Y2026.Social.contribs.map (·.1)).all fun c => (c.name == ItGlobal.Social.c2.name) == c.isContrib ItGlobal.Social.c2
#guard ItGlobal.Social.c2.id.isSome
#guard [ITTax26.inpsContribution, ItGlobal.Social.c0, ItGlobal.Social.c1, ItGlobal.Social.c2, ItGlobal.Social.c3, ItGlobal.Social.c4, ItGlobal.Social.c5, ItGlobal.Social.c6, ItGlobal.Social.c7, ItGlobal.Social.c8, ItGlobal.Y2026.Social.c0].all fun c => (c.name == ItGlobal.Social.c8.name) == c.isContrib ItGlobal.Social.c8
#guard (ItGlobal.Social.contribs.map (·.1)).all fun c => (c.name == ItGlobal.Social.c8.name) == c.isContrib ItGlobal.Social.c8
#guard (ItGlobal.Y2026.Social.contribs.map (·.1)).all fun c => (c.name == ItGlobal.Social.c8.name) == c.isContrib ItGlobal.Social.c8
#guard ItGlobal.Social.c8.id.isSome
end ItGlobal.Y2026

namespace ItGlobal
open TaxKernel TaxKernel.Global

/-- Italy with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

-- provenance: property (L057 reviewer D14: the typed family test agrees with the name test it replaced on every family of the base and 2026 models)
#guard (ItGlobal.model0.families ++ (ItGlobal.model0.forYear ItGlobal.Y2026.plan).families).all fun f => (f.name.startsWith "4300") == (f.covers.contains .estate)

end ItGlobal
