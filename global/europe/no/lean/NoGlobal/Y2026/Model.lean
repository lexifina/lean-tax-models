import NoGlobal.Model
import NoGlobal.Y2026.Engangs
import NoGlobal.Y2026.Vehicles
import NoGlobal.Y2026.Wealth
import NoGlobal.Y2026.Consumption
import NoGlobal.Y2026.PitLine
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Norway: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/no.json` (lovdata Stortingsvedtak 2026). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/no_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT | changed (B) | trinnskatt, fellesskatt 8,25 %, personfradrag, minstefradrag maxima, trygdeavgift 2026; § 6-4, § 6-5 at 2025 values |
| MVA, selskapsskatt, aksjegevinst, AGA, dokumentavgift | unchanged | Stortingsvedtak 2026 |
| 4200 formuesskatt | changed (Y2026/Wealth.lean) | skattevedtak 2026 §§ 2-1, 2-3 |
| kildeskatt, trafikkforsikringsavgift (only group a transcribed), engangsavgift (vrakpant 2026 not read) | unknown | |
-/

namespace NoGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5121 Særavgifter (alkohol, tobakk, veibruksavgift)" => .replace [NoGlobal.Y2026.Consumption.saerF26]
  | "5111 Merverdiavgift" =>
    .same "Stortingsvedtak om merverdiavgift 2026 §§ 2-4: 25 / 15 / 12 pst., as in 2025."
  | "1200 Inntektsskatt for selskaper (skatt til staten)" =>
    .same "Skattevedtak 2026 § 3-3: 'skatt til staten med 22 pst. av inntekten' (read by builder 2); Skattevedtak 2026 § 3-3: \"svarer skatt til staten med 22 pst. av inntekten\"."
  | "1100 Gevinst på aksjer (oppjustert 1,72 x 22 %)" =>
    .same "Skattevedtak 2026 keeps 22 % on alminnelig inntekt (§ 3-3 companies; fellesskatt for persons 8,25 % within the 22 % total). Oppjusteringsfaktor 1,72 is in skatteloven § 10-31, not re-read for 2026."
  | "3000 Finansskatt på lønn" => .replace [NoGlobal.Social.financialFamily2026]
  | "2200/3000 employer contributions" =>
    .same "Stortingsvedtak om avgifter til folketrygden 2026 § 3: Sone I 14,1 pst."
  | "4400 Dokumentavgift" =>
    .same "Stortingets vedtak om dokumentavgift 2026 nr. 242 § 1: «2,5 pst. av avgiftsgrunnlaget, men minst kr 250»; FOR-1975-12-16-1 § 2-3: «Avgiftsgrunnlag avrundes nedover til nærmeste kr. 1.000»; «Avgiftsbeløp avrundes nedover til nærmeste kr. 10»."
  | "4100 Eiendomsskatt (Oslo)" => .replace [NoGlobal.Property.osloProperty26]
  | "4200 Formuesskatt (stat 0,475/0,575 %, kommune 0,525 %)" => .replace NoGlobal.Y2026.Wealth.families
  | "1200 Kildeskatt (pass 8)" =>
    .same "skattevedtak for 2026 (FOR-2025-12-18-2747) § 3-5 dividends 25 pst., §§ 10-80/10-81 interest and royalties 15 pst., § 3-6 artists 15 pst. (errata reviewer H7 no 4, A)"
  | "5200 Trafikkforsikringsavgift (pass 11)" =>
    .replace NoGlobal.Y2026.Vehicles.families
  | "5200 Engangsavgift på motorvogner (pass 11)" =>
    .replace NoGlobal.Y2026.Engangs.families
  | _ => .unknown

/-! ## Tiltakssonen i Finnmark og Nord-Troms (model review, 2 Dec 2026; X-dde8abbd)
Skatteloven § 15-5 (lovdata, read 2 Dec 2026): (1) a personal taxpayer resident in «en kommune i Finnmark fylke eller
kommunene Karlsøy, Kvænangen, Kåfjord, Lyngen, Nordreisa, Skjervøy og Storfjord i Troms fylke» who gets personfradrag
has a særskilt fradrag i alminnelig inntekt; (2) «Fradraget gis ved skatteberegningen med 45 000 kroner, men får ikke
virkning ved beregning av trygdeavgift og trinnskatt». Stortingets skattevedtak 2026 (FOR-2025-12-18-2747) § 3-2:
fellesskatt 4,75 pst. for these residents, 8,25 pst. «ellers»; § 3-8: kommune 11,35, fylke 2,40 pst. Inputs (household):
`tiltakssonen` true, or `county` / `region` "Finnmark" (or "Nord-Troms"), or `municipality` one of the zone's
municipalities. The relief is booked as two negative 1100 lines (state: fellesskatt; local: kommune and fylke) per adult
with a positive base, from the base the PIT line reports (`p<i>_grunnlag`). The § 17-1 limitation and the tax credits
are not recomputed. No key, no line. -/
def zoneMunicipalities : List String :=
  ["karlsøy", "kvænangen", "kåfjord", "lyngen", "nordreisa", "skjervøy", "storfjord",
   "alta", "berlevåg", "båtsfjord", "gamvik", "hammerfest", "hasvik", "karasjok", "kautokeino", "lebesby", "loppa",
   "måsøy", "nesseby", "nordkapp", "porsanger", "sør-varanger", "tana", "vadsø", "vardø"]

def inZone (raw : Lean.Json) : Bool :=
  let low (k : String) : String := (strField raw k).toLower
  TaxKernel.K.«tiltakssonen».bool raw || ["finnmark", "nord-troms"].contains (low "county")
    || ["finnmark", "nord-troms"].contains (low "region") || zoneMunicipalities.contains (low "municipality")

def zoneFamily : Family :=
  { name := "1100 særskilt fradrag og fellesskatt i Finnmark og Nord-Troms (skatteloven § 15-5)", covers := [],
    run := fun args g _ =>
      if g.entity == .company || !inZone g.household.raw then [] else
      let out := pitLine26 args g.household.raw
      let det := out.getObjValD TaxKernel.K.«detail».name
      (List.range g.household.adults.length).flatMap fun i =>
        let k (s : String) : Int := intField det s!"p{i + 1}_{s}"
        let base := k "grunnlag"
        if base ≤ 0 then [] else
        let b2 := max (base - 45000) 0
        let central := k "fellesskatt" - (475 * b2) / 10000
        let loc := k "kommuneskatt" + k "fylkesskatt" - ((1135 * b2) / 10000 + (240 * b2) / 10000)
        [flatCharge .pit "Særskilt fradrag og lavere fellesskatt (Finnmark og Nord-Troms)" (-central)
           (event := s!"adult {i + 1}") (base := base)
           (statute := "skatteloven § 15-5 (1)-(2): 45 000 kroner off the base of the taxes on alminnelig inntekt; skattevedtaket 2026 § 3-2: fellesskatt 4,75 pst. (ellers 8,25 pst.)"),
         flatCharge .pit "Særskilt fradrag: kommune- og fylkesskatt (Finnmark og Nord-Troms)" (-loc)
           (event := s!"adult {i + 1}") (level := .local) (base := base)
           (statute := "skatteloven § 15-5 (2); skattevedtaket 2026 § 3-8 (11,35 og 2,40 pst. of the base less 45 000)")] }

/-- Aksjesparekonto (2 Dec 2026). Skatteloven § 10-21 (lovdata.no): (3) gains and dividends inside the account are
exempt, losses not deductible; (4) «Ved uttak fra aksjesparekonto anses uttak først å være tilbakebetaling av
innskudd. Uttak ut over tilbakebetaling av innskudd på kontoen regnes som skattepliktig inntekt. Skattepliktig uttak
etter fradrag for skjerming etter femte ledd, skal oppjusteres med 1,72»; (5) the shielding deduction, with unused
shielding carried forward, cannot exceed the taxable withdrawal. The adjusted amount is alminnelig inntekt of the
year (22 pst. in 2026), priced here as the income tax with it less the income tax without it. Top-level `incomes`
record: `{kind: "askWithdrawal", amount (the year's withdrawals), deposits (paid-in deposits still on the account
before the withdrawal), shielding (the year's shielding with unused shielding of earlier years; absent: 0), person}`.
No record: nothing changes. -/
def askFamily : Family :=
  { name := "1100 uttak fra aksjesparekonto (skatteloven § 10-21)", covers := [],
    run := fun args g _ =>
      if g.entity == .company then [] else
      let recs := (TaxKernel.K.«incomes».arr g.raw).toList.filter (fun r => TaxKernel.K.«kind».str r == "askWithdrawal")
      let taxable := isum (recs.map fun r =>
        max 0 (max 0 (TaxKernel.K.«amount».int r - max 0 (TaxKernel.K.«deposits».int r)) - max 0 (TaxKernel.K.«shielding».int r)))
      if taxable ≤ 0 then [] else
      let up := taxable * 172 / 100
      let raw := g.household.raw
      let raw2 := raw.setObjVal! TaxKernel.K.«interest».name (Lean.toJson (TaxKernel.K.«interest».int raw + up))
      let t := jsonIncomeTax (pitLine26 args raw2) - jsonIncomeTax (pitLine26 args raw)
      [flatCharge .pit "Skatt på uttak fra aksjesparekonto (oppjustert med 1,72)" t (base := up)
        (statute := "skatteloven § 10-21 (4), (5): uttak ut over innskudd, etter fradrag for skjerming, oppjustert med 1,72, som alminnelig inntekt")] }

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    extra := [zoneFamily, askFamily],
    pit := .line (fun args c => pitLine26 args c.raw) "Skattevedtak 2026 (FOR-2025-12-18-2747) §§ 3-1, 3-2, 6-1, 6-3 and trygdeavgift vedtak FOR-2025-12-18-2748 §§ 6-8 (research no.json pit, errata, A); 1.x copy NoGlobal/Y2026/Pit (yp2026); kommune/fylke split of the 13,75 % local share assumed (fylke 2,65 %), § 6-4 for income year 2026: «Beløpsgrensene som nevnt i skatteloven § 17-1 første ledd skal være 163 750 kroner for enslige og 151 350 kroner for hver ektefelle»; joint assessment «302 700 kroner for ektepar og samboere som ved skattebegrensningen får inntekten fastsatt under ett etter skatteloven § 17-2 annet ledd». § 6-5: «Fradraget som nevnt i skatteloven § 16-1 første ledd skal være 39 100 kroner» and «Beløpsgrensene som nevnt i skatteloven § 16-1 tredje ledd skal være 294 200 kroner i trinn 1 og 437 100 kroner i trinn 2» (Stortingets skattevedtak 2026, FOR-2025-12-18-2747 as amended by FOR-2026-06-19-1243, effective 1 July 2026, official Lovdata https://lovdata.no/dokument/STV/forskrift/2025-12-18-2747, fetched 2026-11-26, SHA-256 5b5084644b4b16911665bc900df8f6fef42fc016681d47e2a85fd2288549bca4); skatteloven § 16-1 (3): «Fradraget nedtrappes med 19,1 prosent av pensjonsinntekt mv. som overstiger beløpsgrensen i trinn 1, og med 6 prosent av pensjonsinntekt mv. som overstiger beløpsgrensen i trinn 2» (official consolidated Lovdata, https://lovdata.no/lov/1999-03-26-14/%C2%A716-1, fetched 2026-11-26, SHA-256 1c60aa4ad6a2f05f152012ed51054371abfedd97b123aea896e0ae310bc820fa); 2025 2025 credit amounts and source quotes remain in NOTax/Params.lean. § 16-10 BSU stays at statutory 10% up to NOK 27 500 per income year; the 2026 household inputs still do not represent its account, home-use, ownership or recapture conditions; its 2025–2026 terms are the official consolidated § 16-10 text, “til og med det inntektsåret vedkommende fyller 33 år”, “10 prosent av innbetalt sparebeløp” and “kan ikke overstige 27 500 kroner per inntektsår” (Lovdata URL https://lovdata.no/lov/1999-03-26-14/%C2%A716-10, fetched 2026-11-26, SHA-256 7d8d1a93c64a4f8e5a0183dfd7b2512c2335f9bb1bfa84b108bd53a4ab29af73).; barnetrygd rates use official NAV 2026 pages https://www.nav.no/barnetrygd and https://www.nav.no/utvidet-barnetrygd (modified 2026-06-22, fetched 2026-11-26; hashes recorded in Y2026/Pit/Params.lean), so B",
    families := familyYear,
    absent := [{ oecd := .other, why := "PwC Norway 3.9.2026 / 25.6.2026 list for 2026 the same taxes as before (wealth tax split 0.35 % municipal + 0.65 % state, property tax, 2.5 % document duty, excise items): no tax of heading 6000; (builder B15)" }, { oecd := .estate, why := "Arveavgift not levied in 2026: arveavgiftsloven repealed for gifts and inheritances from 1.1.2014 (lov 13. des. 2013 nr. 110); no arveavgift vedtak among the 2026 Stortingsvedtak on Lovdata (research no.json entry 12, B)" }],
    notes := ["Norway 2026: kernel 2.10.0 dated model; family statuses in NoGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => NoGlobal.Consumption.unsupported args g ++ NoGlobal.Capital.unsupported args g ++ NoGlobal.Corporate.unsupported args g ++ NoGlobal.Social.unsupported args g ++ NoGlobal.Property.unsupported args g ++ NoGlobal.Y2026.Wealth.unsupported g ++ (NoGlobal.Y2026.Vehicles.notes26 g) ++ (NoGlobal.Y2026.Engangs.notes26 g) }

def model : GlobalModel := NoGlobal.Cover.wrapModel 2026 (NoGlobal.model0.forYear plan)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (NoGlobal.model0.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end NoGlobal.Y2026

namespace NoGlobal
open TaxKernel TaxKernel.Global

/-- Norway with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end NoGlobal
