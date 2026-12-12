import TmGlobal.Model
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Turkmenistan: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/tm.json` (reviewer R4 rows tm pit; tm 0, 1, 2, 3) by builder B4. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/tm_cfg.json`; TM VAT unsupported propagation subsequently generated from `owners/TM/work/Y2026_Model_vat.template.lean` by `owners/TM/vat_turnover_cycle.py`; imported-excise warning generated from `owners/TM/work/Y2026_import.template.lean` by `owners/TM/generate_import_excise_guard.py`.

| 2025 family | 2026 |
|---|---|
| PIT | same (A): Tax Code arts. 192 (1), 172 (2) (reviewer R4 tm pit) |
| CIT and withholding, VAT and excise | same (B as 2025): arts. 103, 119, 172 (1), 180 (3) unchanged (reviewer R4 tm 0-3) |
-/

namespace TmGlobal.Y2026
open TaxKernel TaxKernel.Global Lean


/-- Current domestic-production base read in the official consolidated Tax Code. -/
def domesticFamily26 : Family :=
  {
    name := "5111 НДС, 5121 акциз"
    covers := [.vat, .excise]
    run := fun a g p =>
      (TmGlobal.Consumption.families.flatMap fun f => f.run a { g with year := 2025 } p).map fun c =>
        if c.oecd == .excise then { c with statute := c.statute ++ "; Read officialMejlis TaxCode10 served26November2026 articles117(1),(9),(12),119: domestic value includes excise/excludes VAT, rates34.5/44.85/70.15/88.55/40%; reserve deduction assumed already net. Currentconsolidation last119amendment30November2024. Imported excise treatment uncomputed; later unconsolidated amendments unread." } else c
  }

/-- Mandatory employer state pension insurance contribution rate for 2026: 20 % (2000 bp).
Source: Law of Turkmenistan "Döwlet pensiýa ätiýaçlandyrmasy hakynda" (31 March 2012 No. 287-IV,
consolidated with amendments through 22 November 2025 No. 184-VII, in force 2026),
official Mejlis text https://www.mejlis.gov.tm/single-law/218?lang=tm (read 2026-12-04;
held copy owners/TM/law/tm_pension_insurance_tm.txt,
SHA-256 62dbad4e6fdce367e22b6478f5a7259f986ee8dc2956dd2c0c8a5b63b654a51d).
- Art. 20(1)(1): "şu Kanunyň 19-njy maddasynyň birinji böleginiň 1-nji bendine laýyklykda pensiýa
  gatançlaryny hasaplamak üçin kesgitlenilen binýadyň 20 göterimi" (20 % of the Art. 19(1)(1) base).
- Art. 19(1)(1): "işleri we hyzmatlary ýerine ýetirmek üçin zähmet şertnamalary we raýat-hukuk
  häsiýetli şertnamalar ... boýunça we zähmet gatnaşyklaryna giren şahsy taraplara tölenilýän
  zähmet, diňleýji hem-de beýleki haklar (pul we önüm görnüşinde)" (gross remuneration in cash and
  in kind, no floor and no ceiling).
- Art. 7(1): "Türkmenistanyň döwlet pensiýa ätiýaçlandyrmasy bilen gurşalyp alnan raýatlary,
  Türkmenistanda hemişelik ýaşaýan daşary ýurt raýatlary we raýatlygy bolmadyk adamlar
  ätiýaçlandyrylan şahslar bolup durýarlar."
- Art. 23(5)(1): "şu Kanunyň 6-njy maddasynyň birinji böleginiň 1-3-nji bentlerinde görkezilenler
  ... - özleriniň hasabyna" (paid from the employer's own funds).
- Art. 20(4): voluntary ("meýletin") employee pension insurance >= 2 %; no mandatory employee SSC.
Conditions:
- Employer (legal entity, registered foreign branch, or individual entrepreneur employing a worker,
  Arts. 6(1)(1)-(3), 20(1)(1)(a),(d)): modelled for non-company household adults with wages > 0.
- Insured person (Art. 7(1)-(2)): input flag `taxResident` (defaults to true when omitted; false
  excludes non-residents).
- Base = gross employment wages, no floor, no ceiling (Art. 19(1)(1)): modelled (`pos a.wages`).
- Art. 19(4) exempt payments, Art. 20(1)(1)(b) state payment for disabled orgs, Art. 20(2) +3.5 %
  occupational pension for Art. 6(2) workplaces, Art. 20(3) presidential reduced rates, and
  Art. 20(1)(2)/(4) self-employed / individual-employer min-wage rates: not modelled.
Rounding: Law No. 287-IV states no special rounding rule; whole-manat half-up is used. -/
def employerPensionRate26 : Int := 2000

def employerPension26 : Family :=
  { name := "2200 mandatory employer state pension insurance (Law No. 287-IV arts. 19-20, 23)",
    covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.entity == .company then [] else
        g.household.adults.zipIdx.filterMap fun (a, k) =>
          let insured := boolField ((TaxKernel.K.«adults».arr g.household.raw)[k]?.getD Json.null) "taxResident" true
          let b := pos a.wages
          let due := divR .halfUp (employerPensionRate26 * b) BP
          if !insured || b <= 0 || due <= 0 then none else
            some (charge .sscEmployer "Hökmany pensiýa ätiýaçlandyrmasy (iş beriji)" b id
              (fun x => divR .halfUp (employerPensionRate26 * x) BP)
              (event := s!"adult {k + 1}") (level := .social) (bearer := .employer)
              (statute := "Türkmenistanyň «Döwlet pensiýa ätiýaçlandyrmasy hakynda» Kanuny (31.03.2012 № 287-IV, 22.11.2025 № 184-VII red.), m. 6(1)(1)-(3), 7(1)-(2), 19(1)(1), 20(1)(1), 23(5)(1): 20 % zähmet hakyndan iş berijiniň hasabyna; mejlis.gov.tm/single-law/218?lang=tm 2026-12-04")) }

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 corporate income tax and withholding" =>
    .same "Tax Code art. 172 (1) profit tax (last worded 3.6.2023) and art. 180 (3) non-residents 15 % (last amended 8.6.2019) in the Mejlis consolidated Tax Code served 20.11.2026 (amending laws to 30.9.2025); residual gap: a 2026 amendment not yet consolidated (reviewer R4 tm 2, 3, A; 2025 grade B kept; builder B4)"
  | "5111 НДС, 5121 акциз" => .replace [domesticFamily26]
  | "6000 target fee for improvement of towns and villages (Tax Code arts. 207-208)" =>
    .same "Tax Code arts. 207-208 (last worded by the Law of 1.12.2018) in the Mejlis consolidated Tax Code served 20.11.2026 (amending laws to 30.9.2025): 5 manat a month for other individuals, unchanged (reviewer R20, A; builder B17)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Tax Code art. 192 (1) 10 % (worded by the Law of 3.6.2023) and art. 172 (2) dividends 15 % as in the 1.x model: the Mejlis consolidated Tax Code served 20.11.2026 incorporates amending laws to 30.9.2025 and cites no 2026 amending law (reviewer R4 tm pit, A; builder B4)",
    families := familyYear,
    extra := [employerPension26],
    absent := [{ oecd := .payroll, why := "It does levy, as a local fee, a target fee for the improvement of towns and villages on every employed resident individual of 5 manat a month (arts. 207-208, last amended 1.12.2018; individual ent ... (builder B17)" }, { oecd := .wealth, why := "not levied in both years: Mejlis consolidated Tax Code as served 20.11.2026 (amending laws to 30.9.2025 incorporated; the in-force text in late 2026) Part II holds only VAT, excise, subsoil tax, p ... (builder B17)" }, { oecd := .estate, why := "not levied in both years: Mejlis consolidated Tax Code as served 20.11.2026 (amending laws to 30.9.2025 incorporated; the in-force text in late 2026) Part II has no inheritance or gift tax, and PI ... (builder B17)" }],
    notes := ["Turkmenistan 2026: kernel 2.10.0 dated model; family statuses in TmGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => TmGlobal.Other.unsupported args g ++ TmGlobal.Consumption.vatSpecialUnsupported g ++ TmGlobal.Consumption.importExciseUnsupported g }

def model : GlobalModel := TmGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (TmGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"
#guard ((employerPension26.run [] { id := "w", household := { id := "w", adults := [{ wages := 36000 }] } } []).map (·.due)) == [7200]
#guard ((employerPension26.run [] { id := "c2", household := { id := "c2", adults := [{ wages := 45000 }, { wages := 25000 }] } } []).map (·.due)) == [9000, 5000]
#guard ((employerPension26.run [] { id := "z", household := { id := "z", adults := [{ wages := 0 }] } } []).map (·.due)) == []
#guard ((employerPension26.run [] { id := "co", household := { id := "co", adults := [{ wages := 36000 }] }, entity := .company } []).map (·.due)) == []

end TmGlobal.Y2026

namespace TmGlobal
open TaxKernel TaxKernel.Global

/-- Turkmenistan with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end TmGlobal
