import R4Common
import TaxKernel.Global2
import TaxKernel.WellFormed

/-!
# Congo 2025: corporate income tax (1200) and withholding (generated from `R4/specs/cg.json`)

Code général des impôts tome 1 (local copy `world/B08-central-africa-fr/cg/law/cgi_tome1.txt`, edition without post-2021 amendment notes); Journal officiel 2022-2025 issues held locally do not include the LF 2025. Pass 9: the Journal officiel special editions held under `world/B08-central-africa-fr/cg/law/jo/` were read for P1/P2: `jo-2024-15-sp.txt` = LF 2025 (Loi n° 47-2024: art. 122 IS 30 % restored, art. 8 of the excise text new rates, VAT art. 7 items 12 and 22 only), `congo-jo-2023-06-sp.raw.txt` = LF 2024 (Loi n° 39-2023, which modifies and completes loi n° 12-97 on VAT: art. 7 exemptions, art. 22 rates, art. 38 A centimes additionnels). Withholding from CGI tome 1 (`cgi_tome1.txt`) art. 185 ter. Thirteenth pass: CGI tome 2 (an archived copy of finances.gouv.cg `CGI Tome II.pdf`, capture 2021-08-15, 171 pages), saved as `R4/fetch/p13/cg_cgi_tome2.pdf`.

LF 2025 (Loi n° 47-2024), point 6, restoring the rate in force before the 2020 (COVID) amending finance law: CGI tome 1 art. 122 (new) "Le taux de l'impôt sur les sociétés est fixé à 30%", fractions of profit below 1 000 FCFA disregarded; art. 122 A (new), by derogation: 25 % (microfinance, private education, ...), 28 % (mines and quarries, property), 33 % (foreign legal persons of art. 126 ter ff.).

Ordinary foreign loan interest is subject to20% source collection under CGI185terA(2)(c),B,C(1)-(2),E-F,
as rewritten by enacted Law 23/2020 art. 36 item 3. The older Minister-hosted CGI text states an exemption
under the1996/2000 article; that article was replaced and does not establish2025 treatment. The2023
Act preserves the ordinary A(a-h) scope and Cgeneral rate;2024/25 changes do not reinstate the old
loan exemption. Negotiable bonds are excluded from185terA and use their separate IRVM provisions.
Source: https://sgg.cg/JO/2020/congo-jo-2020-03-sp.pdf (actual full primary provisions read).
Dividends use CGI TomeII LivreIII art.3(1) ordinary15% as replaced by Law48/2014 art.7 and repeated
 by Law10/2015 art.7; the separate2026 IRCM provisions
apply15% to dividends and ordinary loan interest for that year.
-/

namespace CgGlobal
open TaxKernel TaxKernel.Global

def citR : CorpRegime :=
  { name := "Impôt sur les sociétés", sched := Schedule.flat 3000, lossFull := -1, lossExcessBp := 10000 }

-- provenance: property (well-formedness of the parameter record)
theorem citR_valid : TaxKernel.Global.CorpRegime.wf citR = true := by decide

def minT : R4.MinTax := { bp := 0, fixed := 0, floor := 0, cap := -1, onAssets := false }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard R4.corpTax citR minT { profit := 10000999, turnover := 100000000, lossesForward := 0 } 1000 == 3000000
#guard R4.corpTax citR minT { profit := 0, turnover := 1000000000, lossesForward := 0 } 1000 == 0
#guard R4.corpTax citR minT { profit := 5000000, turnover := 20000000, lossesForward := 30000000 } 1000 == 0
#guard R4.corpTax citR minT { profit := 1000000, turnover := 400000000, lossesForward := 0 } 1000 == 300000
def citS0 : CorpRegime :=
  { name := "Impôt sur les sociétés", sched := Schedule.flat 2500, lossFull := -1, lossExcessBp := 10000 }

-- provenance: property (well-formedness of the parameter record)
theorem citS0_valid : TaxKernel.Global.CorpRegime.wf citS0 = true := by decide

def minS0 : R4.MinTax := { bp := 0, fixed := 0, floor := 0, cap := -1, onAssets := false }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard R4.corpTax citS0 minS0 { profit := 10000999, turnover := 100000000, lossesForward := 0 } 1000 == 2500000
#guard R4.corpTax citS0 minS0 { profit := 0, turnover := 1000000000, lossesForward := 0 } 1000 == 0
#guard R4.corpTax citS0 minS0 { profit := 5000000, turnover := 20000000, lossesForward := 30000000 } 1000 == 0
#guard R4.corpTax citS0 minS0 { profit := 1000000, turnover := 400000000, lossesForward := 0 } 1000 == 250000
def citS1 : CorpRegime :=
  { name := "Impôt sur les sociétés", sched := Schedule.flat 2800, lossFull := -1, lossExcessBp := 10000 }

-- provenance: property (well-formedness of the parameter record)
theorem citS1_valid : TaxKernel.Global.CorpRegime.wf citS1 = true := by decide

def minS1 : R4.MinTax := { bp := 0, fixed := 0, floor := 0, cap := -1, onAssets := false }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard R4.corpTax citS1 minS1 { profit := 10000999, turnover := 100000000, lossesForward := 0 } 1000 == 2800000
#guard R4.corpTax citS1 minS1 { profit := 0, turnover := 1000000000, lossesForward := 0 } 1000 == 0
#guard R4.corpTax citS1 minS1 { profit := 5000000, turnover := 20000000, lossesForward := 30000000 } 1000 == 0
#guard R4.corpTax citS1 minS1 { profit := 1000000, turnover := 400000000, lossesForward := 0 } 1000 == 280000
/-- CIT by `company.sector` (kernel 2.5.0 `SectorCorp`): a company whose sector is given and in none of the rules is under the
general rule; an absent sector: `general` (declared here). -/
def citSec : SectorCorp :=
  { general := { regime := citR }, statute := "CGI tome 1 art. 122 as substituted by Loi n° 47-2024 (LF 2025) point 6 (30 %; fraction below 1 000 F disregarded); art. 122 A: 25 % microfinance and private education, 28 % mining/quarrying and property, 33 % foreign legal persons under art. 126 ter", ifAbsent := .general,
    bySector := [{ sectors := ["microfinance", "privateEducation"], rule := { regime := citS0 }, statute := "CGI tome 1 art. 122 A (Loi n° 47-2024, LF 2025): 25 % for microfinance and private education run as a company" },
      { sectors := ["mining", "quarrying", "realEstate"], rule := { regime := citS1 }, statute := "CGI tome 1 art. 122 A (Loi n° 47-2024, LF 2025): 28 % for mines and quarries and property letting" }] }

/-- The minimum tax that goes with the rule `citSec.pick` chose (the rules are told apart by their provision). -/
def citMinFor (st : String) : R4.MinTax :=
  if st == "CGI tome 1 art. 122 A (Loi n° 47-2024, LF 2025): 25 % for microfinance and private education run as a company" then minS0 else if st == "CGI tome 1 art. 122 A (Loi n° 47-2024, LF 2025): 28 % for mines and quarries and property letting" then minS1 else minT

def citSecCharges (g : CanonGlobal) : List Charge :=
  match citSec.pick g with
  | some (r, st) => [R4.citCharge r.regime (citMinFor st) g.company st (step := 1000)]
  | none => []
def citSecT0 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"s18-cg-mf\", \"schema\": \"global/2.0\", \"entity\": \"company\", \"company\": {\"turnover\": 10000000, \"profit\": 1000999, \"lossesForward\": 0, \"sector\": \"microfinance\"}}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((citSecCharges citSecT0).map (·.due)) == [250000]
def citSecT1 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"s18-cg-min\", \"schema\": \"global/2.0\", \"entity\": \"company\", \"company\": {\"turnover\": 10000000, \"profit\": 1000999, \"lossesForward\": 0, \"sector\": \"mining\"}}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((citSecCharges citSecT1).map (·.due)) == [280000]
def citSecT2 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"s18-cg-none\", \"schema\": \"global/2.0\", \"entity\": \"company\", \"company\": {\"turnover\": 10000000, \"profit\": 1000999, \"lossesForward\": 0}}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((citSecCharges citSecT2).map (·.due)) == [300000]
def whtR : Wht :=
  { name := "Retenue à la source sur les non-résidents",
    rules := [{ kind := .services, rateBp := 2000, statute := "CGI art. 185 ter (20 %)" },
              { kind := .royalty, rateBp := 2000, statute := "CGI art. 185 ter (20 %, revenus réalisés au Congo)" },
              { kind := .dividend, rateBp := 1500, statute := "CGI tome 2 livre III arts.1(1),3(1),7-9; Law48/2014 art.7 Section2 II.2 and Law10/2015 art.7: ordinary dividend IRVM15%; official SGG JO2015-01-sp p.13 and2015-05-sp p.15; later2022-25 fiscal changes preserve this rate" },
              { kind := .interest, rateBp := 2000, statute := "CGI185terA(2)(c),B,C(1)-(2),E-F as replaced by Law 23/2020 art. 36 item 3: ordinary fixed-income loan interest to nonresidents20%gross excludingVAT; negotiable bonds are outside185terA and have separate IRVM rules. LF2023 preserves A(a-h) and Cgeneral20%." }] }

-- provenance: property (well-formedness of the parameter record)
theorem whtR_valid : TaxKernel.Global.Wht.wf whtR = true := by decide
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard whtR.amount { kind := .services, amount := 1000000 } == 200000
#guard whtR.amount { kind := .royalty, amount := 1000000 } == 200000
#guard whtR.amount { kind := .dividend, amount := 1000000 } == 150000
#guard whtR.amount { kind := .interest, amount := 1000000, toCompany := true } == 200000
def corporate : Family := Family.withFamilyId (
  { name := "1200 Impôt sur les sociétés", covers := [.cit],
    run := fun _ g _ => if g.entity != .company then [] else citSecCharges g ++ whtR.charges g.company }) ⟨"CgGlobal.corporate"⟩

def corporateNotes (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  ["art. 122 A by company.sector: 'microfinance', 'privateEducation' 25 %; 'mining' (also 'quarrying'), 'realEstate' 28 %; another sector or none given: 30 % (declared); the 33 % rate for foreign legal persons under art. 126 ter is not modelled (not a sector)", "the IS has no minimum here: the taxe spéciale sur les sociétés (tome 1 arts. 168-171, a turnover-based minimum in force in 2025 and abolished by LF 2026, Loi 42-2025, from 2026) is not modelled, its 2025 rate not read (2025 fix CG 2025-FIX-1, reviewer R8 errata)", "CGI tome 1 edition date not established (flagged); LF 2025 point 7 amends the retenue article only for wholesalers' 10 % retenue on rebates", "IRVM dividends: ordinary 15 % under tome 2 livre III art.3(1), replaced by Law48/2014 art.7 and repeated by Law10/2015 art.7. The posted2021 consolidation20% is obsolete. Ordinary foreign loan interest: 20 % under art. 185 ter A(2)(c), B, C(1)-(2), E-F, replaced by Law 23/2020 art. 36 item 3, for both company and individual lenders. Negotiable bonds have separate provisions. The 2026 IRCM rules use 15 %."] ++ citSec.notes "Impôt sur les sociétés" g ++ citSec.unknown "Impôt sur les sociétés" g

-- PwC Worldwide Tax Summaries, Republic of Congo, Corporate - Taxes on corporate income (last reviewed 07 Aug 2026),
-- law/secondary/pwc_cg_corporate_taxes-on-corporate-income_20261213.txt: "A CIT rate of 25% applies for microfinance companies and private schools organised as a company."
-- "A CIT rate of 28% applies for mining companies and real estate companies." Expected values: hand arithmetic (10,000,000 x 25 % / 28 %).
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries Republic of Congo, 2026)
#guard R4.corpTax citS0 minS0 { profit := 10000000, turnover := 100000000, lossesForward := 0 } 1000 == 2500000
#guard R4.corpTax citS1 minS1 { profit := 10000000, turnover := 100000000, lossesForward := 0 } 1000 == 2800000

-- PwC Worldwide Tax Summaries, Republic of Congo, Corporate - Withholding taxes (last reviewed 07 Aug 2026), law/secondary/pwc_cg_corporate_withholding-taxes_20261213.txt:
-- "companies that have no tax residence in the Republic of Congo are subject to a 20% WHT ... works or services of any nature"; "Dividends distributed by a Congolese
-- company are subject to a 15% WHT"; rates table, "Non-resident corporations and individuals (Non-treaty)": dividends 15, royalties 20.
-- Interest is not settled here: PwC's table prints 20, while Loi n° 42-2025 arts. 105 B, 110 A (official, held in law/) set 15 % for 2026 (whtR26). Expected values: hand arithmetic.
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries Republic of Congo, 2026)
#guard whtR.amount { kind := .services, amount := 5000000 } == 1000000
#guard whtR.amount { kind := .royalty, amount := 5000000 } == 1000000
#guard whtR.amount { kind := .dividend, amount := 5000000 } == 750000

end CgGlobal
