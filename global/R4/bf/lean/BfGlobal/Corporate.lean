import R4Common
import TaxKernel.WellFormed
import BfGlobal.ChargeIds

/-!
# Burkina Faso 2025: corporate income tax (1200) and withholding (generated from `R4/specs/bf.json`)

Sources: CGI updated to the LF 2023 (`world/B07-west-africa-fr-pt/bf/src/CGI-LF2023-b.txt`), LF 2024 and LFR 2024 OCR.

art. 87: "Le taux de l'impôt sur les sociétés est de 27,5 %. … Toute fraction du bénéfice imposable inférieure à mille …"; art. 24 (loi n° 051-2019): "Le minimum forfaitaire est égal à 0,5 % du chiffre d'affaires … En aucun cas le montant ne peut être inférieur à : un million (1.000.000) de francs CFA pour les contribuables relevant du régime du bénéfice réel normal" (300 000 F under the simplified regime).

art. 210: "une retenue à la source est opérée sur les sommes que les personnes physiques ou morales non résidentes au Burkina Faso perçoivent en rémunération de prestations de toute nature fournies ou utilisées au Burkina Faso"; art. 211 lists studies, consulting, technical assistance, head-office costs and the use of patents, trademarks, designs and copyrights; art. 212: "Le taux de la retenue à la source est fixé à 20 % du montant net des sommes versées aux personnes non établies au Burkina Faso". Art. 140: income from securities 12,5 %; income from claims 25 % (halved for deposit accounts). Art. 132(6) includes borrowings of the companies in points 1 and 2 even without negotiable securities; ordinary corporate loan interest therefore falls under art. 140(2), 12,5 %.
-/

namespace BfGlobal
open TaxKernel TaxKernel.Global

def citR : CorpRegime :=
  { name := "Impôt sur les sociétés", chargeId := some BfGlobal.ChargeIds.ImpotSurLesSocietes, sched := Schedule.flat 2750, lossFull := -1, lossExcessBp := 10000 }

-- provenance: property (well-formedness of the parameter record)
theorem citR_valid : TaxKernel.Global.CorpRegime.wf citR = true := by decide

def minT : R4.MinTax := { bp := 50, fixed := 0, floor := 1000000, cap := -1, onAssets := false }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard R4.corpTax citR minT { profit := 10000999, turnover := 100000000, lossesForward := 0 } 1000 == 2750000
#guard R4.corpTax citR minT { profit := 0, turnover := 1000000000, lossesForward := 0 } 1000 == 5000000
#guard R4.corpTax citR minT { profit := 5000000, turnover := 20000000, lossesForward := 30000000 } 1000 == 1000000
#guard R4.corpTax citR minT { profit := 1000000, turnover := 400000000, lossesForward := 0 } 1000 == 2000000
/-- National BF, rule years 2025 and 2026: CGI art. 132(6), « emprunts de toute nature »;
« même si les emprunts ne sont pas constatés par des titres »; art. 140(2), « 12,5 % pour tous autres produits ».
Source: official CGI 2023, art. 132 as amended by loi 029-2022/ALT art. 31 (24 December 2022),
https://dgi.bf/wp-content/uploads/2023/08/Code-general-des-impots-a-jour-avec-la-LF-2023.pdf
SHA256 9023c813221d7bfbd6ba075143758ff35b4e1970de80e2041da156bacaa6ee46;
confirmed in official CGI 2026, https://dgi.bf/wp-content/uploads/2026/10/CGI-2026-v2.pdf
SHA256 a8acc390c74bc605540ad493c09e6f9381b5a20148b8804810a164256f7f8c5c.
This family covers BF company payers. Art. 140(2): « 6 % pour les intérêts, arrérages et autres produits des obligations émises au Burkina Faso »; this exception needs an instrument input and remains unclassified. -/
def whtR : Wht :=
  { name := "IRVM / retenues non-résidents",
    rules := [{ kind := .services, rateBp := 2000, statute := "CGI art. 210-212 (20 %)" },
              { kind := .royalty, rateBp := 2000, statute := "CGI art. 211-212 (use of patents, trademarks, copyrights: 20 %)" },
              { kind := .dividend, rateBp := 1250, statute := "CGI art. 140 2) (IRVM 12,5 %)" },
              { kind := .interest, rateBp := 1250, statute := "CGI 2025/2026 arts. 132(6), 140(2): emprunts de toute nature; 12,5 % pour tous autres produits" }] }

-- provenance: property (well-formedness of the parameter record)
theorem whtR_valid : TaxKernel.Global.Wht.wf whtR = true := by decide
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard whtR.amount { kind := .services, amount := 1000000 } == 200000
#guard whtR.amount { kind := .royalty, amount := 1000000 } == 200000
#guard whtR.amount { kind := .dividend, amount := 1000000 } == 125000
#guard whtR.amount { kind := .interest, amount := 1000000 } == 125000
def corporate : Family := Family.withFamilyId (
  { name := "1200 Impôt sur les sociétés", covers := [.cit],
    run := fun _ g _ => if g.entity != .company then [] else [R4.citCharge citR minT g.company "CGI art. 87 (27,5 %, fraction below 1 000 F dropped), art. 23-24 (minimum forfaitaire 0,5 % of turnover, at least 1 000 000 F under the régime du réel normal)" (step := 1000)] ++ whtR.charges g.company }) ⟨"BfGlobal.corporate"⟩

/-- 2025 fix (builder B7; reviewer R6 erratum BF 3): the art. 212 note names the LFR 2025 rate for road freight from
23.10.2025 (the payment input has no road-freight kind). -/
def corporateNotes (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  ["CGI art. 24: 300 000 F floor for the régime du réel simplifié not applied", "LF 2025 held: art. 16 changes CGI art. 139 payment timing", "art. 212: 10 % for road transport by ECOWAS providers without proof of residence (to 22.10.2025) and, as amended by LFR 2025 (loi n° 014-2025/ALT) art. 6 from 23.10.2025, on sums paid exclusively for road freight of goods: not modelled (road freight is not separable from services, taxed at 20 %); corporate borrowings are included by CGI art. 132(6), including non-negotiable loans, and bear 12,5 % under art. 140(2); CGI art. 140(2): « 6 % pour les intérêts, arrérages et autres produits des obligations émises au Burkina Faso »; the payment input has no instrument field"]

end BfGlobal

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3, applied by B4; not the model's output)
-- provenance: statute (law/bf_cgi2026_dgi.txt: "elles ont réalisées. Section 4 - Calcul et paiement de l’impôt Art.87.- Le taux de l’impôt sur les Art.89.- (loi n°029-2022/ALT du 24 sociétés est de 27,5 %. Il s’applique sans décembre 2022", quoted): 27.5 % of the profit; a company with profit 1,000,000 / 10,000,000 and no other item owes 275,000 / 2,750,000
#guard BfGlobal.citR.citTax { profit := 1000000, turnover := 0 } == 275000
#guard BfGlobal.citR.citTax { profit := 10000000, turnover := 0 } == 2750000
-- B3 statute tests: end
