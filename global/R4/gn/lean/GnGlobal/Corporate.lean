import R4Common
import TaxKernel.Global2
import TaxKernel.WellFormed

/-!
# Guinea 2025: corporate income tax (1200) and withholding (generated from `R4/specs/gn.json`)

Sources: CGI 2021 (`world/B07-west-africa-fr-pt/gn/src/cgi2021.txt`), Loi 2024-23 (LF) OCR.

art. 229: "I. ... toute fraction du bénéfice imposable inférieure à mille (1 000) francs guinéens est négligée. II. Les taux de l'Impôt sur les Sociétés sont fixés comme suit : 1. trente-cinq pourcent (35%) ... téléphonie, les banques et assurances et ... produits pétroliers ; 2. trente pourcent (30%) ... titre d'exploitation minière ; 3. vingt-cinq pourcent (25%) pour les autres personnes morales." CGI 2021 (Loi L/2021/32) edition; the 2025 finance law held (Loi 2024-23) is budgetary and LF 2022-2024 were not checked: grade B.

art. 187 I: "les revenus de capitaux mobiliers de source Guinéenne payés en Guinée et perçus par les personnes ayant leur domicile fiscal ou leur siège de direction effective hors de Guinée, font l'objet d'une retenue à la source égale à 15% du montant brut des revenus distribués"; III: "La même retenue s'applique également aux produits de placements à revenus fixes"; VI: "libératoire". Art. 198 I-III: a withholding on payments by a debtor established in Guinea to a person without tax residence in Guinea for services taxable in Guinea under the VAT territoriality rules; "Le taux de la retenue est fixé à quinze pourcent (15%) du montant brut des sommes versées" (excluding VAT). Twelfth pass (kernel 2.3.0 grade-C withholding): royalty 15 %: CGI 2021 art. 198 I-III with art. 356 Ter I ('une prestation de services peut consister notamment en l'utilisation ou en la cession d'un bien incorporel'): 15 %
-/

namespace GnGlobal
open TaxKernel TaxKernel.Global

def citR : CorpRegime :=
  { name := "Impôt sur les sociétés", sched := Schedule.flat 2500, lossFull := -1, lossExcessBp := 10000 }

-- provenance: property (well-formedness of the parameter record)
theorem citR_valid : TaxKernel.Global.CorpRegime.wf citR = true := by decide

def minT : R4.MinTax := { bp := 0, fixed := 0, floor := 0, cap := -1, onAssets := false }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard R4.corpTax citR minT { profit := 10000999, turnover := 100000000, lossesForward := 0 } 1000 == 2500000
#guard R4.corpTax citR minT { profit := 0, turnover := 1000000000, lossesForward := 0 } 1000 == 0
#guard R4.corpTax citR minT { profit := 5000000, turnover := 20000000, lossesForward := 30000000 } 1000 == 0
#guard R4.corpTax citR minT { profit := 1000000, turnover := 400000000, lossesForward := 0 } 1000 == 250000
def citS0 : CorpRegime :=
  { name := "Impôt sur les sociétés", sched := Schedule.flat 3500, lossFull := -1, lossExcessBp := 10000 }

-- provenance: property (well-formedness of the parameter record)
theorem citS0_valid : TaxKernel.Global.CorpRegime.wf citS0 = true := by decide

def minS0 : R4.MinTax := { bp := 0, fixed := 0, floor := 0, cap := -1, onAssets := false }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard R4.corpTax citS0 minS0 { profit := 10000999, turnover := 100000000, lossesForward := 0 } 1000 == 3500000
#guard R4.corpTax citS0 minS0 { profit := 0, turnover := 1000000000, lossesForward := 0 } 1000 == 0
#guard R4.corpTax citS0 minS0 { profit := 5000000, turnover := 20000000, lossesForward := 30000000 } 1000 == 0
#guard R4.corpTax citS0 minS0 { profit := 1000000, turnover := 400000000, lossesForward := 0 } 1000 == 350000
def citS1 : CorpRegime :=
  { name := "Impôt sur les sociétés", sched := Schedule.flat 3000, lossFull := -1, lossExcessBp := 10000 }

-- provenance: property (well-formedness of the parameter record)
theorem citS1_valid : TaxKernel.Global.CorpRegime.wf citS1 = true := by decide

def minS1 : R4.MinTax := { bp := 0, fixed := 0, floor := 0, cap := -1, onAssets := false }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard R4.corpTax citS1 minS1 { profit := 10000999, turnover := 100000000, lossesForward := 0 } 1000 == 3000000
#guard R4.corpTax citS1 minS1 { profit := 0, turnover := 1000000000, lossesForward := 0 } 1000 == 0
#guard R4.corpTax citS1 minS1 { profit := 5000000, turnover := 20000000, lossesForward := 30000000 } 1000 == 0
#guard R4.corpTax citS1 minS1 { profit := 1000000, turnover := 400000000, lossesForward := 0 } 1000 == 300000
/-- CIT by `company.sector` (kernel 2.5.0 `SectorCorp`): a company whose sector is given and in none of the rules is under the
general rule; an absent sector: `general` (declared here). -/
def citSec : SectorCorp :=
  { general := { regime := citR }, statute := "CGI 2021 art. 229 II 3 (25 % for other companies; base rounded down to 1 000 GNF)", ifAbsent := .general,
    bySector := [{ sectors := ["telecom", "bank", "insurer", "petroleum"], rule := { regime := citS0 }, statute := "CGI 2021 art. 229 II 1 (35 %: telephony companies, banks and insurers, importers, storers and distributors of petroleum products)" },
      { sectors := ["mining"], rule := { regime := citS1 }, statute := "CGI 2021 art. 229 II 2 (30 %: holders of a mining title)" }] }

/-- The minimum tax that goes with the rule `citSec.pick` chose (the rules are told apart by their provision). -/
def citMinFor (st : String) : R4.MinTax :=
  if st == "CGI 2021 art. 229 II 1 (35 %: telephony companies, banks and insurers, importers, storers and distributors of petroleum products)" then minS0 else if st == "CGI 2021 art. 229 II 2 (30 %: holders of a mining title)" then minS1 else minT

/-- **2025 fix GN 2025-FIX-1 (builder B9; reviewer R8 errata 'GN | 1, 8, 13, 15' (a)).** The impôt minimum forfaitaire,
CGI art. 244 as rewritten by LF 2024 (Loi L/2023/0026/CNT) art. 8: "une imposition annuelle d'un montant égal à deux
pourcent (2%) de leur chiffre d'affaires de l'année précédente quels que soient les résultats", at least 20 000 000 GNF
(medium enterprises) / 300 000 000 (large), at most 300 000 000 / 2 000 000 000; liberal professions 10 000 000 (no sector:
not modelled). DGI Précis fiscal 2026 s. 1.2.4.2: large = turnover above 15 bn, medium = 1 to 15 bn; below 1 bn the TPU
applies whatever the form (art. 275; not modelled): no IMF there. The IMF is credited against the IS of the year and the
excess is not refunded (art. 246), so the IS due is the larger of the two (`R4.corpTax`). The line's turnover is taken as
the previous year's. -/
def imf (co : Company) : R4.MinTax :=
  if co.turnover < 1000000000 then minT
  else if co.turnover ≤ 15000000000 then { bp := 200, floor := 20000000, cap := 300000000 }
  else { bp := 200, floor := 300000000, cap := 2000000000 }

def imfStatute : String :=
  "; IMF: CGI art. 244 as rewritten by LF 2024 (L/2023/0026/CNT) art. 8: 2 % of the previous year's turnover, medium enterprises (1-15 bn GNF) 20 000 000 to 300 000 000, large (above 15 bn) 300 000 000 to 2 000 000 000; the IS due is not below it (art. 246)"

/-- The rule's statute, with the IMF's where the minimum exceeds the tax on profit. -/
def citStatute (r : CorpRegime) (co : Company) (st : String) : String :=
  if (imf co).amount co > R4.regularStep r 1000 co then st ++ imfStatute else st

def citSecCharges (g : CanonGlobal) : List Charge :=
  match citSec.pick g with
  | some (r, st) => [R4.citCharge r.regime (imf g.company) g.company (citStatute r.regime g.company st) (step := 1000)]
  | none => []
-- IMF bounds (2025 fix): medium 2 % of 10 bn; large 2 % of 20 bn; caps and floors; below 1 bn none (TPU)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (imf { turnover := 10000000000, profit := 0 }).amount { turnover := 10000000000, profit := 0 } == 200000000
#guard (imf { turnover := 1000000000, profit := 0 }).amount { turnover := 1000000000, profit := 0 } == 20000000
#guard (imf { turnover := 15000000000, profit := 0 }).amount { turnover := 15000000000, profit := 0 } == 300000000
#guard (imf { turnover := 15000000001, profit := 0 }).amount { turnover := 15000000001, profit := 0 } == 300000000
#guard (imf { turnover := 20000000000, profit := 0 }).amount { turnover := 20000000000, profit := 0 } == 400000000
#guard (imf { turnover := 200000000000, profit := 0 }).amount { turnover := 200000000000, profit := 0 } == 2000000000
#guard (imf { turnover := 999999999, profit := 0 }).amount { turnover := 999999999, profit := 0 } == 0
def citSecT0 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"s18-gn-tel\", \"schema\": \"global/2.0\", \"entity\": \"company\", \"company\": {\"turnover\": 10000000, \"profit\": 1000500, \"lossesForward\": 0, \"sector\": \"telecom\"}}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((citSecCharges citSecT0).map (·.due)) == [350000]
def citSecT1 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"s18-gn-min\", \"schema\": \"global/2.0\", \"entity\": \"company\", \"company\": {\"turnover\": 10000000, \"profit\": 1000500, \"lossesForward\": 0, \"sector\": [\"mining\"]}}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((citSecCharges citSecT1).map (·.due)) == [300000]
def citSecT2 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"s18-gn-none\", \"schema\": \"global/2.0\", \"entity\": \"company\", \"company\": {\"turnover\": 10000000, \"profit\": 1000500, \"lossesForward\": 0}}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((citSecCharges citSecT2).map (·.due)) == [250000]
def imfT (t p : Int) : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { turnover := t, profit := p } }
-- 2 bn turnover, no profit: IMF 40 000 000; profit 400 000 000: IS 25 % = 100 000 000 above the IMF; 900 M: no IMF
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((citSecCharges (imfT 2000000000 0)).map (·.due)) == [40000000]
#guard ((citSecCharges (imfT 2000000000 400000000)).map (·.due)) == [100000000]
#guard ((citSecCharges (imfT 900000000 0)).map (·.due)) == [0]
#guard ((citSecCharges (imfT 2000000000 0)).map (·.statute)).all (fun s => (s.splitOn "IMF: CGI art. 244").length == 2)
#guard ((citSecCharges (imfT 2000000000 400000000)).map (·.statute)).all (fun s => (s.splitOn "IMF").length == 1)
def whtR : Wht :=
  { name := "Retenues à la source (non-résidents)",
    rules := [{ kind := .dividend, rateBp := 1500, statute := "CGI art. 187 I (15 %)" },
              { kind := .interest, rateBp := 1500, statute := "CGI art. 187 III (15 %)" },
              { kind := .services, rateBp := 1500, statute := "CGI art. 198 III (15 %)" },
              { kind := .royalty, rateBp := 1500, statute := "CGI 2021 art. 198 I-III with art. 356 Ter I ('une prestation de services peut consister notamment en l'utilisation ou en la cession d'un bien incorporel'): 15 %" }] }

-- provenance: property (well-formedness of the parameter record)
theorem whtR_valid : TaxKernel.Global.Wht.wf whtR = true := by decide
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard whtR.amount { kind := .dividend, amount := 1000000 } == 150000
#guard whtR.amount { kind := .interest, amount := 1000000 } == 150000
#guard whtR.amount { kind := .services, amount := 1000000 } == 150000
#guard whtR.amount { kind := .royalty, amount := 1000000 } == 150000
def corporate : Family :=
  { name := "1200 Impôt sur les sociétés", covers := [.cit],
    run := fun _ g _ => if g.entity != .company then [] else citSecCharges g ++ whtR.charges g.company }

def gamingNotes (g : CanonGlobal) : List String :=
  let sectors := (companySectors g).getD []
  if ["gaming", "gambling", "betting"].any sectors.contains then ["Gaming operator: gaming tax and player withholding not computed; gaming-specific VAT treatment requires transaction details"] else []

def corporateNotes (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  gamingNotes g ++
  ["CGI 2021 art. 229 by company.sector: 'telecom', 'bank', 'insurer', 'petroleum' (import, storage and distribution of petroleum products) 35 %; 'mining' (holders of a mining title) 30 %; another sector 25 %; no sector given: 25 % (declared)", "IMF (CGI art. 244 as rewritten by LF 2024 L/2023/0026/CNT art. 8; 2025 fix): 2 % of the turnover, taken as the previous year's; medium enterprises (turnover 1-15 bn GNF) 20 000 000 to 300 000 000, large (above 15 bn) 300 000 000 to 2 000 000 000; the liberal professions' flat 10 000 000 is not modelled (no sector); below 1 bn of turnover the TPU (art. 275, 5 % of turnover) replaces IS and IMF whatever the form: not modelled (the IS charge stands, no IMF)", "royalties: art. 198 covers services as defined in art. 356 Ter; whether royalties fall under it was not established"] ++ citSec.notes "Impôt sur les sociétés" g ++ citSec.unknown "Impôt sur les sociétés" g

end GnGlobal

-- O3b literal pins: begin (expected values by hand from the law; arithmetic in comments)
-- provenance: statute (CGI art. 244 as rewritten by LF 2024 (L/2023/0026/CNT) art. 8: "deux pourcent (2%) de leur chiffre d'affaires"; DGI Précis fiscal 2026 s. 1.2.4.2 size classes)
-- turnover 7654321987, medium (1-15 bn): 2 % = 153086439.74 -> 153086439, inside 20 000 000..300 000 000
#guard (GnGlobal.imf { turnover := 7654321987, profit := 0 }).amount { turnover := 7654321987, profit := 0 } == 153086439
-- provenance: statute (CGI art. 244 as rewritten by LF 2024 (L/2023/0026/CNT) art. 8: "deux pourcent (2%) de leur chiffre d'affaires"; DGI Précis fiscal 2026 s. 1.2.4.2 size classes)
-- turnover 23456789012, large (above 15 bn): 2 % = 469135780.24 -> 469135780, inside 300 000 000..2 000 000 000
#guard (GnGlobal.imf { turnover := 23456789012, profit := 0 }).amount { turnover := 23456789012, profit := 0 } == 469135780
-- note: the medium cap 300 000 000 and the 15 000 000 000 cut coincide with the large floor (2 % of 15 bn = 300 000 000), so no output separates a +1 change there.
-- O3b literal pins: end
