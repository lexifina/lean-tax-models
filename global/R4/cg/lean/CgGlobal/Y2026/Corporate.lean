import CgGlobal.Model
import TaxKernel.WellFormed

/-! # Congo 2026: IS and withholding after the CEMAC transposition of LF 2026 (builder B9)

Loi n° 42-2025 (LF 2026, JO édition spéciale n° 3-2026, art. 47 point 1; reviewer R8, research/src/cg/r8/jo3raw.txt):
* CGI tome 1 art. 86 A: "toute fraction du bénéfice imposable inférieure à 1.000 FCFA est négligée. 2. Le taux général
  de l'impôt sur les sociétés est fixé à 28%. 3. ... a) 25% ... microfinance ou ... enseignement privé ... b) 28% ...
  mines et des carrières ou ... exploitation immobilière; c) 33% pour les personnes morales étrangères";
* art. 86 C: "Le montant de l'impôt sur les sociétés ne peut être inférieur à un minimum de perception", base "le
  montant total des produits d'exploitation, des produits financiers et des produits hors activité ordinaire", "3. Le
  taux du minimum de perception est fixé à 1%", credited against the IS of the year and not refunded (6-7): the IS due
  is the larger (`R4.corpTax`); the line's turnover is taken as that total;
* art. 86 D: services rendered by and royalties paid to non-residents, 20 % (as in 2025);
* arts. 105 B, 107 a), 110, 110 A a): IRCM 15 % ("Le taux de l'impôt sur le revenu des capitaux mobiliers est fixé à
  15%") withheld finally on dividends and on interest of loans, deposits and current accounts paid by an enterprise
  operating in Congo to non-residents (2025: dividends 15 %, ordinary foreign-loan interest 20 %).
Applies to the 2026 financial year. -/

namespace CgGlobal.Y2026
open TaxKernel TaxKernel.Global

def lf26 : String := "Loi n° 42-2025 (LF 2026, CEMAC Directive 0119/25 transposed)"

def citR26 : CorpRegime := { CgGlobal.citR with sched := Schedule.flat 2800 }

-- provenance: property (well-formedness of the parameter record)
theorem citR26_valid : TaxKernel.Global.CorpRegime.wf citR26 = true := by decide
def citS0_26 : CorpRegime := { CgGlobal.citS0 with sched := Schedule.flat 2500 }

-- provenance: property (well-formedness of the parameter record)
theorem citS0_26_valid : TaxKernel.Global.CorpRegime.wf citS0_26 = true := by decide
def citS1_26 : CorpRegime := { CgGlobal.citS1 with sched := Schedule.flat 2800 }

-- provenance: property (well-formedness of the parameter record)
theorem citS1_26_valid : TaxKernel.Global.CorpRegime.wf citS1_26 = true := by decide

/-- art. 86 C: 1 % of the year's income (turnover). -/
def minP : R4.MinTax := { bp := 100 }

def citSec26 : SectorCorp :=
  { general := { regime := citR26 }, statute := "CGI tome 1 art. 86 A 1-2 as set by " ++ lf26 ++ " (28 %; fraction below 1 000 F disregarded); art. 86 C (minimum de perception 1 % of operating, financial and HAO income)", ifAbsent := .general,
    bySector := [{ sectors := ["microfinance", "privateEducation"], rule := { regime := citS0_26 }, statute := "CGI tome 1 art. 86 A 3 a) (" ++ lf26 ++ "): 25 % for microfinance and private education run as a company; art. 86 C minimum 1 %" },
      { sectors := ["mining", "quarrying", "realEstate"], rule := { regime := citS1_26 }, statute := "CGI tome 1 art. 86 A 3 b) (" ++ lf26 ++ "): 28 % for mines and quarries and property letting; art. 86 C minimum 1 %" }] }

def citSecCharges26 (g : CanonGlobal) : List Charge :=
  match citSec26.pick g with
  | some (r, st) => [R4.citCharge r.regime minP g.company st (step := 1000)]
  | none => []

def whtR26 : Wht :=
  { name := "Retenue à la source sur les non-résidents",
    rules := [{ kind := .services, rateBp := 2000, statute := "CGI tome 1 art. 86 D (" ++ lf26 ++ "): 20 % on services rendered by non-residents" },
              { kind := .royalty, rateBp := 2000, statute := "CGI tome 1 art. 86 D (" ++ lf26 ++ "): 20 % on royalties paid to non-residents" },
              { kind := .dividend, rateBp := 1500, statute := "CGI tome 1 arts. 107 a), 110, 110 A a) (" ++ lf26 ++ "): IRCM 15 %, final withholding on dividends paid to non-residents" },
              { kind := .interest, rateBp := 1500, statute := "CGI tome 1 arts. 105 B, 107 a), 110, 110 A a) (" ++ lf26 ++ "): IRCM 15 %, final withholding on interest of loans, deposits and current accounts paid to non-residents" }] }

-- provenance: property (well-formedness of the parameter record)
theorem whtR26_valid : TaxKernel.Global.Wht.wf whtR26 = true := by decide

def corporate26 : Family := Family.withFamilyId (
  { name := "1200 Impôt sur les sociétés", covers := [.cit],
    run := fun _ g _ => if g.entity != .company then [] else citSecCharges26 g ++ whtR26.charges g.company }) ⟨"CgGlobal.corporate"⟩

def corporateNotes26 (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  ["art. 86 A by company.sector: 'microfinance', 'privateEducation' 25 %; 'mining' (also 'quarrying'), 'realEstate' 28 %; another sector or none given: 28 % (declared); the 33 % rate for foreign legal persons is not modelled (not a sector); art. 86 C minimum 1 % of the turnover taken as operating, financial and HAO income",
   "2026: gains of non-residents on shares of Congo companies (art. 107, holdings of 10 % or more) and the IRCM on resident individuals are not modelled"] ++
  citSec26.notes "Impôt sur les sociétés" g ++ citSec26.unknown "Impôt sur les sociétés" g

def coT (t p : Int) : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { turnover := t, profit := p } }
-- 28 % on 1 000 999 -> 1 000 000 x 28 % = 280 000 (2025: 300 000); minimum 1 % of 100 000 000 = 1 000 000 above it
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (citSecCharges26 (coT 10000000 1000999)).map (·.due) == [280000]
#guard (CgGlobal.citSecCharges (coT 10000000 1000999)).map (·.due) == [300000]
#guard (citSecCharges26 (coT 100000000 1000999)).map (·.due) == [1000000]
#guard (CgGlobal.citSecCharges (coT 100000000 1000999)).map (·.due) == [300000]
-- withholding: dividends 15 % both years; ordinary foreign-loan interest 15 % (2025: 20 %), services 20 % both
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard whtR26.amount { kind := .dividend, amount := 1000000 } == 150000
#guard CgGlobal.whtR.amount { kind := .dividend, amount := 1000000 } == 150000
#guard whtR26.amount { kind := .interest, amount := 1000000, toCompany := true } == 150000
#guard CgGlobal.whtR.amount { kind := .interest, amount := 1000000, toCompany := true } == 200000
#guard whtR26.amount { kind := .services, amount := 1000000 } == CgGlobal.whtR.amount { kind := .services, amount := 1000000 }

-- PwC Worldwide Tax Summaries, Republic of Congo, Corporate - Taxes on corporate income (last reviewed 07 Aug 2026):
-- "A CIT rate of 25% applies for microfinance companies and private schools organised as a company."; "A CIT rate of 28% applies for mining companies and real estate companies."
-- (Same rates as CGI tome 1 art. 86 A 3 a)-b) in Loi n° 42-2025 above.) Expected values: hand arithmetic.
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries Republic of Congo, 2026)
#guard citS0_26.sched == TaxKernel.Schedule.flat 2500
#guard citS1_26.sched == TaxKernel.Schedule.flat 2800

-- PwC Worldwide Tax Summaries, Republic of Congo, Corporate - Withholding taxes (last reviewed 07 Aug 2026): non-treaty services and royalties 20 %, dividends 15 %
-- ("subject to a 20% WHT ... works or services of any nature"; "Dividends distributed by a Congolese company are subject to a 15% WHT"). Interest: PwC 20 %
-- vs Loi n° 42-2025 15 % (official text above wins; not settled by PwC). Expected values: hand arithmetic.
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries Republic of Congo, 2026)
#guard whtR26.amount { kind := .services, amount := 5000000 } == 1000000
#guard whtR26.amount { kind := .royalty, amount := 5000000 } == 1000000
#guard whtR26.amount { kind := .dividend, amount := 5000000 } == 750000

end CgGlobal.Y2026
