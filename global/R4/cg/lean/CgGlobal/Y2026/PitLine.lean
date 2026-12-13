import CgGlobal.Model
import TaxKernel.WellFormed

/-! # Congo 2026: the impôt sur les traitements et salaires (ITS) of LF 2026 (builder B9)

Loi n° 42-2025 du 31.12.2025 portant loi de finances pour 2026 (JO édition spéciale n° 3-2026 of 5.1.2026, art. 47
point 1: transposition of CEMAC Directive 0119/25-UEAC-177-CM-42 of 9.1.2025; reviewer R8, research/src/cg/r8/
cg_its_2026_lf2026.txt) takes salaries and pensions out of the IRPP into the ITS, CGI tome 1 arts. 114-116 I:

* art. 115: gross pay, benefits and pensions (as the 1.x base);
* art. 116: "une déduction de 20% est appliquée au montant net calculé après déduction de la part salariale des
  cotisations sociales de retraite": the employee CNSS share (4,55 %, LF 2025 art. 9, kept by LF 2026 art. 5) is
  deducted; the CAMU health share (2,27 %) is no longer (it is not a pension contribution);
* art. 116 A: the net, rounded down to 1 000 F, divided by parts; tax = the per-part tax times the parts;
* art. 116 B: parts as in the 1.x (1 single, 2 married, + 0,5 per child, max 6,5); a separately assessed salaried
  spouse counts as married with the children on the husband (the 1.x art. 4 1° treatment);
* art. 116 G 1): per part "1 200 F CFA pour la fraction comprise entre 0 et 615 000 ; 10% ... 615 001 et 1500 000 ;
  15% ... 1 500 001 et 3500 000 ; 20% ... 3 500 001 et 5000 000 ; 30% ... 5 000 001 et suivant";
* the IRPP's 265 000 F threshold (art. 95 I) no longer applies to salaries; art. 116 G 2) sets a minimum annual tax
  of 1 200 F where gross pay is below the SMIG (SMIG not read: not applied; the scale already gives 1 200 a part on
  any positive net).
Applies to 2026 pay (art. 116 I 2). The 1.x functions (`CgTax.halfParts`, `pct`, rates) are reused; the 1.x model is
not edited. -/

namespace CgGlobal.Y2026.Pit
open TaxKernel

/-- art. 116 G 1) above the first slice (the first slice's flat 1 200 F is added in `perPart26`). -/
def sched26 : Schedule := Schedule.ofList [(0, 0), (615000, 1000), (1500000, 1500), (3500000, 2000), (5000000, 3000)]

-- provenance: property (well-formedness of the parameter record)
theorem sched26_valid : TaxKernel.Schedule.wf sched26 = true := by decide

def perPart26 (q : Int) : Int := if q ≤ 0 then 0 else 1200 + sched26.tax Rule.unitDown q

/-- arts. 116 A, 116 G: the ITS on a taxable amount `r` with `n2` half-parts (no threshold). -/
def its (n2 r : Int) : Int := quotient perPart26 n2 (toMultiple .down 1000 r)

/-- art. 116: 20 % off the pay net of the employee pension (CNSS) contribution; `social` keeps CNSS + CAMU. -/
def person26 (w pension : Int) : CgTax.Person :=
  let w := pos w
  let cnss := CgTax.pct CgTax.cnssRate w
  let camu := CgTax.pct CgTax.camuRate w
  let net := pos (w + pos pension - cnss)
  { social := cnss + camu, taxable := pos (net - CgTax.pct CgTax.deduction net) }

def out26 (c : HouseholdLine) : Out :=
  let kids := c.childrenUnder 21
  let ps := c.adults.map fun a => person26 a.wages a.pension
  let p1 := ps.headD { social := 0, taxable := 0 }
  let social := sumInts (ps.map (·.social))
  let wifeSeparate := c.married && c.adults.length = 2 &&
    (match c.adults[1]? with | some a => a.wages > 0 && a.selfEmployment = 0 | none => false)
  let tax :=
    if c.married && c.adults.length = 2 then
      if wifeSeparate then
        its (CgTax.halfParts true kids) p1.taxable + its (CgTax.halfParts true 0) (ps.getD 1 p1).taxable
      else its (CgTax.halfParts true kids) (sumInts (ps.map (·.taxable)))
    else
      sumInts ((ps.zip (List.range ps.length)).map fun (p, i) => its (CgTax.halfParts false (if i = 0 then kids else 0)) p.taxable)
  let unsup :=
    (if (c.adults.map (·.selfEmployment)).any (· ≠ 0) then ["self-employment not modelled"] else []) ++
    (if c.interest ≠ 0 || c.dividends ≠ 0 then ["capital income (IRCM 15 %) not modelled"] else []) ++
    (if c.rentalIncome ≠ 0 || c.capitalGains ≠ 0 then ["rental income and capital gains not modelled"] else [])
  Out.make c "CG" "XAF" tax (employeeSocial := social)
    (detail := [Out.d "taxableIncome" (sumInts (ps.map (·.taxable))), Out.d "wifeAssessedSeparately" (if wifeSeparate then 1 else 0),
      Out.dStr "note" "ITS 2026 (CGI tome 1 arts. 114-116 G, LF 2026 Loi 42-2025): pay less the employee CNSS pension share 4.55 %, less 20 % (art. 116), rounded to 1 000, family quotient (art. 116 B, max 6.5 parts), per part 1 200 F on 0-615 000 then 10/15/20/30 % (art. 116 G); no threshold; CNSS 4.55 % and CAMU 2.27 % employee contributions (LF 2026 art. 5: unchanged)"])
    (unsupported := unsup ++ ["the second adult of a married couple is taken as the wife (art. 116 B: separately assessed spouses as married, children on the husband)",
      "no CNSS ceiling applied (not in the finance law; the ceiling text was not reached)",
      "art. 116 G 2) minimum of 1 200 F where gross pay is below the SMIG: the SMIG was not read (not applied)",
      "taxe d'occupation des locaux (TOL) withheld with the ITS: not modelled"])

def k26 : Country :=
  { CgTax.country with
    year := "2026"
    compute := out26
    computeWith := fun _ c => out26 c }

/- Guards. Single, wages 3 000 000: CNSS 136 500, net 2 863 500, less 20 % = 2 290 800 -> 2 290 000; one part:
   1 200 + 10 % x 885 000 + 15 % x 790 000 = 208 200 (2025: 522 800). -/
def h3m : HouseholdLine := { id := "g", adults := [{ wages := 3000000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] h3m).incomeTax == 208200 ∧ (CgTax.country.computeWith [] h3m).incomeTax == 522800
#guard (k26.computeWith [] h3m).employeeSocial == (CgTax.country.computeWith [] h3m).employeeSocial
/- 300 000 single: 2026 net 286 350 less 20 % = 229 080 -> 229 000: 1 200; 2025 below 265 000 of taxable income: 0. -/
def h300 : HouseholdLine := { id := "l", adults := [{ wages := 300000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] h300).incomeTax == 1200 ∧ (CgTax.country.computeWith [] h300).incomeTax == 0
/- Married, one earner of 6 000 000, two children (3 parts): CNSS 273 000, net 5 727 000, less 20 % -> 4 581 000;
   quotient 1 527 000: 1 200 + 88 500 + 4 050 = 93 750 a part; x 3 = 281 250. -/
def hFam : HouseholdLine := { id := "f", married := true, adults := [{ wages := 6000000 }, { wages := 0 }], children := [{ age := 5 }, { age := 8 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hFam).incomeTax == 281250
#guard perPart26 0 == 0 ∧ perPart26 615000 == 1200 ∧ perPart26 1500000 == 89700 ∧ perPart26 5000001 == 689700
#guard its 2 0 == 0

end CgGlobal.Y2026.Pit
