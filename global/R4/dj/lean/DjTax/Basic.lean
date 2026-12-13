import TaxKernel.World
import TaxKernel.WellFormed

/-!
# Djibouti: impôt sur les traitements et salaires (ITS) and employee CNSS, tax years 2025 and 2026

Official sources (Journal officiel de la République de Djibouti, journalofficiel.dj):
* Code général des impôts, Loi n° 42/AN/08/6ème L (JO spécial n° 3 du 22/04/2009; held copy
  `exchange/law/DJ/dj_cgi_2008.html`, SHA-256 `8f4eed1f1c53eb40`):
  - Art. 1: "Il est établi un impôt sur les traitements, indemnités, émoluments, salaires, pensions et rentes viagères."
  - Art. 3: "Sont passibles de l'impôt prévu à l'article 1er : 1) toute personne percevant des revenus salariaux en
    Djibouti ... 2) toute personne percevant des pensions ou rentes viagères."
  - Art. 5(2): exempts alimony and disability/war pensions; ordinary retirement pensions are taxable under arts. 1 & 3(2).
  - Art. 6: "Sont déductibles de la rémunération mensuelle imposable, les retenues mensuelles à caractères obligatoires
    suivantes : - les retenues pour constitution de droits à pensions ; - les retenues de la Caisse Nationale de Sécurité
    Sociale."
  - Art. 9: "L'impôt est dû chaque mois par tous les contribuables visés à l'article 3 et percevant une rémunération
    mensuelle imposable."
  - Art. 14: "Pour le calcul de l'impôt toute fraction de revenu inférieur à 5.000 FD est négligée."
* Loi de finances n° 111/AN/20/8ème L (budget initial 2021) art. 6: prior art. 15 wording with 50,000 FD threshold
  (retained only behind optional input flag `itsThreshold50000: true`).
* Loi de finances n° 142/AN/21/8ème L (budget initial 2022, JO du 31/12/2021; held copy `exchange/law/DJ/dj_lf2022.html`,
  SHA-256 `a03bd86d1fb81cf2`) art. 7 rewriting CGI art. 15: monthly brackets 0-30,000 (2 %), 30,000-50,000 (12 %),
  50,001-150,000 (15 %), 150,001-300,000 (22 %), 300,001-600,000 (25 %), 600,001-1,000,000 (30 %), 1,000,001-2,000,000
  (35 %), above 2,000,001 (45 %). Unchanged through LFR 2025 (Loi 189/AN/25) and LF 2026 (Loi 203/AN/25, JO du
  31/12/2025; held copy `exchange/law/DJ/dj_lf2026.html`).
* Arrêté n° 2015-605/PR/MTRA art. 1 (JO n° 19 du 15/10/2015; held copy `exchange/law/DJ/dj_cnss605_adj16.html`, SHA-256
  `4d961efcb586f1d8`): "Les rémunérations mensuelles entrant en compte pour la détermination de l'assiette des
  cotisations dues à la Caisse Nationale de Sécurité Sociale, sont déplafonnées en ce qui concerne les régimes de
  retraites. Elles sont plafonnées à 400.000 FDJ pour les autres régimes." (400,000 FDJ/month = 4,800,000 FDJ/year.)
* Décret n° 2020-208/PR/MTRA art. 4 (JO n° 15 du 13/08/2020; held copy `exchange/law/DJ/dj_cnss208_adj16.html`, SHA-256
  `2697294c5e7c38dc`): Régime Général employee rates = retraite 4 % (uncapped) + assurance maladie obligatoire (soins)
  2 % (capped at 400,000 FDJ/month = 4,800,000 FDJ/year). Unchanged in 2025 and 2026.
-/

namespace DjTax
open TaxKernel

/-- CGI art. 15 (LF 2022 art. 7), monthly. -/
def sched : Schedule := Schedule.ofList
  [(0, 200), (30000, 1200), (50000, 1500), (150000, 2200), (300000, 2500), (600000, 3000), (1000000, 3500), (2000000, 4500)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide
def threshold2021 : Int := 50000

/-- CNSS salarié Régime Général (Arrêté 2015-605 art. 1; Décret 2020-208 art. 4):
    4 % retraite (uncapped) + 2 % assurance maladie soins (capped at 400,000 FDJ/month = 4,800,000 FDJ/year). -/
def cnssRetraiteBp : Int := 400
def cnssSoinsBp : Int := 200
def cnssCapMonth : Int := 400000
def cnssCapYear : Int := 12 * cnssCapMonth
def cnssWorker (w : Int) : Int :=
  let pw := pos w
  divR .down (pw * cnssRetraiteBp + min pw cnssCapYear * cnssSoinsBp) 10000
/- Combined Régime Général below cap: 5,5 + 8,2 + 8 = 21,7 %; retraite 8 = 4 + 4. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard 550 + 820 + 800 = 2170 ∧ 2 * cnssRetraiteBp = 800 ∧ cnssWorker 1200000 = 72000

/-- model review, 2 Dec 2026. Loi n° 109/AN/15/7ème L art. 1 (held copy `exchange/law/DJ/dj_amu109_adj16.html`), amending
Loi n° 24/AN/14/7ème L (assurance maladie universelle): "Les retraités et les bénéficiaires des pensions de survivants
ayant une pension supérieure à 150 000 fdj par trimestre verseront à l'organisme gestionnaire, une contribution à l'AMU
de 3% du montant de leur pension par voie de retenue sur les pensions ; Les retraités ayant une pension inférieure à
150.000 Fdj par trimestre sont pris en charge gratuitement". The pension is read as paid evenly (a quarter is a fourth
of the year). The retention is a mandatory retention of the CNSS, deductible from the taxable pension (CGI art. 6). -/
def amuPensionBp : Int := 300
def amuQuarterFloor : Int := 150000
def amuPension (p : Int) : Int :=
  let pp := pos p
  if pp > 4 * amuQuarterFloor then divR .down (pp * amuPensionBp) 10000 else 0
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard amuPension 600000 = 0 ∧ amuPension 8915625 = 267468 ∧ amuPension 928125 = 27843

/-- CGI arts. 14-15: monthly taxable remuneration truncated down to a multiple of 5,000 FDJ before applying `sched`. -/
def itsMonth (thr : Bool) (m : Int) : Int :=
  if m ≤ 0 then 0
  else if thr && m ≤ threshold2021 then 0
  else
    let mTrunc := (m / 5000) * 5000
    if mTrunc ≤ 0 then 0 else sched.tax Rule.unitHalfUp mTrunc

def out (c : HouseholdLine) : Out :=
  let thr := (c.bool? "itsThreshold50000").getD false
  let socIn := (c.int? "cnssEmployee").getD 0
  let w5 := (c.bool? "w5Contrib").getD true
  let useStat := w5 && socIn == 0
  let soc := if useStat then sumInts (c.adults.map fun a => cnssWorker a.wages) else socIn
  let tax := sumInts (c.adults.map fun a =>
    let aSoc := if useStat then cnssWorker a.wages else if w5 && c.adults.length == 1 then pos socIn else 0
    let netWage := pos (pos a.wages - aSoc)
    let netTaxable := netWage + pos (pos a.pension - amuPension a.pension)
    perPeriod 12 (itsMonth thr) netTaxable)
  let unsup :=
    -- model review, 2 Dec 2026 (BL-DJ-01, BL-DJ-02): business profits (IBP 25 %), dividends (IRVM 5 %, 2026) and rents
    -- (contribution foncière) are charged by families of DjGlobal/Property.lean; the notes now name only what is left.
    (if (c.adults.map (·.selfEmployment)).any (· < 0) then ["impôt minimum forfaitaire on a loss-making business (CGI art. 57-62) not modelled: needs the turnover"] else []) ++
    (if c.interest ≠ 0 || c.capitalGains ≠ 0 then ["interest and gains on securities (CGI art. 63-68) not modelled"] else [])
  Out.make c "DJ" "DJF" tax (employeeSocial := soc + sumInts (c.adults.map fun a => amuPension a.pension))
    (detail := [Out.d "its" tax, Out.d "threshold2021Reading" (if thr then 1 else 0),
      Out.dStr "note" "ITS monthly on wages net of mandatory CNSS employee contribution and on pensions, truncated down to 5,000 FDJ/month (CGI arts. 1, 3, 5(2), 6, 9, 14, 15; LF 2022 art. 7; Arrêté 2015-605 art. 1; Décret 2020-208 art. 4)"])
    (unsupported := unsup ++ ["remuneration and pensions paid evenly over 12 months (ITS is monthly, CGI art. 9)"])

def country : Country := { code := "DJ", name := "Djibouti (ITS)", currency := "DJF", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

/- Hand-computed: 200 000 FD a month: 600 + 2 400 + 15 000 + 11 000 = 29 000. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard itsMonth false 200000 = 29000
/- The 2021 sentence would make 50 000 a month tax-free and 50 001 pay 3 000: a 3 000 FD notch. -/
#guard itsMonth true 50000 = 0 ∧ itsMonth true 50001 = 3000 ∧ itsMonth false 50000 = 3000

/- No annual reconciliation (the tax is on each month's pay, CGI art. 15): 2 400 000 FD paid evenly costs 12 x 29 000
   = 348 000; paid in one month it costs 776 000. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard 12 * itsMonth false 200000 = 348000 ∧ itsMonth false 2400000 = 776000

/- Wrong-number pin (O9B, 13 Dec 2026). CGI art. 9 (held law/dj_cgi_2008.txt offset 5778): «L'impôt sur les traitements et
   salaires est établi mensuellement»; wages 2,400,000 a year, CNSS employee 4 % + 2 % = 144,000; net 2,256,000 / 12 =
   188,000 a month -> art. 14 truncation to 185,000; LF 2022 art. 7 scale: 30,000 × 2 % + 20,000 × 12 % + 100,000 × 15 % +
   35,000 × 22 % = 600 + 2,400 + 15,000 + 7,700 = 25,700; × 12 = 308,400. -/
-- provenance: statute (CGI art. 9, 14, 15; Arrêté 2015-605; Décret 2020-208; hand arithmetic above)
#guard (out { id := "t", adults := [{ wages := 2400000 }] }).incomeTax == 308400

/- Wrong-number pin (O9B, 13 Dec 2026). CGI art. 15 (LF 2022 art. 7) monthly scale at 2,345,010 FDJ (non-round so that
   every band edge moves the result): 30,000 × 2 % + 20,000 × 12 % + 100,000 × 15 % + 150,000 × 22 % + 300,000 × 25 % +
   400,000 × 30 % + 1,000,000 × 35 % + 345,010 × 45 % = 600 + 2,400 + 15,000 + 33,000 + 75,000 + 120,000 + 350,000 +
   155,254.5 = 751,254.5 -> rounded half up 751,255. -/
-- provenance: statute (CGI art. 15 as rewritten by LF 2022 art. 7; hand arithmetic above)
#guard DjTax.sched.tax Rule.unitHalfUp 2345010 == 751255

end DjTax
