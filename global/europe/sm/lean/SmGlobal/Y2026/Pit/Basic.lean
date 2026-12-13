import SmGlobal.Y2026.Pit.Params

-- Copied from the vendored 1.x `SmTax/Basic.lean` by y2026/tools/pit_copy.py (namespace SmTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# San Marino 2025: IGR on employment and pension income (Titolo II), 2025 wording

Per person (individual taxation): employment income less the employee's compulsory contributions (household input
`sm_employeeContributions`, whole euros, default 0: the contribution rates are in the social-security laws, which the
Global law record does not hold: unsupported) and the 7 % abatement (max 2 800 €); pensions less the art. 26
abatement; the C1 c. 3 deduction (9 000 € tapered from 9 000 to 40 000 €, ratio truncated to 4 decimals); the art. 14
spending deduction (input `sm_smacSpending`, default 0); the tariff; then the art. 16 credits, not below 0.
Children are minors (art. 16 c. 2 a); their 250 € credits go to one parent or 50/50 (art. 16 c. 5): the cheaper.
A spouse is dependent when his or her gross income does not exceed the annual social pension (art. 16 c. 3, Legge 15/1983 art. 45 c. 1: EUR 7,948.72 for 2025, EUR 8,187.14 for 2026).
-/

namespace SmTax26
open TaxKernel

def cents (x : Int) : Int := x * 100

/-- C1 c. 3 deduction for art. 24-26 income `y` (cents). -/
def c3Deduction (y : Int) : Int :=
  if y ≤ 0 then 0 else
  let ratio := (c3TopC - y) * 10000 / c3SpanC     -- four decimals, truncated
  if ratio ≥ 10000 then c3MaxC else if ratio ≤ 0 then 0 else c3MaxC * ratio / 10000

structure Person where
  empInc : Int
  taxable : Int
  gross : Int
  credits : Int
  tax : Int

def person (wageE pensionE contribE spendE : Int) (credits : Int) : Person :=
  let w := cents (pos wageE)
  let emp := if w ≤ 0 then 0 else pos (w - cents contribE - min empAbatementCapC (divR .halfUp (w * empAbatementRate) BP))
  let p := cents (pos pensionE)
  let pen := pos (p - divR .halfUp (pensionAbatement.ticks p) BP)
  let y := emp + pen
  let d3 := c3Deduction y
  let spend := min (cents (pos spendE)) (pos (spendingCapC - d3))
  let taxable := pos (y - d3 - spend)
  let gross := divR .halfUp (tariff.ticks taxable) BP
  let low := if y > 0 && y ≤ lowIncomeLimitC then lowIncomeCreditC else 0
  let cr := credits + low
  { empInc := y, taxable, gross, credits := cr, tax := pos (gross - cr) }

-- Y2026 (builder 2)
/-- Allegato E art. E3 Tabella 1 (Legge 141/2025), per band of reddito imponibile (upper bound, cents): "Quota detrazione
no SMaC", "Limite spese SMaC", "Percentuale quota detrazione SMaC su limite spese" (1/100 %), "Quota detrazione SMaC"
(cents): "0,00 8.360,00 752,40", "8.360,01 10.450,00 925,00 564,30 360,70 500,00/1.125,00 32,06%*", ..., "42.500,01
1.900,00 1.900,00 10.000,00 19,00%". Art.E3(2) requires the no-SMaCquota todecrease proportionally to16720; thefixedbandvalues are upperendpointchecks. DocumentedSMaC rate/capinterpolation is notyetverified against theofficialpoint-income calculator. -/
def e3Table : List (Int × Int × Int × Int × Int) :=
  [(836000, 75240, 0, 0, 0), (1045000, 56430, 112500, 3206, 36070), (1254000, 37620, 175000, 3565, 62380),
   (1463000, 18810, 237500, 3734, 88690), (1672000, 0, 300000, 3833, 115000), (2090000, 0, 425000, 3059, 130000),
   (2508000, 0, 550000, 2636, 145000), (2926000, 0, 675000, 2370, 160000), (3344000, 0, 800000, 2125, 170000),
   (3797000, 0, 925000, 1946, 180000), (4250000, 0, 1000000, 1900, 190000)]
/-- The art. 16 c. 8 bis credit on taxable art. 24-26 income `t` with documented SMaC spending `spendC` (cents). -/
def e3Credit (t spendC : Int) : Int :=
  let (_, l, p, m) := match e3Table.find? (fun r => t ≤ r.1) with
    | some (_, q, l, p, m) => (q, l, p, m)
    | none => (0, 1000000, 1900, 190000)
  -- Legge141/2025 AllegatoE art.E3(2): the undocumentedquota decreases
  -- proportionally from752.40EUR at8360EUR tozero at16720EUR.
  let noDoc := if t ≤ 836000 then 75240 else
    divR .halfUp (pos (1672000 - t) * 9) 100
  noDoc + min m (divR .halfUp (min (pos spendC) l * p) 10000)
/-- Periodo d'imposta 2026: no C1 c. 3 deduction, no art. 14 spending deduction, no art. 16 c. 9 credit; the art. 16
c. 8 bis credit (E3) instead; the tariff, the 7 % abatement and art. 26 as in 2025. -/
def person26 (wageE pensionE contribE spendE : Int) (credits : Int) : Person :=
  let w := cents (pos wageE)
  let emp := if w ≤ 0 then 0 else pos (w - cents contribE - min empAbatementCapC (divR .halfUp (w * empAbatementRate) BP))
  let p := cents (pos pensionE)
  let pen := pos (p - divR .halfUp (pensionAbatement.ticks p) BP)
  let y := emp + pen
  let taxable := y
  let gross := divR .halfUp (tariff.ticks taxable) BP
  let cr := credits + (if y > 0 then e3Credit taxable (cents (pos spendE)) else 0)
  { empInc := y, taxable, gross, credits := cr, tax := pos (gross - cr) }

def out (c : HouseholdLine) : Out :=
  let as := c.adults
  let n := as.length
  let kids : Int := c.childrenUnder 18
  let incomes := as.map fun a => a.wages + a.pension + a.selfEmployment
  -- Legge 166/2013 art. 16 c. 1 a), c. 3: spouse dependent if own gross income <= annual social pension
  -- (2025: 13 * EUR 611.44 = EUR 7,948.72; 2026: 13 * EUR 629.78 = EUR 8,187.14).
  let depLimitC := if c.year = 2026 then spouseDepLimit26C else spouseDepLimitC
  let spouseDep := fun (i : Nat) =>
    let own := incomes.getD i 0
    let other := incomes.getD (1 - i) 0
    c.married && n == 2 && cents other ≤ depLimitC && own > 0 &&
      (own > other || (own == other && i == 0))
  let dependants := fun (i : Nat) => kids + (if spouseDep i then 1 else 0)
  let up := fun (i : Nat) (x : Int) => if dependants i > 2 then x + divR .halfUp (x * familyUplift) BP else x
  let contrib := (c.int? "sm_employeeContributions").getD 0
  -- 2026 employee social contributions (ISS + FONDISS), deductible from employment income under
  -- Legge 166/2013 art. 15 c. 1 a) & art. 24 c. 4 and Legge 191/2011 art. 21:
  -- * Fondo Pensioni Obbligatorio (ISS): 6.90 % — Legge 29 novembre 2022 n. 157 art. 21 c. 1 a) & c. 4
  --   ("a carico del dipendente: 6,90%" from 1 Jan 2026); ISS Circolare Prot. n. 1376/UC/2026.
  -- * Cassa Ammortizzatori Sociali (ISS): 0.50 % — Legge 31 marzo 2010 n. 73 art. 9 c. 1 b)
  --   ("a carico di tutti i lavoratori dipendenti nella misura dello 0,5%"); ISS Circolare 1376/UC/2026.
  -- * FONDISS (previdenza complementare): 2.50 % — Legge 6 dicembre 2011 n. 191 arts. 3, 15, 21 and
  --   Legge 157/2022 art. 21 c. 3 & c. 4 ("a carico del dipendente: 2,50%" from 1 Jan 2026); workers who
  --   had turned 50 at entry into force on 22 Dec 2011 (age >= 65 in 2026) are exempt under L. 191/2011 art. 3.
  -- Total statutory OECD 2100 rate: 9.90 % (age < 65) or 7.40 % (age >= 65); the 0.40 % trade-union quota
  -- (Legge 59/2016 arts. 12 & 38 c. 2) is excluded from OECD 2100.
  let eeSocOn := c.year == 2026
  let contribFor := fun (a : Adult) (i : Nat) =>
    if i == 0 && (c.int? "sm_employeeContributions").isSome then contrib
    else if eeSocOn then
      let rate := if a.age < 65 then 990 else 740
      divR .halfUp (pos a.wages * rate) 10000
    else 0
  let eeSoc := if eeSocOn then sumInts ((as.zipIdx).map fun (a, i) => contribFor a i) else 0
  let spend := (c.int? "sm_smacSpending").getD 0
  -- child credits: share s = 0 equal halves, 1 all to the first adult, 2 all to the second
  let credFor := fun (s : Nat) (i : Nat) =>
    let kidC := if n == 2 then (if s == 0 then kids * childCreditC / 2 else if s == i + 1 then kids * childCreditC else 0)
      else kids * childCreditC
    up i (kidC + (if spouseDep i then spouseCreditC else 0))
  let options := [0, 1, 2].map fun s => (as.zipIdx).map fun (a, i) =>
    -- Y2026 (builder 2): the 2026 person
    (if c.year = 2026 then person26 else person) a.wages a.pension (contribFor a i) (if i == 0 then spend else 0) (credFor s i)
  let ps := options.foldl (fun b o => if sumInts (o.map (·.tax)) < sumInts (b.map (·.tax)) then o else b) (options.headD [])
  -- Legge 166/2013 art. 13 c. 1 a) and c. 2 a) as replaced by Legge 141/2025 art. 4 (from periodo d'imposta 2026,
  -- art. 54 c. 1): «redditi di lavoro autonomo e redditi d'impresa ... conseguiti da operatori economici» are taxed
  -- separately at «17 per cento»; art. 17 c. 1 bis: the tax on the person's other income is the progressive tariff
  -- «considerando le aliquote e gli scaglioni applicabili per effetto della somma di tali redditi al reddito
  -- d'impresa o di lavoro autonomo» (the other income is stacked on top of it).
  let taxC := if c.year = 2026 then
      sumInts ((as.zip ps).map fun (a, p) =>
        let s := cents (pos a.selfEmployment)
        if s == 0 then p.tax else
        let stacked := pos (divR .halfUp (tariff.ticks (p.taxable + s)) BP - divR .halfUp (tariff.ticks s) BP)
        pos (max p.gross stacked - p.credits) + divR .halfUp (s * 17) 100)
    else sumInts (ps.map (·.tax))
  let unsup :=
    (if (c.int? "sm_employeeContributions").isNone && !eeSocOn && as.any (·.wages > 0) then
      ["employee social-security contributions (ISS/FONDISS): the rates are not in the Global law record; not computed and not deducted (input sm_employeeContributions)"] else []) ++
    (if (c.int? "sm_smacSpending").isNone then ["assumption: no in-territory electronic (SMaC) spending; the art. 14 c. 1 a) deduction is 0 (input sm_smacSpending)"] else []) ++
    (if c.interest != 0 || c.dividends != 0 then [if c.year = 2026 then "dividends: read as profits distributed by resident companies, 5 % final withholding (art. 103 c. 6), counted in the income tax; interest: final withholding (art. 103) not modelled" else "interest/dividends: final withholding (arts. 102-104, 2025 wording) not modelled"] else []) ++
    (if c.capitalGains != 0 then ["capitalGains: separate taxation art. 13 c) not modelled"] else []) ++
    (if c.rentalIncome != 0 then ["rentalIncome: not modelled"] else []) ++
    (if as.any (·.selfEmployment != 0) then [if c.year = 2026 then "selfEmployment: taken as the net income of an economic operator after deductible charges and compulsory contributions, taxed separately at 17 % (art. 13 c. 1 a), c. 2 a), Legge 141/2025); the person's other income stacked on it (art. 17 c. 1 bis)" else "selfEmployment: separate taxation (art. 13) not modelled"] else []) ++
    -- Y2026 (builder 2): the 2026 wording
    (if c.year = 2026 then ["periodo d'imposta 2026 (Legge 141/2025): no C1 c. 3 deduction, art. 14 spending deduction or art. 16 c. 9 credit; "
      ++ "art.16c.8bis credit byAllegatoE art.E3(2): proportionalno-SMaCquota, Legge141/2025art54 appliesfrom2026; documentedSMaCpart usesexistingtablebandrates/caps pendingofficialpoint-incomeverification,2026unverified; inputsm_smacSpending, "
      ++ "the 'art. 14 c. 1 a)' note above reads art. 16 c. 8 bis); art. 16 c. 7 bis credits (dental 18 %, rent 15 %) not modelled"] else [])
  -- Legge 166/2013 art. 103 c. 6: «Gli utili distribuiti e corrisposti a persone fisiche dalle società di capitali
  -- residenti sono assoggettati a ritenuta alla fonte del 5% a titolo d'imposta» (not amended by Legge 141/2025);
  -- the household's `dividends` are read as such profits. Foreign dividends (art. 13 c. 1 g): 3 % on option) are not separated.
  let divTaxC := if c.year = 2026 then divR .halfUp (cents (pos c.dividends) * 5) 100 else 0
  Out.make c "SM" "EUR" (divR .halfUp (taxC + divTaxC) 100)
    (employeeSocial := eeSoc)
    (detail := [Out.d "taxableIncome" (divR .halfUp (sumInts (ps.map (·.taxable))) 100),
                Out.d "taxBeforeCredits" (divR .halfUp (sumInts (ps.map (·.gross))) 100),
                Out.d "credits" (divR .halfUp (sumInts (ps.map (·.credits))) 100),
                Out.dStr "note" "IGR 2025 wording (art. 148 c. 8): Allegato C tariff 9-35 %, 7 % abatement (max 2 800), C1 c. 3 deduction 9 000 tapered to 40 000, art. 16 credits"])
    (unsupported := unsup)

def country : Country :=
  { code := "SM", name := "San Marino (imposta generale sui redditi, 2025 wording)", currency := "EUR", year := "2025",
    compute := out }

end SmTax26
