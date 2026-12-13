import AtGlobal.Y2026.Pit.Social

-- Copied from the vendored 1.x `AtTax/Tax.lean` by y2026/tools/pit_copy.py (namespace AtTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Austria 2025: one taxpayer's income tax (cents)

Austria taxes individuals (no joint return); the household enters only through the Absetzbeträge (AVAB, erhöhter
PAB, Familienbonus Plus allocation, Kindermehrbetrag) chosen in `Household.lean`.

Order of the computation (EStG 1988):
1. Einkünfte aus nichtselbständiger Arbeit: laufende Bezüge minus SV (§ 16 Abs. 1 Z 3 lit. a, Z 4, Z 5) minus the
   Werbungskostenpauschale (§ 16 Abs. 3, not for pensions, never into a loss); pensions minus their KV.
   Sonstige Bezüge within the Jahressechstel are "außer Ansatz" (§ 41 Abs. 4, § 67 Abs. 9) and taxed apart.
2. Self-employment: profit minus GSVG contributions (§ 4 Abs. 4 Z 1) minus the Grundfreibetrag (§ 10).
3. Veranlagungsfreibetrag (§ 39 Abs. 5) on the other (not lohnsteuerpflichtige) income of a wage earner.
4. Spenden (§ 18 Abs. 1 Z 7, at most 10 %). Einkommen (§ 2 Abs. 2). Tariff (§ 33 Abs. 1).
5. Familienbonus Plus, at most the tariff tax (§ 33 Abs. 2 Z 1); then the Absetzbeträge of Abs. 4-6 (§ 33 Abs. 2
   Z 2); a negative result is refunded only up to AVAB/AEAB + SV-Rückerstattung (§ 33 Abs. 8).
6. Kindermehrbetrag (§ 33 Abs. 7); tax on the sonstige Bezüge (§ 67 Abs. 1, § 41 Abs. 4); special-rate capital
   income (§ 27a), with the Regelbesteuerungsoption (§ 27a Abs. 5) only on application.
-/

namespace AtTax26
open TaxKernel

/-- One taxpayer's income (cents). Wages are paid in `payments` equal instalments of `wagePay` (12 laufende + the
rest as sonstige Bezüge); a pension in 14 instalments of `pensionPay`. -/
structure PersonIn where
  /-- Attained age for full-year contributions; zero means not supplied. -/
  age : Nat := 0
  /-- Wiener Wohnbauförderungsbeitragstarif 2018 § 1(1), from 1 January 2026. -/
  viennaWbf : Bool := false
  wagePay : Int := 0
  payments : Int := 14
  /-- AlVG Art. I § 1(2)(e): confirmed full-year age-63 exemption. -/
  avAge63FullYear : Bool := false
  /-- AlVG Art. I § 1 Abs. 2 lit. e: confirmed 63rd-birthday month, otherwise zero. -/
  avAge63BirthdayMonth : Int := 0
  /-- AMPFG § 2 Abs. 2: dated special payments in the confirmed age-63 case. -/
  avAge63SpecialMonth1 : Int := 0
  avAge63SpecialMonth2 : Int := 0
  /-- ASVG § 51 Abs. 7: each of the 12 regular months qualifies for deferred pension increase. -/
  deferredPensionYear : Bool := false
  /-- GSVG §§ 35a, 35b: confirmed full-year ASVG wages, including special payments, in cents. -/
  combinedAnnualWages : Option Int := none
  pensionPay : Int := 0
  self : Int := 0
  /-- Net agricultural profit; BSVG contributions are not inferred (BSVG § 2). -/
  farm : Int := 0
  rental : Int := 0
  interest : Int := 0
  other27 : Int := 0
  charitable : Int := 0
  /-- reproduce the BMF calculator's 6 % on the April pension Sonderzahlung (FINDINGS) -/
  aprilAt6 : Bool := false
  /-- switches for the loophole catalogue (what a relief is worth): no Gewinnfreibetrag, no Veranlagungsfreibetrag,
  no Regelbesteuerungsoption -/
  noGfb : Bool := false
  noVfb : Bool := false
  noRegel : Bool := false
  /-- gfr1b (2026-11-30): EStG § 102 Abs. 3, the amount added to the Einkommen of an assessed beschränkt
  Steuerpflichtiger (cents; 0 otherwise; `AtTax26.nrAddOf`). -/
  nrAdd : Int := 0
  /-- tax year (2022-2025; `Params.ypOf`) -/
  year : Nat := 2025
  deriving Repr, Inhabited

/-- Everything before the Absetzbeträge (cents). -/
structure Base where
  wageL : Int
  wageSZ : Int
  sv : EmpSV
  svSZ : EmpSV
  penL : Int
  penSZ : Int
  kvPenL : Int
  kvPenSZ : Int
  gsvgC : Int
  nsa : Int
  selfE : Int
  vfbUsed : Int
  einkuenfte : Int
  spenden : Int
  einkommen : Int
  szIn : Int
  szB : Int
  szExcess : Int
  capital : Int
  deriving Repr, Inhabited

/-- § 39 Abs. 5: Veranlagungsfreibetrag on other income `x` ("bis zu 730 Euro … vermindert sich um jenen Betrag, um
den die anderen Einkünfte 730 Euro übersteigen"). -/
def vfbAmount (x : Int) : Int := pos (min x vfb - pos (x - vfb))

/-- § 10 Abs. 1 Z 3: Grundfreibetrag, 15 % of the first 33 000 € of profit. -/
def grundfreibetrag (gewinn : Int) (y : YP := yp2025) : Int := r2 (gfbRate * clamp 0 y.gfbBase gewinn)

/-- Steps 1-4. `regel`: the Regelbesteuerungsoption (§ 27a Abs. 5) puts all special-rate capital income into the
Einkommen. -/
def base (p : PersonIn) (regel : Bool) : Base :=
  let y := ypOf p.year
  let k := max 0 (p.payments - 12)
  let wageL := 12 * p.wagePay
  let wageSZ := k * p.wagePay
  -- AlVG Art. I § 1 Abs. 2 lit. e; AMPFG § 10 Abs. 46 and § 2 Abs. 8: full-year age 64+.
  let avExempt := p.year >= 2022 && p.year <= 2026 &&
    (p.age >= 64 || ((p.year == 2025 || p.year == 2026) && p.age == 63 && p.avAge63FullYear))
  -- ASVG § 51 Abs. 3 Z 2, Abs. 7: half the employee PV part is funded by pension insurance.
  -- ASVG § 54 Abs. 1, 3: explicitly confirmed equal special payments share the PV allocation.
  -- ASVG §§ 45 and 54: regular and special-payment bases have separate ceilings.
  let housingRate := if p.viennaWbf && p.year == 2026 then viennaWbfRate else wbfRate
  let sv0 := svMonth p.wagePay y avExempt housingRate
  let defer := p.deferredPensionYear && 12 ≤ p.payments && p.payments ≤ 14 && p.year >= 2025 && p.year <= 2026 &&
    y.geringfuegig < p.wagePay -- ASVG § 5 Abs. 2, § 51 Abs. 7
  let svMonth1 := if defer then
      let cut := divR .halfUp (pvRate * min p.wagePay y.hbglMonth) (2 * BP)
      { sv0 with pv := sv0.pv - cut, tot := sv0.tot - cut }
    else sv0
  -- AlVG Art. I § 1 Abs. 2 lit. e: exemption begins after the birthday month.
  let partialAv := (p.year == 2025 || p.year == 2026) && p.age == 63 && 12 <= p.payments && p.payments <= 14 &&
    1 <= p.avAge63BirthdayMonth && p.avAge63BirthdayMonth <= 12 && !p.avAge63FullYear && !defer
  let sv := if partialAv then
      (svMonth1.scale p.avAge63BirthdayMonth).add ((svMonth p.wagePay y true housingRate).scale (12 - p.avAge63BirthdayMonth))
    else svMonth1.scale 12
  -- AMPFG § 2 Abs. 2; ASVG § 54 Abs. 1: special payments have their own annual ceiling.
  let svSZ0 := if partialAv && k > 0 && p.wagePay > y.geringfuegig then
      let first := min p.wagePay y.szCeiling
      let second := min p.wagePay (max 0 (y.szCeiling - first))
      let one := szOne p.wagePay first y (p.avAge63SpecialMonth1 > p.avAge63BirthdayMonth)
      let two := if k >= 2 then szOne p.wagePay second y (p.avAge63SpecialMonth2 > p.avAge63BirthdayMonth) else {}
      one.add two
    else svSonder p.wagePay k y avExempt
  let svSZ := if defer then
      -- § 54: each special payment uses the remaining annual special-payment ceiling.
      let first := if k ≥ 1 then min p.wagePay y.szCeiling else 0
      let second := if k ≥ 2 then min p.wagePay (max 0 (y.szCeiling - first)) else 0
      let cut := divR .halfUp (pvRate * first) (2 * BP) + divR .halfUp (pvRate * second) (2 * BP)
      { svSZ0 with pv := svSZ0.pv - cut, tot := svSZ0.tot - cut }
    else svSZ0
  let penL := 12 * p.pensionPay
  let penSZ := 2 * p.pensionPay
  let (kvPenL, kvPenSZ) := if p.pensionPay > 0 then kvPension p.pensionPay p.aprilAt6 y else (0, 0)
  -- § 16 Abs. 3: the Pauschale, never into a loss; § 16 Abs. 1 Z 3 lit. a, 4, 5: SV is deducted on top
  let wN := wageL - sv.total
  let wkp := if wageL > 0 then min wkPauschale (pos wN) else 0
  let nsa := (wN - wkp) + (penL - kvPenL)
  -- § 67 Abs. 1-2, 12; § 41 Abs. 4: sonstige Bezüge within the sixth (with 12-14 instalments always within it)
  let szIn := wageSZ + penSZ
  let szB0 := szIn - svSZ.total - kvPenSZ
  let szExcess := pos (szB0 - szFixedMax)
  let szB := szB0 - szExcess
  let gsvgC := match p.combinedAnnualWages with
    | some wages =>
      -- GSVG §§ 25–27, 35a, 35b, 48: charge only the trade base within the unused annual maximum.
      let tradeBase := min (pos p.self) (pos (12 * y.gsvgMaxMonth - wages))
      r2 (gsvgKv * tradeBase) + r2 (gsvgPv * tradeBase) + 12 * y.gsvgUvMonth -- ASVG § 74(1) Z 1
    | none => gsvg p.self y
  -- EStG §§ 10, 21, 39; BSVG § 2: farm profit is not GSVG self-employment.
  let selfProfit := p.self - gsvgC
  let gewinn := selfProfit + p.farm
  let allowanceBase := pos selfProfit + pos p.farm
  -- EStG § 4 Abs. 4 Z 1 lit. a: a compulsory accident contribution remains a business expense.
  let selfE := if p.self = 0 ∧ p.farm = 0 ∧ gsvgC = 0 then 0 else gewinn - (if p.noGfb then 0 else grundfreibetrag allowanceBase y)
  -- EStG § 27 Abs. 8 Z 4: a loss from capital assets is not set against other kinds of income; Z 1: nor against
  -- bank interest. Each special-rate amount enters at not less than zero.
  let capital := pos p.interest + pos p.other27
  let other := selfE + p.rental
  -- gfr1b: § 102 Abs. 2 Z 3 ("Die §§ 34, 35, 38, 41 und 105 sind nicht anwendbar"): no § 41 Abs. 3 Freibetrag
  -- when a beschränkt Steuerpflichtiger is assessed (`nrAdd` > 0).
  let vfbUsed := if wageL + penL > 0 ∧ other > 0 ∧ ¬ p.noVfb ∧ p.nrAdd = 0 then vfbAmount other else 0
  let einkuenfte := nsa + szExcess + selfE + p.rental + (if regel then capital else 0)
  let gde := einkuenfte - vfbUsed
  let spenden := min (pos p.charitable) (r2 (spendenCap * pos gde))
  { wageL, wageSZ, sv, svSZ, penL, penSZ, kvPenL, kvPenSZ, gsvgC, nsa, selfE, vfbUsed, einkuenfte, spenden,
    einkommen := gde - spenden, szIn, szB, szExcess, capital }

-- AlVG Art. I § 1 Abs. 2 lit. e: age 63 is not a full-year exemption.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (base { wagePay := 300000, year := 2026, age := 63 } false).sv.av > 0
#guard (base { wagePay := 300000, year := 2026, age := 64 } false).sv.av == 0
#guard (base { wagePay := 300000, year := 2026, age := 64 } false).svSZ.av == 0

/-- § 33 Abs. 1: the tariff tax on the Einkommen (cents, commercial rounding of the cent). -/
def tariffTax (e : Int) (y : YP := yp2025) : Int := r2 (y.tariff.ticks e)

/-- § 41 Abs. 4: "neu zu berechnen, wenn diese sonstigen Bezüge 2 615 Euro übersteigen. Die Bemessungsgrundlage sind
die sonstigen Bezüge ... abzüglich der darauf entfallenden Beiträge" (2026 text). Which amount the Freigrenze is
tested on (readings.json AT-2):
* `gross` (default): "diese sonstigen Bezüge", the gross amount; the next sentence defines the Bemessungsgrundlage
  for the tax only;
* `base`: the Bemessungsgrundlage after their SV contributions.
They differ only when the gross Bezüge exceed the Freigrenze and the Bemessungsgrundlage does not. No BMF statement
on the point was checked: open. -/
inductive SzReading where
  | gross
  | base
  deriving Repr, DecidableEq

/-- The amount the § 41 Abs. 4 Freigrenze is tested on under reading `r`. -/
def szTest (r : SzReading) (szIn b : Int) : Int :=
  match r with
  | .gross => szIn
  | .base => b

/-- § 67 Abs. 1 and § 41 Abs. 4: tax on the sonstige Bezüge within the Jahressechstel. `szIn` = those Bezüge
(gross), `b` = Bemessungsgrundlage (after their SV, § 67 Abs. 12). Freigrenze tested on the gross Bezüge ("wenn diese
sonstigen Bezüge 2 570 Euro übersteigen"; the next sentence defines the Bemessungsgrundlage separately). `r`: see `SzReading`. -/
def szTax (szIn b : Int) (y : YP := yp2025) (r : SzReading := .gross) : Int :=
  if szTest r szIn b ≤ y.szFreigrenze then 0
  else if szIn ≤ szGlideMaxSixth then
    min (r2 (szRate * pos (b - szFreibetrag))) (r2 (szGlideRate * pos (b - y.szGlideStart)))
  else r2 (szSchedule.ticks b)

/-- § 67 Abs. 1 as withheld (no § 41 Abs. 4 recomputation): 6 % above 620 € once the Freigrenze is passed. -/
def szTaxWh (szIn b : Int) (y : YP := yp2025) : Int :=
  if szIn ≤ y.szFreigrenze then 0 else r2 (szSchedule.ticks b)

/-- What the household assigns to this taxpayer. -/
structure Claims where
  /-- Familienbonus Plus applied for (cents a year) -/
  fbp : Int := 0
  /-- Alleinverdiener- or Alleinerzieherabsetzbetrag (cents) -/
  avab : Int := 0
  /-- EStG § 33 Abs. 4 Z 3: claimed non-refundable maintenance credit (cents). -/
  maintenance : Int := 0
  /-- erhöhter Pensionistenabsetzbetrag -/
  pabHigh : Bool := false
  /-- Kindermehrbetrag paid to this taxpayer (computed by the household, § 33 Abs. 7) -/
  kmb : Int := 0
  /-- withholding mode (Lohnsteuer as the BMF calculator computes it): no Zuschlag (§ 33 Abs. 5 Z 3 is granted only in
  the Veranlagung), no refunds of § 33 Abs. 8, no Kindermehrbetrag, § 67 Abs. 1 without the § 41 Abs. 4 cap, no § 39
  Abs. 3 rounding -/
  wh : Bool := false
  deriving Repr, Inhabited

structure PTax where
  t1 : Int
  fbpUsed : Int
  vabC : Int
  pabC : Int
  /-- 2022 Teuerungsabsetzbetrag (§ 124b Z 407) -/
  tab : Int := 0
  avab : Int
  /-- EStG § 33 Abs. 4 Z 3: maintenance credit actually applied (cents). -/
  maintenance : Int := 0
  t2 : Int
  refundCap : Int
  afterCredits : Int
  sz : Int
  kmb : Int
  kest : Int
  /-- income tax of this taxpayer, cents (assessed part rounded per § 39 Abs. 3 later) -/
  total : Int
  deriving Repr, Inhabited

/-- Steps 5-6 for a computed `Base`. -/
def taxOf (b : Base) (cl : Claims) (regel : Bool) (p : PersonIn) : PTax :=
  let y := ypOf p.year
  -- gfr1b: § 102 Abs. 3: "Die Einkommensteuer ist bei beschränkt Steuerpflichtigen gemäß § 33 Abs. 1 mit der
  -- Maßgabe zu berechnen, dass dem Einkommen ein Betrag von 10 888 Euro hinzuzurechnen ist" (2026: 11 077 EUR).
  let t1 := tariffTax (b.einkommen + p.nrAdd) y
  let fbpUsed := min (pos cl.fbp) (pos t1)
  -- § 33 Abs. 5: Verkehrsabsetzbetrag "bei Einkünften aus einem bestehenden Dienstverhältnis" + Zuschlag (Z 3)
  let vabC := if b.wageL > 0 then y.vab + (if cl.wh then 0 else y.zuschlag.amount b.einkommen) else 0
  -- § 33 Abs. 6: Pensionistenabsetzbetrag if Abs. 5 does not apply; taper on the "zu versteuernden laufenden
  -- Pensionseinkünften"
  let penN := b.penL - b.kvPenL
  let pabC := if b.wageL = 0 ∧ b.penL > 0 then (if cl.pabHigh then y.pabHigh.amount penN else y.pab.amount penN) else 0
  -- § 124b Z 407 lit. a (2022): Teuerungsabsetzbetrag "bei Anspruch auf den Verkehrsabsetzbetrag", in the
  -- Veranlagung. Lit. b (pensioners) is 0 for every statutory pensioner: excluded after the § 772a ASVG Einmalzahlung
  -- (Gesamtpensionseinkommen up to 2 250 EUR a month), and nil from 25 500 EUR of laufende Pensionseinkünfte
  -- (12 x 2 250 = 27 000 EUR); `refs/at/asvg_2022-09-01.txt` § 772a Abs. 1, `estg_2022-12-31.txt` § 124b Z 407.
  let tabC := if b.wageL > 0 ∧ ¬ cl.wh then y.tabWage.amount b.einkommen else 0
  let t2 := t1 - fbpUsed - cl.avab - vabC - pabC - tabC
  -- § 33 Abs. 4 Z 3 and Abs. 8: apply only when fully covered by ordinary tax.
  let maintenance := if !cl.wh && 0 < cl.maintenance && cl.maintenance ≤ t2 then cl.maintenance else 0
  let t2 := t2 - maintenance
  -- § 33 Abs. 8 Z 1-3, 5: refunds
  let svr :=
    if b.wageL > 0 then
      min (r2 (y.svrRate * (b.sv.total + b.svSZ.total))) (y.svrMax + (if b.einkommen < y.zuschlagEnd then y.svBonus else 0))
    else if b.penL > 0 then min (r2 (y.svrPenRate * b.kvPenL)) y.svrPenMax else 0
  let refundCap := cl.avab + svr
  let afterCredits := if cl.wh then max t2 0 else max t2 (-refundCap)
  let sz := if cl.wh then szTaxWh b.szIn b.szB y else szTax b.szIn b.szB y
  let kest := if regel then 0 else r2 (kestBank * pos p.interest) + r2 (kestOther * pos p.other27) -- § 27 Abs. 8 Z 1, Z 4: no negative special-rate tax
  { t1, fbpUsed, vabC, pabC, tab := tabC, avab := cl.avab, maintenance, t2, refundCap, afterCredits, sz, kmb := cl.kmb, kest,
    total := if cl.wh then afterCredits + sz + kest else assessedRound (afterCredits + sz - cl.kmb) * 100 + kest }

/-- EStG § 27a Abs. 1 and 5: special rates unless the taxpayer applies for the general tariff
for all capital income subject to these rates. Returns (tax, base used, regel?). -/
def bestTax (p : PersonIn) (cl : Claims) : PTax × Base × Bool :=
  let b0 := base p false
  let t0 := taxOf b0 cl false p
  if p.interest + p.other27 = 0 ∨ p.noRegel then (t0, b0, false) else
  let b1 := base p true
  let t1 := taxOf b1 cl true p
  -- § 27a Abs. 5: the application determines the method, even if the special rate is lower.
  (t1, b1, true)

/-- § 33 Abs. 7 Kindermehrbetrag for `n` children and the tariff tax `t1` (Abs. 1): literal reading, "Ergibt sich …
nach Abs. 1 eine Einkommensteuer unter 700 Euro … Die Differenz zwischen 700 Euro und der Einkommensteuer … erhöht
sich für jedes weitere Kind … um … 700 Euro". `perChild`: the alternative reading `700 n − t1` whenever positive.
The households pass `perChild := !kmbLiteral` (default `true`). Resolved for `perChild` by the BMF (readings.json
AT-1): "Fragen und Antworten zum Familienbonus Plus" (bmf.gv.at, saved `at/law/bmf_familienbonusplus_faq_2026-12-11`)
gives the income limits for 2025 and 2026 as "Bei einem Kind 16.803 Euro (Einkommensteuer unter 700 Euro*) / Bei
zwei Kindern 20.303 Euro (Einkommensteuer unter 1.400 Euro*)" (2026: 17.038 / 20.538 Euro) and "für jedes Kind ist
dazu ein Erhöhungsbetrag an Einkommensteuer von 700 Euro zu berücksichtigen": the limit rises with each child, which
only the per-child reading gives (`kmb_bmf_limits` in AtTax/Theorems.lean). -/
def kmbAmount (n : Nat) (t1 : Int) (perChild : Bool) (y : YP := yp2025) : Int :=
  if n = 0 then 0
  else if perChild then pos (y.kmbPerChild * n - t1)
  else if t1 < y.kmbPerChild then y.kmbPerChild * n - pos t1 else 0


/-! ## B12 exact checks (2026 key, `yp2026`)
Expected values by hand from the anchored 2026 amounts (`AtGlobal/Anchors.lean`), cents; `r2` = half-up to the cent.
EStG § 33 Abs. 1 (Fassung 01.07.2026): "für die ersten 13 539 Euro 0% / über 13 539 Euro bis 21 992 Euro 20% /
über 21 992 Euro bis 36 458 Euro 30% / über 36 458 Euro bis 70 365 Euro 40% / über 70 365 Euro bis 104 859 Euro 48% /
über 104 859 Euro 50% / über eine Million Euro ... 55%".
* 19 876,54: 0,20·(1 987 654 − 1 353 900) = 126 750,8 → 126 751
* 28 765,43: 0,20·845 300 + 0,30·(2 876 543 − 2 199 200) = 169 060 + 203 202,9 = 372 262,9 → 372 263
* 54 321,09: 372 262,9 − 203 202,9 + 0,30·1 446 600 + 0,40·(5 432 109 − 3 645 800) = 169 060 + 433 980 + 714 523,6
  = 1 317 563,6 → 1 317 564
* 87 654,32: 169 060 + 433 980 + 0,40·3 390 700 + 0,48·(8 765 432 − 7 036 500) = 603 040 + 1 356 280 + 829 887,36
  = 2 789 207,36 → 2 789 207
* 234 567,89: 1 959 320 + 0,48·3 449 400 + 0,50·(23 456 789 − 10 485 900) = 1 959 320 + 1 655 712 + 6 485 444,5
  = 10 100 476,5 → 10 100 477
* 1 234 567,89: 3 615 032 + 0,50·(100 000 000 − 10 485 900) + 0,55·23 456 789 = 3 615 032 + 44 757 050 + 12 901 233,95
  = 61 273 315,95 → 61 273 316 -/
-- provenance: statute (EStG 1988 § 33 Abs. 1, Fassung 01.07.2026, via anchor anchor_AtTax26_yp2026_tariff)
#guard tariffTax 1234567 yp2026 == 0
-- provenance: statute (EStG 1988 § 33 Abs. 1, Fassung 01.07.2026, via anchor anchor_AtTax26_yp2026_tariff)
#guard tariffTax 1987654 yp2026 == 126751
-- provenance: statute (EStG 1988 § 33 Abs. 1, Fassung 01.07.2026, via anchor anchor_AtTax26_yp2026_tariff)
#guard tariffTax 2876543 yp2026 == 372263
-- provenance: statute (EStG 1988 § 33 Abs. 1, Fassung 01.07.2026, via anchor anchor_AtTax26_yp2026_tariff)
#guard tariffTax 5432109 yp2026 == 1317564
-- provenance: statute (EStG 1988 § 33 Abs. 1, Fassung 01.07.2026, via anchor anchor_AtTax26_yp2026_tariff)
#guard tariffTax 8765432 yp2026 == 2789207
-- provenance: statute (EStG 1988 § 33 Abs. 1, Fassung 01.07.2026, via anchor anchor_AtTax26_yp2026_tariff)
#guard tariffTax 23456789 yp2026 == 10100477
-- provenance: statute (EStG 1988 § 33 Abs. 1, Fassung 01.07.2026, via anchor anchor_AtTax26_yp2026_tariff)
#guard tariffTax 123456789 yp2026 == 61273316

/-! § 33 Abs. 5 Z 2: "erhöht sich um 804 Euro (Zuschlag), wenn das Einkommen ... 19 761 Euro ... nicht übersteigt.
Der Zuschlag vermindert sich zwischen Einkommen von 19 761 Euro und 30 259 Euro gleichmäßig einschleifend auf null."
At 23 456,78: 80 400 − ⌊80 400·(2 345 678 − 1 976 100)/1 049 800⌋ = 80 400 − ⌊28 304,4⌋ = 52 096.
§ 33 Abs. 6: PAB 1 020 € tapering "zwischen ... 21 614 Euro und 31 494 Euro auf null"; at 27 777,77:
102 000 − ⌊102 000·616 377/988 000⌋ = 102 000 − 63 634 = 38 366; erhöhter PAB 1 502 € from 24 616 €:
150 200 − ⌊150 200·316 177/687 800⌋ = 150 200 − 69 045 = 81 155. -/
-- provenance: statute (EStG 1988 § 33 Abs. 5 Z 2, Fassung 01.07.2026, via anchor anchor_AtTax26_yp2026_zuschlag)
#guard yp2026.zuschlag.amount 2345678 == 52096 && yp2026.zuschlag.amount 3025900 == 0 && yp2026.zuschlag.amount 1976100 == 80400
-- provenance: statute (EStG 1988 § 33 Abs. 6, Fassung 01.07.2026, via anchor anchor_AtTax26_yp2026_pab)
#guard yp2026.pab.amount 2777777 == 38366 && yp2026.pab.amount 2161400 == 102000
-- provenance: statute (EStG 1988 § 33 Abs. 6, Fassung 01.07.2026, via anchor anchor_AtTax26_yp2026_pabHigh)
#guard yp2026.pabHigh.amount 2777777 == 81155 && yp2026.pabHigh.amount 2461600 == 150200

/-! Employee SV per month (ASVG § 51: KV "3,87", PV 10,25 %; AMPFG § 2 AV 2,95 % with § 2a bands 2026
2 225 / 2 427 / 2 630 €; AK 0,5 %, WBF 0,5 %): total 387 + 1 025 + r + 50 + 50 bp on min(m, 30·231,00 € = 6 930 €)
(BGBl. II 263/2025 § 1 Z 2 "231,00 €").
* 2 155,55 (≤ 2 225, AV 0): 1 512·215 555 = 325 919 160 ticks → 32 592
* 2 345,67 (AV 1 %): 1 612·234 567 = 378 122 004 → 37 812
* 2 567,89 (AV 2 %): 1 712·256 789 = 439 622 768 → 43 962
* 4 567,89 (AV 2,95 %): 1 807·456 789 = 825 417 723 → 82 542
* 8 123,45 (capped at 6 930): 1 807·693 000 = 1 252 251 000 → 125 225 -/
-- provenance: statute (ASVG § 51, AMPFG § 2a, BGBl. II 263/2025 § 1 Z 2, via anchor anchor_AtTax26_yp2026_hbgl)
#guard (svMonth 215555 yp2026).total == 32592
-- provenance: statute (AMPFG § 2a Abs. 1 Z 2 (2026 band), via anchor anchor_AtTax26_kvRate)
#guard (svMonth 234567 yp2026).total == 37812
-- provenance: statute (AMPFG § 2a Abs. 1 Z 3 (2026 band), via anchor anchor_AtTax26_pvRate)
#guard (svMonth 256789 yp2026).total == 43962
-- provenance: statute (AMPFG § 2 Abs. 1, ASVG § 51, via anchor anchor_AtTax26_kvRate)
#guard (svMonth 456789 yp2026).total == 82542
-- provenance: statute (ASVG § 45 Abs. 1, § 108 Abs. 3; BGBl. II 263/2025 § 1 Z 2, via anchor anchor_AtTax26_yp2026_hbgl)
#guard (svMonth 812345 yp2026).total == 125225

/-! § 67 Abs. 1 (2026): Freigrenze 2 615 €; § 41 Abs. 4: "höchstens 30% der 2 490 Euro übersteigenden
Bemessungsgrundlage"; § 67 Abs. 1 Z 1-4 "620 Euro 0% / nächsten 24 380 Euro 6% / nächsten 25 000 Euro 27% /
nächsten 33 333 Euro 35,75%".
* 2 615,00: not above the Freigrenze → 0
* 2 555,55 tested with sz 2 615,01: min(0,06·(255 555 − 62 000), 0,30·(255 555 − 249 000)) = min(11 613,3, 1 966,5) → 1 967
* sz = b = 2 615,01: min(0,06·199 501, 0,30·12 501) = min(11 970,06, 3 750,3) → 3 750
* sz 30 000 > 25 000 (no glide), b 54 321: 0,06·2 438 000 + 0,27·2 500 000 + 0,3575·432 100 = 146 280 + 675 000
  + 154 475,75 → 975 756 -/
-- provenance: statute (EStG 1988 § 41 Abs. 4, § 67 Abs. 1, Fassung 01.07.2026, via anchor anchor_AtTax26_yp2026_szFreigrenze)
#guard szTax 261500 261500 yp2026 == 0
-- provenance: statute (EStG 1988 § 41 Abs. 4, Fassung 01.07.2026, via anchor anchor_AtTax26_yp2026_szGlideStart)
#guard szTax 261501 255555 yp2026 == 1967
-- provenance: statute (EStG 1988 § 41 Abs. 4, Fassung 01.07.2026, via anchor anchor_AtTax26_yp2026_szGlideStart)
#guard szTax 261501 261501 yp2026 == 3750
-- provenance: statute (EStG 1988 § 67 Abs. 1 Z 1-4, via anchor anchor_AtTax26_szRate)
#guard szTax 3000000 5432100 yp2026 == 975756

/-! § 33 Abs. 7 (per-child reading, BMF FAQ; see `kmbAmount`): 700 € per child less the tariff tax.
2 children, t1 1 234,56: 140 000 − 123 456 = 16 544; 1 child, t1 699,99: 1; 1 child, t1 700: 0. -/
-- provenance: statute (EStG 1988 § 33 Abs. 7, via anchor anchor_AtTax26_yp2026_kmb)
#guard kmbAmount 2 123456 true yp2026 == 16544 && kmbAmount 1 69999 true yp2026 == 1 && kmbAmount 1 70000 true yp2026 == 0

end AtTax26
