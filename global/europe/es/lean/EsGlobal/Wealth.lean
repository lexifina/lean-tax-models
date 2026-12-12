import EsGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Spain 2025 (Comunidad de Madrid): Impuesto sobre el Patrimonio and ITSGF (4200), Sucesiones y Donaciones (4300)

The household is taken as resident in the Comunidad de Madrid (the registry's reference municipality, Madrid).
Sources: BOE legislación consolidada, each article with its amendment notes: Ley 19/1991 del Impuesto sobre el
Patrimonio (`es/law/lip.html`), Ley 38/2022 art. 3 (ITSGF, `es/law/ley38_2022.html`), Ley 29/1987 del ISD
(`es/law/lisd.html`), and the Madrid Decreto Legislativo 1/2010 texto refundido de tributos cedidos
(`BOCM-m-2010-90068`, `es/law/madrid_dleg1_2010_c.html`); sha256 in `law/SHA256SUMS`.
* **LIP art. 4.Nueve**: the vivienda habitual is exempt "hasta un importe máximo de 300.000 euros". **Art. 28**: the
  mínimo exento is the one approved by the Comunidad; **Madrid art. 19** "el mínimo exento ... se fija en 700.000
  euros" (Ley 6/2011, from 1.1.2012). **Art. 30.2**: the state scale applies when the Comunidad has not approved one
  (Madrid has none): 0,2 % to 167.129,45; 0,3 %; 0,5 % from 334.252,88; 0,9 % from 668.499,75; 1,3 % from
  1.336.999,51; 1,7 % from 2.673.999,01; 2,1 % from 5.347.998,03; 3,5 % from 10.695.996,06. **Madrid art. 20**
  "Bonificación general ... del 100 por 100 de dicha cuota si esta es positiva".
* **Ley 38/2022 art. 3** (ITSGF): prorrogued "en tanto no se produzca la revisión de la tributación patrimonial" (RDL
  8/2023 DA 5.2); Tres: net wealth "superior a 3.000.000 de euros"; Cuatro: the IP exemptions apply; Nueve: "mínimo
  exento, en 700.000 euros"; Diez: devengo 31 December; Once: 0 % to 3.000.000, 1,7 % to 5.347.998,03, 2,1 % to
  10.695.996,06, 3,5 % above; Quince: "podrá deducir la cuota del Impuesto sobre el Patrimonio del ejercicio
  efectivamente satisfecha" (in Madrid: none, after the 100 % bonificación).
* **Madrid art. 21 Uno 1** (mortis causa, replacing LISD art. 20.2 a): Grupo I descendants under 21 "16.000 euros,
  más 4.000 euros por cada año menos de veintiuno ... sin que la reducción pueda exceder de 48.000 euros"; Grupo II
  (descendants 21 or older, spouses, ascendants) 16.000; Grupo III (collaterals of 2nd and 3rd degree, in-laws)
  8.000; Grupo IV none. **Art. 23** tarifa: 7,65 % up to 8.313,20 rising to 34 % above 798.817,20. **Art. 24**
  coeficientes for patrimonio preexistente up to 403.000: 1,00 (I-II), 1,5882 (III), 2,00 (IV). **Art. 25.1**
  mortis causa: Grupos I y II "bonificación del 99 por ciento", Grupo III 50 %; **25.2** inter vivos: a) base up to
  1.000 euros 100 %; b) Grupos I y II 99 %, Grupo III 50 %.


## Pass 16 (year in force): Madrid art. 25 changed on 1 July 2025
The BOE redacciones of the Madrid texto refundido published 30/12/2024 and 27/06/2025 (`es/law/madrid_dleg1_2010_p20241230.txt`, `_p20250627.txt`; also `_p20251229.txt`) were read against the current text. Art. 21 Uno 1 (group reductions), art. 23 (tarifa) and art. 24 (coeficientes) are the same in all 2025 versions (the current art. 21 is the Ley 3/2026 wording, in force 1.7.2026, with the same group amounts). **Art. 25** was rewritten by Ley 2/2025 with effect from 1 July 2025: until 30 June 2025 the group III bonificación was 25 % and reached only collaterals of the second and third degree by consanguinity (mortis causa and, in a public deed, inter vivos); from 1 July 2025 it is 50 % for all of group III. Groups I and II keep 99 %. The model now reads the transfer record's `"date"`: before 1.7.2025 25 %, from 1.7.2025 50 %; an undated transfer was charged at the end-of-year rule (50 %) and flagged; from pass 17 an undated group III transfer is not charged (grade C), as the kernel does for a dated rule's undated item.
-/

namespace EsGlobal.Wealth
open TaxKernel TaxKernel.Global

/-- LIP art. 30.2 state scale (Madrid approved none); band limits rounded to the nearest euro of the BOE amounts
(A11 11 Dec: 2 673 999,01 was written 2 674 000; Global law spain-law@4890c3fb, state in force from 2021-01-01). -/
def ipScale : Schedule := Schedule.ofList [(0, 20), (167129, 30), (334253, 50), (668500, 90), (1337000, 130), (2673999, 170), (5347998, 210), (10695996, 350)]

-- provenance: property (well-formedness of the parameter record)
theorem ipScale_valid : TaxKernel.Schedule.wf ipScale = true := by decide

/-- Impuesto sobre el Patrimonio, Madrid: LIP art. 4.Nueve (home to 300 000), Madrid art. 19 (mínimo 700 000). -/
def ip : WealthTax := { name := "Impuesto sobre el Patrimonio", homeExempt := 300000, allowance := 700000, sched := ipScale }

-- provenance: property (well-formedness of the parameter record)
theorem ip_valid : TaxKernel.Global.WealthTax.wf ip = true := by decide

/-- Madrid art. 20: bonificación del 100 % of a positive cuota. -/
def ipDue (as : List Asset) : Int := ip.gross as - ip.gross as

/-- Ley 38/2022 art. 3 Nueve, Once: ITSGF, mínimo 700 000, IP exemptions (home to 300 000). -/
def itsgf : WealthTax := { name := "Impuesto Temporal de Solidaridad de las Grandes Fortunas", homeExempt := 300000, allowance := 700000, sched := Schedule.ofList [(0, 0), (3000000, 170), (5347998, 210), (10695996, 350)] }

-- provenance: property (well-formedness of the parameter record)
theorem itsgf_valid : TaxKernel.Global.WealthTax.wf itsgf = true := by decide

/-- art. 3 Quince: less the IP cuota effectively paid (Madrid: the cuota after the 100 % bonificación). -/
def itsgfDue (as : List Asset) : Int := pos (itsgf.gross as - ipDue as)

/-! ## 2025 wealth valuation, income limit and Madrid transitional rebate
Read BOE 2025 text: Ley19/1991 arts4.Cinco/Nueve,25(3),28,30,31;
https://www.boe.es/buscar/act.php?id=BOE-A-1991-14392 . Ley38/2022 art3.Cuatro/Nueve/Once/Doce/Quince;
https://www.boe.es/buscar/act.php?id=BOE-A-2022-22684 . Madrid DLeg1/2010 transitional disposition7,
https://www.boe.es/buscar/act.php?id=BOCM-m-2010-90068&p=20250627 .
Pension-plan rights identified as pensionFund are exempt; debt attributed to an exempt asset is not deducted.
For home, the deductible attributed debt is proportional to the part above the EUR300000 exemption.
The supplied statutory assessed values remain necessary (e.g. listed shares' fourth-quarter mean, art15).
wealthIncomeTaxBase and wealthIncomeTaxQuota supply the art31/art3.Doce IRPF-limit facts, after the
statutory long-held-gain adjustments, for the taxpayer whose wealth is represented. The limit is applied
only for all listed-share assets or wealthCapAllIncomeProducing=true (qualifying assets/facts asserted).
Missing limit facts do not imply zero income: the charge is uncapped and the limitation is published.
Joint-filing proration, non-income-producing asset exclusions and foreign credits remain unsupported.
Madrid's rebate is the positive difference between limited IP and limited ITSGF, not art20's100% rebate.
ITSGF then credits IP effectively paid. Current BOE texts fetched 2026-11-26: LIP (version 2023-12-28), Ley38/2022 (2024-12-21) and Madrid DLeg1/2010 (2026-07-10) retain these wealth rules/figures in 2026; Ley38/2022 art3 is extended by RDL8/2023 DA5.2. Other-year functions are retained.
-/
def wealthNet25 (as : List Asset) : Int :=
  isum (as.map fun a =>
    if a.kind == .pensionFund then 0 else
    let v := pos a.statutoryValue
    let counted := if a.kind == .home then pos (v - 300000) else v
    let debt := if a.kind == .home then (if v == 0 then 0 else divR .down (pos a.debt * counted) v) else pos a.debt
    counted - debt)
def wealthQuotaCents25 (base : Int) (rows : List (Int × Int × Int)) : Int :=
  let b := pos base * 100
  let r := ((rows.filter fun (lo, _, _) => lo ≤ b).reverse).headD (0, 0, 0)
  r.2.1 + divR .down ((b - r.1) * r.2.2) BP
def ipRowsCents25 : List (Int × Int × Int) :=
  [(0,0,20),(16712945,33426,30),(33425288,83563,50),(66849975,250686,90),
   (133699951,852336,130),(267399901,2590435,170),(534799803,7136233,210),(1069599606,18367029,350)]
def itsgfRowsCents25 : List (Int × Int × Int) :=
  [(0,0,0),(300000000,0,170),(534799803,3991597,210),(1069599606,15222393,350)]
def wealthLimitedCents25 (gross otherTax base : Int) : Int :=
  gross - min (divR .down (80 * gross) 100) (pos (gross + pos otherTax - divR .down (60 * pos base) 100))
def madridQuotas25 (net incomeBase incomeQuota : Int) (capKnown : Bool) : Int × Int :=
  let b := pos (net - 700000)
  let p := wealthQuotaCents25 b ipRowsCents25
  let s := wealthQuotaCents25 b itsgfRowsCents25
  let pc := if capKnown then wealthLimitedCents25 p (incomeQuota * 100) (incomeBase * 100) else p
  let sc := if capKnown then wealthLimitedCents25 s (pc + incomeQuota * 100) (incomeBase * 100) else s
  let paidIP := pc - pos (pc - sc)
  (paidIP, pos (sc - paidIP))
def wealthCapKnown25 (g : CanonGlobal) : Bool :=
  decide (0 ≤ TaxKernel.K.«wealthIncomeTaxBase».int g.raw (-1)) &&
  decide (0 ≤ TaxKernel.K.«wealthIncomeTaxQuota».int g.raw (-1)) &&
  (g.assets.all (fun a => a.kind == .listedShares) || TaxKernel.K.«wealthCapAllIncomeProducing».bool g.raw)
def wealthQuotas25 (g : CanonGlobal) : Int × Int :=
  madridQuotas25 (wealthNet25 g.assets) (TaxKernel.K.«wealthIncomeTaxBase».int g.raw)
    (TaxKernel.K.«wealthIncomeTaxQuota».int g.raw) (wealthCapKnown25 g)

def wealthCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company || g.assets.isEmpty then [] else
  if g.year != 2025 && g.year != 2026 then
    [charge .wealth ip.name (ip.netWealth g.assets) (fun _ => ip.base g.assets) (fun _ => ipDue g.assets)
       (event := s!"31 December {g.year}") (level := .state) (statute := "Ley 19/1991 arts. 4.Nueve, 28, 30.2; DLeg Madrid 1/2010 arts. 19-20 (bonificación 100 %)"),
     charge .wealth itsgf.name (itsgf.netWealth g.assets) (fun _ => itsgf.base g.assets) (fun _ => itsgfDue g.assets)
       (event := s!"31 December {g.year}") (statute := "Ley 38/2022 art. 3 (Nueve, Once, Quince)")]
  else
    let net := wealthNet25 g.assets
    let q := wealthQuotas25 g
    [charge .wealth ip.name net (fun _ => pos (net - 700000)) (fun _ => divR .down q.1 100)
       (event := s!"31 December {g.year}") (level := .state)
       (statute := "Ley19/1991 arts4.Cinco/Nueve,25(3),28,30,31; Madrid DLeg1/2010 art19, transitional disposition7 (limited-IP minus limited-ITSGF rebate); current law 2025/2026"),
     charge .wealth itsgf.name net (fun _ => pos (net - 700000)) (fun _ => divR .down q.2 100)
       (event := s!"31 December {g.year}")
       (statute := "Ley38/2022 art3.Cuatro,Nueve,Once,Doce,Quince (limited quota, credit for IP paid); current law 2025/2026")]

/-- ISD Madrid tarifa (DLeg 1/2010 art. 23), band limits rounded to the euro. -/
def isdScale : Schedule := Schedule.ofList [(0, 765), (8313, 850), (16001, 935), (24002, 1020), (32003, 1105), (40003, 1190), (48004, 1275), (56005, 1360), (64005, 1445), (72006, 1530), (80007, 1615), (119948, 1870), (159888, 2125), (239770, 2550), (399409, 2975), (798817, 3400)]

-- provenance: property (well-formedness of the parameter record)
theorem isdScale_valid : TaxKernel.Schedule.wf isdScale = true := by decide

/-- LISD art. 20.2 a) groups: 1 descendants under 21, 2 descendants 21+, spouse, ascendants, 3 siblings, nieces and
nephews (collaterals of 2nd-3rd degree), 4 the rest. -/
def grupo (t : Transfer) : Nat :=
  match t.relation with
  | .child | .grandchild => if t.recipientAge < 21 then 1 else 2
  | .spouse | .parent => 2
  | .sibling | .nieceNephew => 3
  | _ => 4

/-- Madrid art. 21 Uno 1 (mortis causa only). -/
def reduccion (t : Transfer) : Int :=
  if t.kind != .inheritance then 0 else
  match grupo t with
  | 1 => min 48000 (16000 + 4000 * (21 - (t.recipientAge : Int)))
  | 2 => 16000
  | 3 => 8000
  | _ => 0

/-- Madrid art. 24 coefficient (bp) for patrimonio preexistente up to 403 000. -/
def coef (t : Transfer) : Int := match grupo t with | 1 | 2 => 10000 | 3 => 15882 | _ => 20000

/-- Madrid art. 25.1 (mortis causa) and 25.2 b) (inter vivos): 99 % groups I-II, 50 % group III. -/
def bonifBp (t : Transfer) : Int := match grupo t with | 1 | 2 => 9900 | 3 => 5000 | _ => 0

def isdBase (t : Transfer) : Int := pos (t.statutoryValue - reduccion t)

/- DLeg Madrid1/2010 art. 23 official printed decimal quick table, read 2026-11-26:
https://www.boe.es/buscar/act.php?id=BOCM-m-2010-90068&p=20250627
Keep the printed fixed amounts, fractional euro cutoffs, coefficient and rebate
in exact integer arithmetic, then round once to the output euro unit. -/
def isdQuickRows : List (Int × Int × Int) := [(0, 0, 765), (831320, 63596, 850), (1600135, 128945, 935), (2400201, 203751, 1020), (3200270, 285358, 1105), (4000336, 373766, 1190), (4800404, 468974, 1275), (5600471, 570982, 1360), (6400539, 679792, 1445), (7200605, 795401, 1530), (8000673, 917812, 1615), (11994758, 1562856, 1870), (15988845, 2309751, 2125), (23977016, 4007237, 2550), (39940859, 8078017, 2975), (79881720, 19960423, 3400)]

def isdGrossTicks (base : Int) : Int :=
  let cents := pos base * 100
  let row := isdQuickRows.foldl (fun chosen r => if r.1 ≤ cents then r else chosen) (0, 0, 765)
  row.2.1 * BP + (cents - row.1) * row.2.2

def isdRoundedDue (t : Transfer) (bonus : Int) : Int :=
  divR .down (isdGrossTicks (isdBase t) * coef t * (BP - bonus)) (100 * BP * BP * BP)

def isdDue (t : Transfer) : Int :=
  if t.kind != .inheritance && isdBase t ≤ 1000 then 0 else isdRoundedDue t (bonifBp t)

/-- p16 (year in force): Madrid art. 25.1 and 25.2 b) for a dated transfer: groups I-II 99 %; group III 25 % (only
colaterales de segundo o tercer grado por consanguinidad: here the sibling and niece/nephew of group III) for devengos to
30.6.2025 (redacción de la Ley 7/2022), 50 % from 1.7.2025 (Ley 2/2025); an undated group III transfer is not
charged (pass 17, grade C). -/
def bonifBpOn (t : Transfer) (d : String) : Int :=
  match grupo t with
  | 1 | 2 => 9900
  | 3 => if d != "" && decide (d < "2025-07-01") then 2500 else 5000
  | _ => 0

/-- 2025 fix (2026-11-22, found by the 2026 work, FIXES_2025.md es): the art. 25.2 a) 100 % bonificación on inter vivos
acquisitions with base up to 1.000 euros exists only in the Ley 2/2025 wording, in force from 1.7.2025 (BOE redacción
published 27/06/2025, `es/law/madrid_dleg1_2010_p20250627.txt`); the wording to 30.6.2025 (`_p20241230.txt`, Ley 7/2022)
has no such bonificación: a gift dated before 1.7.2025 takes the group bonificación (99 % / 25 % / none) whatever its
base. Undated gifts keep the event date of 1 July (kernel default), i.e. the new wording. -/
def isdDueOn (t : Transfer) (d : String) : Int :=
  let before := d != "" && decide (d < "2025-07-01")
  if t.kind != .inheritance && isdBase t ≤ 1000 && !before then 0 else isdRoundedDue t (bonifBpOn t d)

/-- p16: each transfer with its record's "date" (ISO; "" when none). -/
def p16esDated (g : CanonGlobal) : List (Transfer × String) :=
  let js := (TaxKernel.K.«transfers».arr g.raw).toList
  g.transfers.zipIdx.map fun (t, i) => (t, TaxKernel.K.«date».str (js.getD i Lean.Json.null))

/-- p17: a group III transfer without an ISO "date": the art. 25 bonificación turns on it (25 % to 30.6.2025, 50 % from 1.7.2025), so it is not charged (grade C) -/
def p17esUndated (t : Transfer) (d : String) : Bool := grupo t == 3 && (isoYmd? d).isNone

private def madridCashPairDue? (g : CanonGlobal) : Option (Nat × Int) := do
  guard (g.entity == .household && (g.year == 2025 || g.year == 2026) && TaxKernel.K.«esGiftOrdinaryUnreduced».bool g.raw)
  let regions := [TaxKernel.K.«region».str g.raw, TaxKernel.K.«region».str g.household.raw]
  guard (regions.any (· != "") && regions.all (fun region => ["", "Madrid", "Comunidad de Madrid"].contains region))
  let wealth ← (g.raw.getObjValAs? Int "esGiftRecipientWealth").toOption
  guard (0 ≤ wealth && wealth ≤ 403000) -- DLeg Madrid 1/2010 art. 24: «De 0 a 403.000», grupo IV «2,00».
  let [left, right] := g.transfers | none
  let [leftRaw, rightRaw] := (TaxKernel.K.«transfers».arr g.raw).toList | none
  let ordinary := fun (gift : Transfer) (record : Lean.Json) =>
    gift.kind == .gift && TaxKernel.K.«assetKind».str record == "cash" && TaxKernel.K.«relation».str record == "unrelated" &&
    (record.getObjValAs? Int "value").toOption == some gift.value && gift.value > 1000 &&
    gift.statutoryValue == gift.value && gift.homeValue == 0 && gift.businessValue == 0 &&
    (record.getObjValAs? Nat "person").toOption == some gift.person
  guard (ordinary left leftRaw && ordinary right rightRaw && left.person == right.person)
  let adult ← (TaxKernel.K.«adults».arr g.household.raw)[left.person]?
  guard ((adult.getObjValAs? Bool "taxResident").toOption == some true)
  let dayInYear := fun (record : Lean.Json) => do
    let (year, month, day) ← isoYmd? (TaxKernel.K.«date».str record)
    guard (year == g.year)
    return month * 32 + day
  let leftDay ← dayInYear leftRaw
  let rightDay ← dayInYear rightRaw
  guard (leftDay != rightDay)
  let (previous, previousRaw, current, currentRaw, index) := if leftDay < rightDay then
    (left, leftRaw, right, rightRaw, 1) else (right, rightRaw, left, leftRaw, 0)
  guard ((previousRaw.getObjVal? TaxKernel.K.«prior».name).isOk == false || (previousRaw.getObjValAs? (Array Lean.Json) "prior").toOption == some #[])
  let [prior] := (TaxKernel.K.«prior».arr currentRaw).toList | none
  guard ((prior.getObjValAs? Int "value").toOption == some previous.value &&
    (prior.getObjValAs? Nat "yearsBefore").toOption == some 0) -- LISD art. 30.1: `prior` declares an earlier gift from the same donor; matching values alone do not.
  let totalBase := isdBase previous + isdBase current -- LISD art. 30.3: «la suma de las bases liquidables».
  let due := divR .down (isdGrossTicks totalBase * coef current * isdBase current) (100 * BP * BP * totalBase) -- LISD art. 30.1: apply the aggregate average only «a la base liquidable de la actual adquisición».
  return (index, due)

/-- Ley 29/1987 art. 30.1 and 30.3: gifts by the same donor to the same donee «dentro del plazo de tres años, a
contar desde la fecha de cada una, se considerarán como una sola transmisión»; the cuota applies to the base of the
present gift «el tipo medio correspondiente a la base liquidable teórica del total de las adquisiciones acumuladas»,
that total being the sum of the bases of the earlier gifts and the present one. A gift record's `prior` entries with
`yearsBefore` from 1 to 3 are earlier gifts from the same donor (their value takes the reductions of the present
gift's group); entries further back are outside the three years. -/
def isdAccumulatedDue? (t : Transfer) (raw : Lean.Json) (d : String) : Option Int :=
  if t.kind != .gift then none else
  let priors := (TaxKernel.K.«prior».arr raw).toList.filter fun p =>
    let y := TaxKernel.K.«yearsBefore».int p (-1)
    1 ≤ y && y ≤ 3 && TaxKernel.K.«value».int p > 0
  if priors.isEmpty || isdBase t ≤ 0 then none else
  let priorBase := isum (priors.map fun p => isdBase { t with value := TaxKernel.K.«value».int p, assessed := -1 })
  let totalBase := isdBase t + priorBase
  some (divR .down (isdGrossTicks totalBase * coef t * isdBase t * (BP - bonifBpOn t d)) (100 * BP * BP * BP * totalBase))

def isdMadridCharges (g : CanonGlobal) : List Charge :=
  let pair0 := madridCashPairDue? g
  let rawsT := (TaxKernel.K.«transfers».arr g.raw).toList
  let accum : List (Nat × Int) := ((((p16esDated g).zipIdx.map (fun ((t, d), k) => (t, d, rawsT.getD k Lean.Json.null))).filter
      (fun (t, _, _) => t.relation != .charity)).zipIdx.filter (fun ((t, d, _), _) => !p17esUndated t d)).filterMap fun ((t, d, r), i) =>
    (isdAccumulatedDue? t r d).map (fun due => (i, due))
  let pair : Option (Nat × Int) := match pair0 with | some p => some p | none => accum.head?
  (((p16esDated g).filter (fun (t, _) => t.relation != .charity)).zipIdx.filter (fun ((t, d), _) => !p17esUndated t d)).map fun ((t, d), i) =>
    let current := pair.filter (fun result => result.1 == i)
    charge .estate (if t.kind == .inheritance then "Impuesto sobre Sucesiones" else "Impuesto sobre Donaciones") t.statutoryValue
      (fun _ => isdBase t) (fun _ => (current.map Prod.snd).getD (isdDueOn t d)) (event := s!"{if t.kind == .gift then "gift" else "inheritance"} {i + 1}") (level := .state)
      (statute := if current.isSome then "Ley 29/1987 art. 30.1 y 30.3; DLeg Madrid 1/2010 arts. 23-24: tipo medio de las adquisiciones acumuladas" else "Ley 29/1987 arts. 20-22; DLeg Madrid 1/2010 arts. 21, 23, 24, 25")

/-! ## Qualified 2025 Catalonia gifts
DLeg1/2024 arts631-2,633-1/2/3 (classes, ordinary/reduced scales, wealth coefficients),
632-5/6/7 (95% qualifying business shares, conditional five-year maintenance),
632-20/21 (95% first home, EUR60000 cap, age36, adjusted IRPF EUR36000,
public deed within one month, three/six-calendar-month acquisition deadline).
Read original DOGC and all five official Catalan 2025 consolidated versions:
https://portaljuridic.gencat.cat/ca/document-del-pjur/?documentId=980772&validity=2079814&traceability=02&language=ca
https://portaljuridic.gencat.cat/ca/document-del-pjur/?documentId=980772&validity=2102794&traceability=02&language=ca
https://portaljuridic.gencat.cat/ca/document-del-pjur/?documentId=980772&validity=2114475&traceability=02&language=ca
RDISD49(b,c),51(2): original life-usufruct/bare-title gift; full-value theoretical
liquid base gives the effective percentage expressed to two decimals, using ordinary
half-up rounding, then applied to the actual reduced bare-title value.
https://www.boe.es/buscar/act.php?id=BOE-A-1991-27678#a5-3
Only one fully valued gift, no prior acquisitions/debt/foreign credit, known wealth.
Home eligibility asserts all remaining residence/deed and provisional conditions;
business eligibility asserts all632-5/6/7 conditions and the qualifying asset proportion.
The stored informational source-example number is never consulted.
-/
def cataloniaDonorAge25 (g : CanonGlobal) (d : String) : Int :=
  match isoYmd? d with
  | none => -1
  | some (y, m, day) =>
    let birthYear := TaxKernel.K.«esGiftDonorBirthYear».int g.raw
    let bm := TaxKernel.K.«esGiftDonorBirthMonth».int g.raw
    let bd := TaxKernel.K.«esGiftDonorBirthDay».int g.raw
    if birthYear <= 0 || birthYear > (y : Int) || bm < 1 || bm > 12 || bd < 1 || bd > 31 then -1 else
      (y : Int) - birthYear - (if (m : Int) < bm || ((m : Int) == bm && (day : Int) < bd) then 1 else 0)

def cataloniaHomeDeadlineDays25 (d : String) : Int :=
  match isoYmd? d with
  | none => -1
  | some (y, m, day) =>
    let n := if decide (d < "2025-06-27") then 3 else 6
    let elapsed := (List.range n).foldl (fun sum i =>
      sum + daysInMonth (y + (m - 1 + i) / 12) ((m - 1 + i) % 12 + 1)) 0
    let lastDays := daysInMonth (y + (m - 1 + n) / 12) ((m - 1 + n) % 12 + 1)
    (elapsed + min day lastDays : Nat) - (day : Int)

def cataloniaGiftFacts25 (g : CanonGlobal) : Bool :=
  g.year == 2025 && TaxKernel.K.«region».str g.raw == "Catalonia" &&
  g.entity == .household && g.transfers.length == 1 &&
  g.assets.isEmpty && g.purchases.isEmpty &&
  TaxKernel.K.«esCataloniaGiftFactsComplete».bool g.raw &&
  TaxKernel.K.«esGiftNoPriorAcquisitionsInThreeYears».bool g.raw &&
  TaxKernel.K.«esGiftTaxBaseValuationComplete».bool g.raw &&
  TaxKernel.K.«esGiftNoDeductibleChargesOrDebts».bool g.raw &&
  TaxKernel.K.«esGiftNoForeignTaxCredit».bool g.raw &&
  (TaxKernel.K.«esGiftRecipientWealthAtMost500000».bool g.raw ||
    TaxKernel.K.«esGiftRecipientWealth».int g.raw (-1) >= 0) &&
  (p16esDated g).all (fun (t, d) => t.kind == .gift && t.relation != .charity &&
    t.prior.isEmpty && t.statutoryValue >= 0 && (isoYmd? d).isSome &&
    d.startsWith "2025-" && d == TaxKernel.K.«eventDate».str g.raw &&
    (TaxKernel.K.«esGiftFullOwnership».bool g.raw != TaxKernel.K.«esGiftBareOwnership».bool g.raw) &&
    (!TaxKernel.K.«esGiftBareOwnership».bool g.raw || cataloniaDonorAge25 g d >= 0) &&
    ((TaxKernel.K.«esGiftOrdinaryUnreduced».bool g.raw &&
       !TaxKernel.K.«esGiftHomeReliefEligible».bool g.raw && !TaxKernel.K.«esGiftBusinessSharesReliefEligible».bool g.raw) ||
     (TaxKernel.K.«esGiftHomeReliefEligible».bool g.raw && !TaxKernel.K.«esGiftBusinessSharesReliefEligible».bool g.raw &&
       TaxKernel.K.«esGiftFullOwnership».bool g.raw && [Relation.child, .grandchild].contains t.relation &&
       t.recipientAge <= 36 && !TaxKernel.K.«esGiftRecipientDisabled».bool g.raw &&
       TaxKernel.K.«esGiftPublicDeedWithinMonth».bool g.raw && TaxKernel.K.«esGiftFirstHomeDeedPurposeConfirmed».bool g.raw &&
       TaxKernel.K.«esGiftRecipientIncomeTaxBase».int g.raw (-1) >= 0 &&
       TaxKernel.K.«esGiftRecipientPersonalFamilyMinimum».int g.raw (-1) >= 0 &&
       TaxKernel.K.«esGiftRecipientIncomeTaxBase».int g.raw - TaxKernel.K.«esGiftRecipientPersonalFamilyMinimum».int g.raw <= 36000 &&
       TaxKernel.K.«esGiftHomeFullOwnershipAcquisitionDays».int g.raw (-1) >= 0 &&
       TaxKernel.K.«esGiftHomeFullOwnershipAcquisitionDays».int g.raw <= cataloniaHomeDeadlineDays25 d) ||
     (TaxKernel.K.«esGiftBusinessSharesReliefEligible».bool g.raw && !TaxKernel.K.«esGiftHomeReliefEligible».bool g.raw &&
       [Relation.spouse, .child, .grandchild, .parent, .sibling, .nieceNephew].contains t.relation &&
       cataloniaDonorAge25 g d >= 65)))

private def cataloniaCloseKinCoef (wealth : Int) : Int :=
  if wealth <= 500000 then BP else if wealth <= 2000000 then 11000 else if wealth <= 4000000 then 11500 else 12000

def cataloniaGiftCoef25 (g : CanonGlobal) (t : Transfer) : Int :=
  if grupo t == 3 then 15882 else if grupo t == 4 then 20000 else
    cataloniaCloseKinCoef (TaxKernel.K.«esGiftRecipientWealth».int g.raw)

def cataloniaGiftBase25 (g : CanonGlobal) (value : Int) : Int :=
  if TaxKernel.K.«esGiftBusinessSharesReliefEligible».bool g.raw then
    pos (value - divR .down (95 * value) 100)
  else if TaxKernel.K.«esGiftHomeReliefEligible».bool g.raw then
    pos (value - min 60000 (divR .down (95 * value) 100))
  else pos value

private def cataloniaQuotaTicks (base unitsPerEuro : Int) (reduced : Bool) : Int :=
  let rows : List (Int × Int × Int) := if reduced then
      [(0,0,500),(200000,10000,700),(600000,38000,900)]
    else [(0,0,700),(50000,3500,1100),(150000,14500,1700),(400000,57000,2400),(800000,153000,3200)]
  let row := rows.foldl (fun chosen r => if r.1 * unitsPerEuro <= base then r else chosen) (0,0,0)
  row.2.1 * unitsPerEuro * BP + (pos base - row.1 * unitsPerEuro) * row.2.2

def cataloniaGiftQuotaTicks25 (g : CanonGlobal) (t : Transfer) (base : Int) : Int :=
  cataloniaQuotaTicks base 1 (grupo t <= 2 && TaxKernel.K.«esGiftPublicDeedWithinMonth».bool g.raw)

def cataloniaGiftActualValue25 (g : CanonGlobal) (t : Transfer) (d : String) : Int :=
  if !TaxKernel.K.«esGiftBareOwnership».bool g.raw then t.statutoryValue else
    let usufructPercent := max 10 (min 70 (89 - cataloniaDonorAge25 g d))
    divR .down (t.statutoryValue * (100 - usufructPercent)) 100

def cataloniaGiftDue25 (g : CanonGlobal) (t : Transfer) (d : String) : Int :=
  let theoretical := cataloniaGiftBase25 g t.statutoryValue
  let quota := cataloniaGiftQuotaTicks25 g t theoretical * cataloniaGiftCoef25 g t
  if !TaxKernel.K.«esGiftBareOwnership».bool g.raw then divR .down quota (BP * BP) else
    let rate := if theoretical == 0 then 0 else divR .halfUp quota (theoretical * BP)
    divR .down (cataloniaGiftBase25 g (cataloniaGiftActualValue25 g t d) * rate) BP

def cataloniaGiftCharges25 (g : CanonGlobal) : List Charge :=
  (p16esDated g).map fun (t, d) =>
    charge .estate "Impuesto sobre Donaciones" (cataloniaGiftActualValue25 g t d)
      (fun _ => cataloniaGiftBase25 g (cataloniaGiftActualValue25 g t d))
      (fun _ => cataloniaGiftDue25 g t d) (event := "gift 1") (level := .state)
      (statute := "Catalonia DLeg1/2024 arts631-2,632-5/6/7,632-20/21,633-1/2/3; RDISD49/51;2025qualifiedsinglegift,knownwealth,nohistory/debt/foreigncredit;firsthome/businesseligibilityandmaintenanceasserted")

private def cataloniaSpouseInheritance? (g : CanonGlobal) : Option Charge := do
  guard ((g.year == 2025 || g.year == 2026) && TaxKernel.K.«region».str g.raw == "Catalonia" &&
    g.entity == .household && TaxKernel.K.«esCataloniaOrdinarySoleSpouseInheritance».bool g.raw)
  let [transfer] := g.transfers | none
  let [record] := (TaxKernel.K.«transfers».arr g.raw).toList | none
  let date := TaxKernel.K.«date».str record
  let (year, _, _) ← isoYmd? date
  let net ← (record.getObjValAs? Int "assessed").toOption
  let home ← (record.getObjValAs? Int "homeValue").toOption
  let age ← (record.getObjValAs? Nat "recipientAge").toOption
  let wealth ← (g.raw.getObjValAs? Int "esInheritancePreexistingWealth").toOption
  guard (year == g.year && date == TaxKernel.K.«eventDate».str g.raw && transfer.kind == .inheritance &&
    transfer.relation == .spouse && age >= 18 && net >= 0 && wealth >= 0 && home >= 0 && home <= net &&
    transfer.businessValue == 0 && (record.getObjValAs? (Array Lean.Json) "prior").toOption == some #[] &&
    (home == 0 || TaxKernel.K.«esDecedentHomeMaintenanceConfirmed».bool g.raw))
  let kinRelief := 100000 -- Art. 631-2(b): «Cónyuge: 100.000 euros».
  let ageRelief := if age >= 75 then 275000 else 0 -- Art. 631-4: «setenta y cinco años o más … 275.000 euros», incompatible con discapacidad.
  let homeCents := min (500000 * 100) (95 * home) -- Arts. 631-17 a 631-19: «95 % … con un límite de 500.000 euros»; un solo adquirente.
  let baseCents := pos ((net - kinRelief - ageRelief) * 100 - homeCents)
  let quotaCents := divR .halfUp (cataloniaQuotaTicks baseCents 100 false) BP -- Art. 633-1: tarifa general, no tarifa de donaciones.
  let grossCents := divR .halfUp (quotaCents * cataloniaCloseKinCoef wealth) BP -- Art. 633-3: patrimonio preexistente, grupo II.
  let dueCents := grossCents - divR .halfUp (99 * grossCents) 100 -- Art. 633-4.1: «Los cónyuges pueden aplicar una bonificación del 99 %».
  let gross := divR .halfUp grossCents 100
  return charge .estate "Impuesto sobre Sucesiones (Cataluña)" net (fun _ => divR .halfUp baseCents 100)
    (fun _ => gross) (credit := gross - divR .halfUp dueCents 100) (level := .state) (event := "inheritance 1")
    (statute := "Cataluña DLeg 1/2024 arts. 631-2, 631-4, 631-17/18/19, 633-1/3/4.1; ordinary sole surviving spouse, full ownership, confirmed net acquisition, whole-euro output")

/-- The region of the gift or inheritance: the line, the household, or the first transfer record that states one. -/
def isdRegion (g : CanonGlobal) : String :=
  let rs := [TaxKernel.K.«region».str g.raw, TaxKernel.K.«region».str g.household.raw] ++
    (TaxKernel.K.«transfers».arr g.raw).toList.map (fun j => TaxKernel.K.«region».str j)
  (rs.find? (· != "")).getD ""

def esCataluna (r : String) : Bool := ["Cataluña", "Cataluna", "Catalunya", "Catalonia", "CT"].contains r
def esValencia (r : String) : Bool :=
  ["Comunitat Valenciana", "Comunidad Valenciana", "Valencia", "València", "VC"].contains r

/-! ## Gifts in Cataluña and the Comunitat Valenciana, 2026 (consolidated texts on boe.es read 2 Dec 2026)
Cataluña DLeg 1/2024: art. 633-1 general tariff (7 % to 32 %); art. 633-2: reduced tariff 5 % / 7 % / 9 % for gifts to
groups I and II when «la donación entre vivos ... debe haberse formalizado en escritura pública»; art. 633-3
multiplier by kinship group and the recipient's prior wealth.
Comunitat Valenciana Ley 13/1997: art. 11 tariff (7,65 % to 34 %); art. 12 multiplier; art. 12 bis 1 b): «bonificación
del 99 por 100» for «adquisiciones inter vivos efectuadas por el cónyuge, padres, adoptantes, hijos o adoptados del
donante» and grandchildren, with art. 12 bis 4: «que la adquisición se efectúe en documento público».
`transfers[].publicDeed` states the deed; `esGiftRecipientWealth` the prior wealth (absent: lowest class). The
reductions of the base (arts. 632-x; art. 10 bis) need facts the line does not give and are not applied. -/
def tarifaCatGeneralCents : Schedule :=
  Schedule.ofList [(0, 700), (5000000, 1100), (15000000, 1700), (40000000, 2400), (80000000, 3200)]

-- provenance: property (well-formedness of the parameter record)
theorem tarifaCatGeneralCents_valid : TaxKernel.Schedule.wf tarifaCatGeneralCents = true := by decide
def tarifaCatReducidaCents : Schedule := Schedule.ofList [(0, 500), (20000000, 700), (60000000, 900)]

-- provenance: property (well-formedness of the parameter record)
theorem tarifaCatReducidaCents_valid : TaxKernel.Schedule.wf tarifaCatReducidaCents = true := by decide
def tarifaValenciaCents : Schedule :=
  Schedule.ofList [(0, 765), (799346, 850), (1566238, 935), (2349356, 1020), (3132475, 1105), (3915594, 1190),
    (4698713, 1275), (5481831, 1360), (6264950, 1445), (7048069, 1530), (7831188, 1615), (11740771, 1870),
    (15650355, 2125), (23469523, 2550), (39095837, 2975), (78191675, 3400)]

-- provenance: property (well-formedness of the parameter record)
theorem tarifaValenciaCents_valid : TaxKernel.Schedule.wf tarifaValenciaCents = true := by decide

def regionalGiftApplies (g : CanonGlobal) : Bool :=
  g.entity == .household && g.year == 2026 && !g.transfers.isEmpty && g.transfers.all (·.kind == .gift) &&
  (esCataluna (isdRegion g) || esValencia (isdRegion g))

/-- Tax in euros on one gift; the multiplier is in ten-thousandths. -/
def regionalGiftDue (cat deed : Bool) (wealth : Int) (t : Transfer) : Int :=
  let gr := grupo t
  let cents := pos t.statutoryValue * 100
  let sched := if cat then (if deed && gr ≤ 2 then tarifaCatReducidaCents else tarifaCatGeneralCents) else tarifaValenciaCents
  let integra := divR .halfUp (sched.ticks cents) 10000
  let cls : Nat := if wealth * 100 ≤ 39065787 then 0 else if wealth * 100 ≤ 196530958 then 1 else if wealth * 100 ≤ 393662928 then 2 else 3
  let coefCat : Int :=
    if gr ≤ 2 then (if wealth ≤ 500000 then 10000 else if wealth ≤ 2000000 then 11000 else if wealth ≤ 4000000 then 11500 else 12000)
    else if gr == 3 then 15882 else 20000
  let coefVal : Int :=
    (if gr ≤ 2 then [10000, 10500, 11000, 12000] else if gr == 3 then [15882, 16676, 17471, 19059] else [20000, 21000, 22000, 24000]).getD cls 10000
  let coef : Int := if cat then coefCat else coefVal
  let cuota := divR .halfUp (integra * coef) 10000
  let bonus := !cat && deed && [Relation.spouse, Relation.child, Relation.grandchild, Relation.parent].contains t.relation
  divR .halfUp (if bonus then divR .halfUp cuota 100 else cuota) 100

def regionalGiftCharges26 (g : CanonGlobal) : List Charge :=
  let cat := esCataluna (isdRegion g)
  let wealth := (g.raw.getObjValAs? Int "esGiftRecipientWealth").toOption.getD 0
  let js := (TaxKernel.K.«transfers».arr g.raw).toList
  (g.transfers.zipIdx.filter fun (t, _) => t.relation != .charity).map fun (t, i) =>
    let deed := TaxKernel.K.«publicDeed».bool (js.getD i Lean.Json.null)
    let st := if cat then "Cataluña DLeg 1/2024 arts. 631-2, 633-1, 633-2, 633-3; reductions of arts. 632-x not applied"
      else "Comunitat Valenciana Ley 13/1997 arts. 11, 12, 12 bis 1 b) y 4; reductions of art. 10 bis not applied"
    charge .estate "Impuesto sobre Donaciones" t.statutoryValue (fun v => v) (fun _ => regionalGiftDue cat deed wealth t)
      (event := s!"gift {i + 1}") (level := .state) (statute := st)

/-! ## Inheritances in Cataluña, 2026 (DLeg 1/2024, consolidated text on boe.es read 2 Dec 2026)
Art. 631-2 reductions: «Grupo I ... 100.000, más 12.000 euros por cada año de menos de veintiuno que tenga el
causahabiente, hasta un límite de 196.000 euros»; group II «Cónyuge: 100.000 euros. Hijo o hija: 100.000 euros. Resto
de descendientes: 50.000 euros. Ascendientes: 30.000 euros»; group III 8.000 euros; group IV none. Art. 633-1 general
tariff (7 % to 32 %); art. 633-3 multiplier (groups I and II by prior wealth 1,0 / 1,1 / 1,15 / 1,2; group III 1,5882;
group IV 2,0). Art. 633-4: «Los cónyuges pueden aplicar una bonificación del 99 %»; 633-4.2: the other taxpayers of
groups I and II «en el porcentaje medio ponderado que resulte de la aplicación para cada tramo de base imponible» of
the marginal percentages of its two tables (group I 99 % to 20 %; group II 60 % to 0 %); 633-4.5: two decimals, a
thousandth of 5 or less dropped. `esInheritancePreexistingWealth` states the prior wealth (absent: lowest class).
Not applied: the reductions for disability, age of 75 (art. 631-4), the habitual home (arts. 631-17 to 631-19),
businesses and life insurance, and art. 633-4.4 (no bonus when certain reductions are chosen). The qualified
sole-spouse profile above keeps its own computation. -/
def catInhApplies (g : CanonGlobal) : Bool :=
  g.entity == .household && g.year == 2026 && !g.transfers.isEmpty && g.transfers.all (·.kind == .inheritance) &&
  esCataluna (isdRegion g)

def catInhReduction (t : Transfer) : Int :=
  let gr := grupo t
  if gr == 1 then min 196000 (100000 + 12000 * (21 - (t.recipientAge : Int)))
  else if gr == 2 then
    (if t.relation == .spouse || t.relation == .child then 100000 else if t.relation == .grandchild then 50000 else 30000)
  else if gr == 3 then 8000 else 0

/-- Art. 633-4: the bonus in hundredths of a percent. -/
def catInhBonusHund (t : Transfer) : Int :=
  if t.relation == .spouse then 9900 else
  let gr := grupo t
  if gr > 2 then 0 else
  let marg : List (Int × Int) :=
    if gr == 1 then [(100000, 99), (100000, 97), (100000, 95), (200000, 90), (250000, 80), (250000, 70), (500000, 60),
      (500000, 50), (500000, 40), (500000, 25)]
    else [(100000, 60), (100000, 55), (100000, 50), (200000, 45), (250000, 40), (250000, 35), (500000, 30),
      (500000, 25), (500000, 20), (500000, 10)]
  let b := pos t.statutoryValue
  if b == 0 then 0 else
  let acc := marg.foldl (fun (a : Int × Int) (m : Int × Int) => (a.1 + min a.2 m.1 * m.2, a.2 - min a.2 m.1)) (0, b)
  let s := acc.1 + acc.2 * (if gr == 1 then 20 else 0)
  let x := divR .down (s * 1000) b
  x / 10 + (if x % 10 > 5 then 1 else 0)

/-- Tax in euros on one inheritance. -/
def catInhDue (wealth : Int) (t : Transfer) : Int :=
  let gr := grupo t
  let cents := pos (t.statutoryValue - catInhReduction t) * 100
  let integra := divR .halfUp (tarifaCatGeneralCents.ticks cents) 10000
  let coef : Int :=
    if gr ≤ 2 then (if wealth ≤ 500000 then 10000 else if wealth ≤ 2000000 then 11000 else if wealth ≤ 4000000 then 11500 else 12000)
    else if gr == 3 then 15882 else 20000
  let cuota := divR .halfUp (integra * coef) 10000
  divR .halfUp (cuota * (10000 - catInhBonusHund t)) (10000 * 100)

def catInhCharges26 (g : CanonGlobal) : List Charge :=
  let wealth := (g.raw.getObjValAs? Int "esInheritancePreexistingWealth").toOption.getD 0
  (g.transfers.zipIdx.filter fun (t, _) => t.relation != .charity).map fun (t, i) =>
    charge .estate "Impuesto sobre Sucesiones (Cataluña)" t.statutoryValue (fun v => pos (v - catInhReduction t))
      (fun _ => catInhDue wealth t) (event := s!"inheritance {i + 1}") (level := .state)
      (statute := "Cataluña DLeg 1/2024 arts. 631-2, 633-1, 633-3, 633-4; reductions other than kinship not applied")

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard catInhBonusHund { kind := .inheritance, value := 500000, relation := .child, recipientAge := 15 } == 9420
#guard catInhBonusHund { kind := .inheritance, value := 1500000, relation := .child, recipientAge := 45 } == 3950
#guard catInhDue 0 { kind := .inheritance, value := 1500000, relation := .child, recipientAge := 45 } == 208725

/-! ## Inheritances and gifts in nine more communities, 2026 (consolidated texts on boe.es read 2 Dec 2026)
State scale and coefficients (Ley 29/1987 arts. 21.2, 22) where the community has none of its own; its own kinship
reductions and bonuses:
* Andalucía, Ley 5/2021: art. 28 reduction «Grupo I ... 1.000.000 de euros», «Grupo II ... 1.000.000 euros», «Grupo III
  ... 10.000 euros»; art. 37 own scale (7 % to 26 %); art. 38 coefficients 1,0 / 1,5 / 1,9; art. 39 «bonificación del
  99% en la cuota tributaria derivada de adquisiciones mortis causa» (groups I, II); art. 40 the same inter vivos, with a
  public deed «cuando la base imponible del impuesto sea superior a 5.000 euros».
* Canarias, DLeg 1/2009: art. 20 kinship reductions; art. 24 ter «grupos I, II y III ... bonificación del 99,9 por 100»
  mortis causa; art. 26 sexies groups I, II inter vivos «siempre que la donación se formalice en documento público».
* Castilla y León, DLeg 1/2013: art. 13 reductions topped up to 400.000 euros; arts. 17 bis and 20 bis «bonificación
  del 99 por 100 siempre que el adquirente sea cónyuge, descendiente o adoptado, o ascendiente o adoptante» (gifts: public deed).
* Región de Murcia, DLeg 1/2010: art. 5 scale (31,75 % and 36,50 % in the two top bands); art. 3 Cinco «deducción
  autonómica del 99 %» mortis causa groups I, II; art. 4 inter vivos groups I, II and III with a public deed.
* Cantabria, DLeg 62/2008 art. 8: «bonificación autonómica del 100 por ciento» mortis causa and in gifts, groups I, II.
* La Rioja, Ley 10/2017 arts. 37.2 and 41: «deducción del 99 %» groups I, II (gifts: notarial document).
* Extremadura, DLeg 1/2018: art. 20 «bonificación autonómica del 99 %» mortis causa groups I, II; art. 30 inter vivos
  «99 % ... si la base liquidable es inferior o igual a 300.000 euros. La bonificación será del 50 % para la parte de
  base liquidable que supere los 300.000 euros con el límite de 600.000 euros» (public deed above a base of 10.000).
* Illes Balears, DLeg 1/2014: art. 36 «bonificación del 100% sobre la cuota íntegra corregida» mortis causa and
  art. 54.1 «deducción del 100% sobre la cuota líquida» inter vivos, groups I, II.
* Castilla-La Mancha, Ley 8/2013: art. 17 (mortis causa, groups I, II: 100 % below a base of 175.000, 95 %, 90 %, 85 %,
  80 % from 300.000); art. 17 bis (inter vivos: 95 % below 120.000, 90 %, 85 % from 240.000), art. 18.3 public deed.
* Galicia, DLeg 1/2011: art. 6 Dos reductions (group I 1.000.000 plus 100.000 a year under 21, limit 1.500.000; group
  II 1.000.000; group III 25.000); art. 9 a) scale 5 % to 18 % mortis causa groups I, II; art. 9 b) 5 / 7 / 9 % for
  gifts to groups I, II «y la donación se formalice en escritura pública»; art. 9 c) the state scale for groups III,
  IV; art. 10 coefficients; art. 11 «deducción del 99 %» mortis causa group I.
* Asturias, DLeg 2/2014: art. 17 reduction of groups I, II «será de 300.000 euros»; art. 21.1 general scale (31,25 %
  and 36,50 % at the top), 21.2 scale for successions of groups I, II (21,25 % to 36,50 %), 21.3 scale for gifts to
  groups I, II in a public document (2 % to 36,50 %); art. 22 coefficient 0,0000 for group I mortis causa.
* Aragón, DLeg 1/2005: art. 131-5 reduction of 100 % for spouse, ascendants and descendants, all reductions together
  not above 500.000 euros; art. 132-6 «bonificación del 99 por 100» for gifts to group II «siempre y cuando la base
  imponible sea igual o inferior a 500.000 euros».
The key transfers[].publicDeed states the deed. Reductions other than kinship, the recipient's prior wealth above the
first class and earlier gifts are not assessed.
Groups III and IV and Aragón's group I (consolidated texts on boe.es, read 2 Dec 2026):
* Cantabria, DLeg 62/2008: art. 5 A) 1 reductions mortis causa (group I 50.000 euros plus 5.000 for each year under
  21; group II 50.000; group III «Colaterales de segundo grado por consanguinidad: 25.000 euros. Resto de grupo III:
  8.000 euros»; group IV none); art. 6.1 scale (the state's figures); art. 7 coefficients 1,5882 and 2,0000; art. 8.1
  «bonificación autonómica del 50 por ciento en las adquisiciones "mortis causa" para los colaterales de segundo
  grado por consanguinidad del Grupo III».
* Illes Balears, DLeg 1/2014: art. 21 reductions (group III 8.000, group IV 1.000); arts. 33.1 and 51 scale (7,65 %
  to 34 % on bands of 8.000 euros); art. 34 coefficients mortis causa 1,2706 (group III collaterals by consanguinity)
  and 1,7000 (group IV); art. 52 coefficients inter vivos 1,5882 and 2,0000; art. 36 bis mortis causa «colaterales
  de segundo o tercer grado por consanguinidad ... y no concurran con descendientes o adoptados del causante ...
  bonificación del 60% ... Para el resto de sujetos pasivos del citado grupo III ... 35%»: whether descendants
  concur is not an input and 35 % is applied; art. 54.2 inter vivos «deducción del 60%» for those collaterals.
* Aragón, DLeg 1/2005: art. 131-5 (descendants under 21 as well: 100 % up to 500.000 euros with the other
  reductions); art. 131-9 «para los hermanos del causante se fija ... en 15.000 euros»; arts. 131-12 and 132-9
  «bonificación del 99 %» for group I, mortis causa and inter vivos; groups III and IV otherwise on the state rules.
A sibling is the collateral of the second degree; a niece or nephew is of the third (group III, by consanguinity);
other relatives and strangers are taken in group IV. -/
def isdBalearsRows : List (Int × Int × Int) :=
  [(0, 0, 765), (800000, 61200, 850), (1600000, 129200, 935), (2400000, 204000, 1020), (3200000, 285600, 1105),
   (4000000, 374000, 1190), (4800000, 469200, 1275), (5600000, 571200, 1360), (6400000, 680000, 1445),
   (7200000, 795600, 1530), (8000000, 918000, 1615), (12000000, 1564000, 1870), (16000000, 2312000, 2125),
   (24000000, 4012000, 2550), (40000000, 8092000, 2975), (80000000, 19992000, 3400)]
def isdGaliciaSuccRows : List (Int × Int × Int) :=
  [(0, 0, 500), (5000000, 250000, 700), (12500000, 775000, 900), (30000000, 2350000, 1100),
   (80000000, 7850000, 1500), (160000000, 19850000, 1800)]
def isdGaliciaGiftRows : List (Int × Int × Int) := [(0, 0, 500), (20000000, 1000000, 700), (60000000, 3800000, 900)]
def isdAsturiasRows : List (Int × Int × Int) :=
  [(0, 0, 765), (800000, 61200, 850), (1600000, 129200, 935), (2400000, 204000, 1020), (3200000, 285600, 1105),
   (4000000, 374000, 1190), (4800000, 469200, 1275), (5600000, 571200, 1360), (6400000, 680000, 1445),
   (7200000, 795600, 1530), (8000000, 918000, 1615), (12000000, 1564000, 1870), (16000000, 2312000, 2125),
   (24000000, 4012000, 2550), (40000000, 8092000, 3125), (80000000, 20592000, 3650)]
def isdAsturiasSuccRows : List (Int × Int × Int) :=
  [(0, 0, 2125), (5600000, 1190000, 2550), (21600000, 5270000, 3125), (61600000, 17770000, 3650)]
def isdAsturiasGiftRows : List (Int × Int × Int) :=
  [(0, 0, 200), (15000000, 300000, 1500), (30000000, 2550000, 2500), (45000000, 6300000, 3000), (60000000, 10800000, 3650)]
def isdStateRows : List (Int × Int × Int) :=
  [(0, 0, 765), (799346, 61150, 850), (1598091, 129043, 935), (2396836, 203726, 1020), (3195581, 285198, 1105),
   (3994326, 373459, 1190), (4793072, 468510, 1275), (5591817, 570350, 1360), (6390562, 678979, 1445),
   (7189307, 794398, 1530), (7988052, 916606, 1615), (11975767, 1560622, 1870), (15963483, 2306325, 2125),
   (23938913, 4001104, 2550), (39877754, 8065508, 2975), (79755508, 19929140, 3400)]
def isdMurciaRows : List (Int × Int × Int) :=
  (isdStateRows.take 14) ++ [(39877754, 8065508, 3175), (79755508, 20726695, 3650)]
def isdAndaluciaRows : List (Int × Int × Int) :=
  [(0, 0, 700), (800000, 56000, 800), (1500000, 112000, 1000), (3000000, 262000, 1200), (5000000, 502000, 1400),
   (7000000, 782000, 1600), (10000000, 1262000, 1800), (15000000, 2162000, 2000), (20000000, 3162000, 2200),
   (40000000, 7562000, 2400), (80000000, 17162000, 2600)]

/-- Cuota íntegra in cents x BP for a base in cents on a printed scale (limit, cuota, rate in bp). -/
def rowsTicks (rows : List (Int × Int × Int)) (cents : Int) : Int :=
  let c := pos cents
  let row := rows.foldl (fun chosen r => if r.1 ≤ c then r else chosen) (0, 0, 0)
  row.2.1 * BP + (c - row.1) * row.2.2

def reg26 (r : String) : Nat :=
  if ["Andalucía", "Andalucia", "AN"].contains r then 1
  else if ["Canarias", "Islas Canarias", "CN"].contains r then 2
  else if ["Castilla y León", "Castilla y Leon", "CL"].contains r then 3
  else if ["Murcia", "Región de Murcia", "Region de Murcia", "MC"].contains r then 4
  else if ["Cantabria", "CB"].contains r then 5
  else if ["La Rioja", "Rioja", "RI"].contains r then 6
  else if ["Extremadura", "EX"].contains r then 7
  else if ["Illes Balears", "Islas Baleares", "Baleares", "Balears", "IB"].contains r then 8
  else if ["Castilla-La Mancha", "Castilla La Mancha", "CM"].contains r then 9
  else if ["Galicia", "GA"].contains r then 10
  else if ["Asturias", "Principado de Asturias", "AS"].contains r then 11
  else if ["Aragón", "Aragon", "AR"].contains r then 12
  else 0

/-- Ley 29/1987 art. 20.2 a), in cents. -/
def stateReductionCents (t : Transfer) : Int :=
  let gr := grupo t
  if gr == 1 then min 4785859 (1595687 + 399072 * (21 - (t.recipientAge : Int)))
  else if gr == 2 then 1595687
  else if gr == 3 then 799346
  else 0

def reg26ReductionCents (reg : Nat) (t : Transfer) : Int :=
  if t.kind != .inheritance then 0 else
  let gr := grupo t
  let age : Int := t.recipientAge
  if reg == 1 then (if gr ≤ 2 then 100000000 else if gr == 3 then 1000000 else 0)
  else if reg == 2 then
    (if gr == 1 then (if age < 10 then 13865000 else if age < 15 then 9215000 else if age < 18 then 5765000 else 4040000)
     else if gr == 2 then (if t.relation == .spouse then 4040000 else if t.relation == .child then 2312500 else 1850000)
     else if gr == 3 then 930000 else 0)
  else if reg == 3 then (if gr ≤ 2 then 40000000 else stateReductionCents t)
  else if reg == 5 then
    (if gr == 1 then 5000000 + 500000 * (21 - age) else if gr == 2 then 5000000
     else if gr == 3 then (if t.relation == .sibling then 2500000 else 800000) else 0)
  else if reg == 8 then
    (if gr == 1 then min 5000000 (2500000 + 625000 * (21 - age)) else if gr == 2 then 2500000
     else if gr == 3 then 800000 else 100000)
  else if reg == 10 then
    (if gr == 1 then min 150000000 (100000000 + 10000000 * (21 - age)) else if gr == 2 then 100000000
     else if gr == 3 then 2500000 else 0)
  else if reg == 11 then (if gr ≤ 2 then 30000000 else stateReductionCents t)
  else if reg == 12 then (if gr ≤ 2 then 50000000 else if t.relation == .sibling then 1500000 else stateReductionCents t)
  else stateReductionCents t

def reg26Covers (reg : Nat) (t : Transfer) : Bool :=
  (t.kind == .gift || t.kind == .inheritance) && reg != 0

/-- The kinship bonus in thousandths of the cuota. -/
def reg26BonusPm (reg : Nat) (t : Transfer) (deed : Bool) (liq : Int) : Int :=
  let gr := grupo t
  let inh := t.kind == .inheritance
  if reg == 1 then (if gr ≤ 2 && (inh || deed || t.statutoryValue ≤ 5000) then 990 else 0)
  else if reg == 2 then (if inh then (if gr ≤ 3 then 999 else 0) else (if gr ≤ 2 && deed then 999 else 0))
  else if reg == 3 then (if gr ≤ 2 && (inh || deed) then 990 else 0)
  else if reg == 4 then (if inh then (if gr ≤ 2 then 990 else 0) else (if gr ≤ 3 && deed then 990 else 0))
  else if reg == 5 then (if gr ≤ 2 then 1000 else if inh && t.relation == .sibling then 500 else 0)
  else if reg == 6 then (if gr ≤ 2 && (inh || deed) then 990 else 0)
  else if reg == 7 then (if gr ≤ 2 && inh then 990 else 0)
  else if reg == 8 then (if gr ≤ 2 then 1000 else if gr == 3 then (if inh then 350 else 600) else 0)
  else if reg == 9 then
    (if gr > 2 then 0
     else if inh then (if liq < 17500000 then 1000 else if liq < 22500000 then 950 else if liq < 27500000 then 900
       else if liq < 30000000 then 850 else 800)
     else if deed then (if liq < 12000000 then 950 else if liq < 24000000 then 900 else 850) else 0)
  else if reg == 10 then (if inh && gr == 1 then 990 else 0)
  else if reg == 12 then (if gr == 1 then 990 else if !inh && gr == 2 && t.statutoryValue ≤ 500000 then 990 else 0)
  else 0

/-- Tax in euros on one transfer. -/
def reg26Due (reg : Nat) (t : Transfer) (deed : Bool) : Int :=
  let liq := pos (pos t.statutoryValue * 100 - reg26ReductionCents reg t)
  let gr := grupo t
  let inh := t.kind == .inheritance
  let rows := if reg == 1 then isdAndaluciaRows else if reg == 4 then isdMurciaRows
    else if reg == 10 then (if gr > 2 then isdStateRows else if !inh && deed then isdGaliciaGiftRows else isdGaliciaSuccRows)
    else if reg == 11 then (if gr > 2 then isdAsturiasRows else if inh then isdAsturiasSuccRows
      else if deed then isdAsturiasGiftRows else isdAsturiasRows)
    else if reg == 8 then isdBalearsRows
    else isdStateRows
  let cf : Int := if reg == 1 then (if gr ≤ 2 then 10000 else if gr == 3 then 15000 else 19000)
    else if reg == 11 && inh && gr == 1 then 0
    else if reg == 8 && inh && gr == 3 then 12706 else if reg == 8 && inh && gr == 4 then 17000 else coef t
  let ticks := rowsTicks rows liq
  if reg == 7 && t.kind == .gift && gr ≤ 2 && liq > 0 && (deed || t.statutoryValue ≤ 10000) then
    let a := min liq 30000000
    let b := pos (min liq 60000000 - 30000000)
    divR .down (ticks * cf * (1000 * liq - 990 * a - 500 * b)) (100 * BP * BP * 1000 * liq)
  else divR .down (ticks * cf * (1000 - reg26BonusPm reg t deed liq)) (100 * BP * BP * 1000)

def reg26Statute (reg : Nat) : String :=
  if reg == 1 then "Andalucía Ley 5/2021 arts. 28, 37, 38, 39, 40"
  else if reg == 2 then "Canarias DLeg 1/2009 arts. 20, 24 ter, 26 sexies; Ley 29/1987 arts. 21.2, 22"
  else if reg == 3 then "Castilla y León DLeg 1/2013 arts. 13, 17 bis, 20 bis; Ley 29/1987 arts. 20.2 a), 21.2, 22"
  else if reg == 4 then "Región de Murcia DLeg 1/2010 arts. 3 Cinco, 4, 5; Ley 29/1987 arts. 20.2 a), 22"
  else if reg == 5 then "Cantabria DLeg 62/2008 arts. 5 A) 1, 6.1, 7, 8.1 y 8.3"
  else if reg == 6 then "La Rioja Ley 10/2017 arts. 37.2, 41; Ley 29/1987 arts. 20.2 a), 21.2, 22"
  else if reg == 7 then "Extremadura DLeg 1/2018 arts. 20, 30; Ley 29/1987 arts. 20.2 a), 21.2, 22"
  else if reg == 8 then "Illes Balears DLeg 1/2014 arts. 21, 33, 34, 36, 36 bis, 51, 52, 54"
  else if reg == 10 then "Galicia DLeg 1/2011 arts. 6 Dos, 9, 10, 11"
  else if reg == 11 then "Asturias DLeg 2/2014 arts. 17, 21, 22; Ley 29/1987 arts. 20.2 a), 22"
  else if reg == 12 then "Aragón DLeg 1/2005 arts. 131-5, 131-9, 131-12, 132-6, 132-9; Ley 29/1987 arts. 20.2 a), 21.2, 22"
  else "Castilla-La Mancha Ley 8/2013 arts. 17, 17 bis, 18; Ley 29/1987 arts. 20.2 a), 21.2, 22"

def bonusRegionApplies (g : CanonGlobal) : Bool :=
  g.entity == .household && g.year == 2026 && !g.transfers.isEmpty && reg26 (isdRegion g) != 0 &&
  g.transfers.all (fun t => reg26Covers (reg26 (isdRegion g)) t)

def bonusRegionCharges26 (g : CanonGlobal) : List Charge :=
  let reg := reg26 (isdRegion g)
  let js := (TaxKernel.K.«transfers».arr g.raw).toList
  (g.transfers.zipIdx.filter fun (t, _) => t.relation != .charity).map fun (t, i) =>
    let deed := TaxKernel.K.«publicDeed».bool (js.getD i Lean.Json.null)
    charge .estate (if t.kind == .inheritance then "Impuesto sobre Sucesiones" else "Impuesto sobre Donaciones") t.statutoryValue
      (fun v => pos (v - reg26ReductionCents reg t / 100)) (fun _ => reg26Due reg t deed)
      (event := s!"{if t.kind == .gift then "gift" else "inheritance"} {i + 1}") (level := .state) (statute := reg26Statute reg)

def nonMadridIsdUnsupported (g : CanonGlobal) : Bool :=
  let r := isdRegion g
  !g.transfers.isEmpty && r != "" && r != "Madrid" && r != "Comunidad de Madrid" && !cataloniaGiftFacts25 g && (cataloniaSpouseInheritance? g).isNone &&
    !regionalGiftApplies g && !bonusRegionApplies g && !catInhApplies g

-- Ley 22/2009 art. 32 & Ley 29/1987: regional ISD competence follows residence; non-Madrid regions never fall back to DLeg Madrid 1/2010
def isdCharges (g : CanonGlobal) : List Charge :=
  if let some spouse := cataloniaSpouseInheritance? g then [spouse]
  else if cataloniaGiftFacts25 g then cataloniaGiftCharges25 g
  else if regionalGiftApplies g then regionalGiftCharges26 g
  else if catInhApplies g then catInhCharges26 g
  else if bonusRegionApplies g then bonusRegionCharges26 g
  else if nonMadridIsdUnsupported g then []
  else isdMadridCharges g

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4200 Patrimonio (Madrid) + ITSGF", covers := [.wealth],
     run := fun args g prev =>
       wealthCharges g },
   { name := "4300 Sucesiones y Donaciones (Madrid)", covers := [.estate],
     run := fun args g prev =>
       isdCharges g }]

def absent : List Absent :=
  []

def notes : List String :=
  ["ES 4200/4300: household resident in the Comunidad de Madrid (default when region is omitted, applying DLeg Madrid 1/2010 arts. 21-25 including 99% group I-II bonificación)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if !g.assets.isEmpty then ["IP/ITSGF2025/2026: the income limit requires wealthIncomeTaxBase/wealthIncomeTaxQuota and all income-producing assets (listedShares or wealthCapAllIncomeProducing=true); missing facts yield uncapped amounts; joint-filing proration, non-income-producing asset exclusions, foreign credits and exempt business holdings not modelled; pensionFund represents qualifying exempt plan rights; assets must supply statutory valuations and attributable debts; other years retain prior wealth computation"] else [])
  ++ (if cataloniaGiftFacts25 g then ["4300 applies the explicitly selected Catalonia2025 gift rules; static Madrid notes describe the default branch. esGiftHomeReliefEligible/esGiftBusinessSharesReliefEligible assert statutory eligibility and future maintenance; no lifetime accumulation, foreign credits, other reliefs, multiple acquisitions or later ownership consolidation. Nondisabled first-home cap EUR60000; qualifying ordinary business shares only, not97%labor-company treatment."] else if (madridCashPairDue? g).isSome then [] else if !g.transfers.isEmpty then ["ISD: patrimonio preexistente taken in the lowest band (coefficient 1,00 / 1,5882 / 2,00); gift accumulation not applied. For two ordinary same-year Madrid cash gifts, the later transfer's prior must identify the same-donor history; common relation, value or recipient alone does not establish it (LISD art. 30). Business and home reductions (Madrid arts. 21-22) not applied; other relatives taken in Grupo IV"] else [])
  ++ (if (p16esDated g).any (fun (t, d) => t.relation != .charity && p17esUndated t d) then ["4300 ISD Madrid art. 25: a group III transfer (sibling, niece or nephew) has no \"date\"; the bonificación was 25 % to 30.6.2025 and 50 % from 1.7.2025 (Ley 2/2025): not charged (grade C)"] else [])
  ++ (if (cataloniaSpouseInheritance? g).isSome then ["4300 Catalonia: esCataloniaOrdinarySoleSpouseInheritance confirms Catalan competence, sole full ownership, complete net assessed acquisition, and no other reductions, accumulated transfers or tax credits. homeValue is the qualifying portion only; positive homeValue additionally requires esDecedentHomeMaintenanceConfirmed (arts. 631-18/19). Whole euros are reported after the spouse rebate."] else [])
  ++ (if nonMadridIsdUnsupported g then ["4300 ISD: non-Madrid regional rules outside the qualified Catalan spouse inheritance, the 2025 Catalan gift profiles and the 2026 gift tariffs of Cataluña and the Comunitat Valenciana are not modelled; Madrid DLeg 1/2010 is not applied"] else [])
  ++ (if bonusRegionApplies g && (cataloniaSpouseInheritance? g).isNone && !cataloniaGiftFacts25 g && !regionalGiftApplies g then ["4300 (2026, " ++ reg26Statute (reg26 (isdRegion g)) ++ "): kinship reduction, scale, first-class coefficient and the kinship bonus (transfers[].publicDeed where a deed is required); other reductions, prior wealth above the first class, earlier gifts and the remaining bonus conditions are not assessed"] else [])
  ++ (if regionalGiftApplies g then ["4300 gift (Cataluña / Comunitat Valenciana 2026): tariff, multiplier and, with transfers[].publicDeed, the reduced tariff or the 99 % bonus; reductions of the base, accumulation of earlier gifts and the bonus conditions other than the deed are not assessed"] else [])

-- IP: base 1 000 000 (shares 1 700 000 less the mínimo): 2 506,86 + 331 500,25 x 0,9 % = 5 490,36
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ip.gross [{ kind := .listedShares, value := 1700000 }] == 5490
#guard ipDue [{ kind := .listedShares, value := 1700000 }] == 0
#guard ip.base [{ kind := .home, value := 1000000 }] == 0
-- ITSGF: shares 5 000 000, base 4 300 000: 1 300 000 x 1,7 %
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard itsgfDue [{ kind := .listedShares, value := 5000000 }] == 22100
#guard itsgfDue [{ kind := .home, value := 1000000 }, { kind := .listedShares, value := 3000000 }] == 0
-- ISD: child of 30 inheriting 300 000: base 284 000, cuota 51 350,98, 99 % bonificación
#guard isdBase { kind := .inheritance, relation := .child, value := 300000, recipientAge := 30 } == 284000
#guard let d := isdDue { kind := .inheritance, relation := .child, value := 300000, recipientAge := 30 }; 512 ≤ d && d ≤ 515
#guard isdBase { kind := .inheritance, relation := .child, value := 300000, recipientAge := 15 } == 260000
-- sibling inheriting 100 000: base 92 000, cuota 11 117,0 x 1,5882 = 17 656, less 50 %
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard let d := isdDue { kind := .inheritance, relation := .sibling, value := 100000 }; 8825 ≤ d && d ≤ 8830
#guard isdDue { kind := .gift, relation := .unrelated, value := 1000 } == 0
#guard isdDueOn { kind := .inheritance, value := 300000, relation := .sibling } "" == isdDue { kind := .inheritance, value := 300000, relation := .sibling }
#guard isdDueOn { kind := .inheritance, value := 300000, relation := .sibling } "2025-07-01" == isdDue { kind := .inheritance, value := 300000, relation := .sibling }
#guard isdDueOn { kind := .inheritance, value := 300000, relation := .sibling } "2025-06-30" > isdDue { kind := .inheritance, value := 300000, relation := .sibling }
#guard isdDueOn { kind := .inheritance, value := 300000, relation := .child } "2025-02-01" == isdDue { kind := .inheritance, value := 300000, relation := .child }
#guard bonifBpOn { kind := .gift, value := 300000, relation := .nieceNephew } "2025-03-15" == 2500
-- 2025 fix (2026-11-22): art. 25.2 a) (base <= 1.000 euros, 100 %) only from 1.7.2025
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard isdDueOn { kind := .gift, relation := .unrelated, value := 1000 } "2025-07-01" == 0
#guard isdDueOn { kind := .gift, relation := .unrelated, value := 1000 } "" == 0
#guard isdDueOn { kind := .gift, relation := .unrelated, value := 1000 } "2025-06-30" == 153
#guard isdDueOn { kind := .gift, relation := .unrelated, value := 1000 } "2025-06-30" > 0
#guard isdDueOn { kind := .gift, relation := .unrelated, value := 1001 } "2025-07-01" > 0
#guard isdDueOn { kind := .gift, relation := .nieceNephew, value := 800 } "2025-03-15" == (divR .down (isdScale.tax {} 800 * 15882) BP) - divR .down ((divR .down (isdScale.tax {} 800 * 15882) BP) * 2500) BP
#guard isdDueOn { kind := .inheritance, relation := .unrelated, value := 1000 } "2025-03-15" == isdDueOn { kind := .inheritance, relation := .unrelated, value := 1000 } "2025-09-15"
#guard p17esUndated { kind := .inheritance, value := 300000, relation := .sibling } ""
#guard !p17esUndated { kind := .inheritance, value := 300000, relation := .sibling } "2025-06-30"
#guard !p17esUndated { kind := .inheritance, value := 300000, relation := .child, recipientAge := 30 } ""

-- Statutory ITSGF example: EUR5m shares, EUR700k allowance, EUR1.3m at1.7%.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard madridQuotas25 5000000 0 0 false == (2210000, 0)
-- Zero IRPF base/quota: at most80% reduction, EUR4420 retained and paid as IP after Madrid's rebate.
#guard madridQuotas25 5000000 0 0 true == (442000, 0)
#guard madridQuotas25 3700000 0 0 true == (0, 0)
#guard wealthNet25 [{ kind := .home, value := 1000000, debt := 600000 }] == 280000
#guard wealthNet25 [{ kind := .pensionFund, value := 500000, debt := 100000 }] == 0

end EsGlobal.Wealth
