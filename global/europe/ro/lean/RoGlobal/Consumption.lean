import RoGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Romania 2025: taxa pe valoarea adăugată (5111) in two rate periods; excises not reached (5121)

Sources: Codul fiscal (Legea nr. 227/2015), legislatie.just.ro `Public/DetaliiDocument/171282`, the consolidated
text as captured by the Internet Archive on 2025-05-02 (`ro/law/cf_wb20250502.html`, in force before 1 August 2025)
and on 2025-11-25 (`ro/law/cf_wb20251125.html`, art. 291 marked "(la 01-08-2025" as amended by Legea nr. 141 din
25 iulie 2025, art. II pct. 42, MO nr. 699 din 25 iulie 2025); sha256 in `law/SHA256SUMS`.
* **Art. 291 (1)** to 31 July 2025: "b) 19% începând cu data de 1 ianuarie 2017"; **(2)** "Cota redusă de 9%":
  c) "livrarea de medicamente de uz uman și veterinar"; e) "alimente, inclusiv băuturi, destinate consumului uman ...
  cu excepția: 1. băuturilor alcoolice; 2. băuturilor nealcoolice care se încadrează la codul NC 2202; 3. alimentelor
  cu zahăr adăugat ..." (wording of Legea 254/2024 from 1.1.2025); i) "serviciile de alimentare cu apă și de
  canalizare"; j) "cazarea în cadrul sectorului hotelier"; k) "serviciile de restaurant și de catering, cu excepția
  băuturilor alcoolice ..."; **(3)** "Cota redusă de 5%": a) "livrarea de manuale școlare, cărți, ziare și reviste".
* **Art. 291 (1)** from 1 August 2025 (Legea 141/2025): "nivelul acesteia este 21%"; **(2)** "Cota redusă de 11%":
  a) medicines for human use, b) food (same exceptions, plus food supplements), c) water and sewerage, g) "manuale
  școlare, cărți, ziare și reviste", h) access to museums and monuments, m) hotel accommodation, n) restaurant and
  catering services; the 5 % rate of (3) is repealed (Legea 141/2025 art. II pct. 43).
* Kernel 2.1 `DatedVat`: a dated line goes to its period; an undated basket is split 212/365 (19 %) and 153/365 (21 %).
-/

namespace RoGlobal.Consumption
open TaxKernel TaxKernel.Global

/-- Codul fiscal art. 291 to 31 July 2025: 19 %, 9 % (2), 5 % (3). -/
def vat1 : Vat :=
  { proRataStepBp := 100,  -- Codul fiscal art. 300 alin. (8): "Pro rata definitivă se determină procentual și se rotunjește până la cifra unităților imediat următoare." (OWN1, 2026-11-29)
    name := "Taxa pe valoarea adăugată", standard := 1900, reduced := 900, reduced2 := 500,
    classOf := fun gd => match gd with
      | .food | .water | .medicines | .hotels | .restaurants => .reduced
      | .books | .newspapers => .reduced2
      | .health | .education | .financial | .insurance | .rent => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat1_valid : TaxKernel.Global.Vat.wf vat1 = true := by decide

/-- Codul fiscal art. 291 from 1 August 2025 (Legea 141/2025 art. II pct. 42): 21 %, 11 %. -/
def vat2 : Vat :=
  { proRataStepBp := 100,  -- Codul fiscal art. 300 alin. (8): "Pro rata definitivă se determină procentual și se rotunjește până la cifra unităților imediat următoare." (roVat26 uses vat2) (OWN1, 2026-11-29)
    name := "Taxa pe valoarea adăugată", standard := 2100, reduced := 1100,
    classOf := fun gd => match gd with
      | .food | .water | .medicines | .hotels | .restaurants | .books | .newspapers => .reduced
      | .health | .education | .financial | .insurance | .rent => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat2_valid : TaxKernel.Global.Vat.wf vat2 = true := by decide

def roVat : DatedVat :=
  { periods := [{ vat := vat1, statute := "Codul fiscal art. 291 (1) b) 19 %, (2) 9 %, (3) 5 % (to 31.7.2025)" },
                { start := some (TaxKernel.Global.CalDay.ymd 2025 8 1), vat := vat2, statute := "Codul fiscal art. 291 (1) 21 %, (2) 11 % (Legea 141/2025, from 1.8.2025)" }],
    undatedSupplies := .split }

/-- An explicit valid domestic small-enterprise VAT status, effective for every represented supply.
The caller establishes registration/election, domestic establishment and eligibility; absent/false retains
ordinary VAT treatment. It is not inferred from turnover alone. -/
def smallEnterprise (g : CanonGlobal) : Bool :=
  g.entity == .company && TaxKernel.K.«vatSmallEnterprise».bool (g.raw.getObjValD TaxKernel.K.«company».name) false

/-- Art. 310: <300000 RON before 1 September 2025; <=395000 thereafter (OG 22/2025 art. I(11)).
Official texts: legislatie.just.ro/Public/DetaliiDocument/171282, held law/cf_wb20250502.txt and
law/cf_wb20251125.txt. Registration/cancellation timing is a supplied status; crossing periods are unresolved. -/
def smallEnterpriseNeedsFacts (g : CanonGlobal) : Bool :=
  if !smallEnterprise g then false else
  let dated := g.str? "date"
  if g.year ≥ 2026 then decide (g.company.turnover > 395000) else
  match dated with
  | some date => if date < "2025-09-01" then decide (g.company.turnover ≥ 300000)
                 else decide (g.company.turnover > 395000)
  | none => decide (g.company.turnover ≥ 300000)

/-- The ceiling of art. 310 (1) that the line is measured against: 395 000 lei from 1 September 2025 (OG 22/2025
art. I pct. 11) and in 2026; 300 000 lei for a line dated before 1 September 2025 or an undated 2025 line. -/
def smallEnterpriseLimit (g : CanonGlobal) : Int :=
  if g.year ≥ 2026 then 395000 else
  match g.str? "date" with
  | some date => if date < "2025-09-01" then 300000 else 395000
  | none => 300000

/-- f29 correction (2026-11-26): over the ceiling the special scheme ends; it never leaves the company without VAT.
Codul fiscal art. 310 (6) as in force from 1.9.2025 (held `ro/law/cf_wb20251125.txt`): "Regimul normal de taxare se
aplică din data depășirii plafonului prevăzut la alin. (1), începând cu tranzacția care conduce la depășirea
plafonului." Before 1.9.2025 (held `cf_wb20250502.txt`): registration is due within 10 days of "prima zi a lunii
calendaristice următoare celei în care plafonul a fost atins ori depășit" and "Regimul special de scutire se aplică
până la data înregistrării în scopuri de TVA". With an annual total only, the supplies under ordinary VAT are taken
as the turnover above the ceiling (supplies and inputs scaled by that share): from 1.9.2025 a lower bound by at most
the crossing supply; before, an upper bound (supplies between the crossing and the registration stay exempt). -/
def overCeiling (g : CanonGlobal) : CanonGlobal :=
  let t := g.company.turnover
  let l := smallEnterpriseLimit g
  let sc := fun (ss : List Supply) => ss.map fun (s : Supply) => { s with net := divR .down (s.net * (t - l)) t }
  { g with company := { g.company with sales := sc g.company.sales, inputs := sc g.company.inputs } }

def businessVatCharges (dv : DatedVat) (g : CanonGlobal) : List Charge :=
  if !smallEnterprise g then dv.businessCharges g else
  if smallEnterpriseNeedsFacts g then
    let over : DatedVat := { dv with periods := dv.periods.map (fun (p : VatPeriod) =>
      { p with statute := p.statute ++ "; Codul fiscal art. 310 (6): ceiling passed, ordinary VAT from the crossing transaction, taken as the turnover above the ceiling (annual total)" }) }
    over.businessCharges (overCeiling g)
  else
  let exempt : DatedVat := { dv with periods := dv.periods.map (fun (p : VatPeriod) =>
    { p with vat := { p.vat with threshold := g.company.turnover }, statute := p.statute ++ "; Codul fiscal art. 310 (1), (3), (10): valid domestic small-enterprise status; no output VAT or input deduction" }) }
  exempt.businessCharges g

set_option linter.unusedVariables false in
/-- 2025 fix (builder 5, research reviewer I2 c2025/ro.json entry 2): accize armonizate, Codul fiscal art. 342 (1)
(romania-law lege/2015/227/art-342.md): the levels in lei of the MF table 1 for 1.1.2025 and (art. 342 as amended in
2025) from 1.8.2025: beer 4,82 -> 5,30 lei/hl/grad Plato, still wine 0 -> 10 lei/hl (2025 fix, builder 5, errata reviewer L2 ro 2: the MF table 1.8.2025), ethyl alcohol 4 833,46 -> 5 316,81 lei/hl pure
alcohol, unleaded petrol 2 528,76 -> 2 781,64 and diesel 2 317,59 -> 2 549,35 lei/1 000 l (A to 31.7, B from 1.8).
Dated rules (validTo exclusive); beer by the line's platoBp. Ordinary cigarettes use the three 2025 periods below (art. 343; MF Orders 265/2024 and 485/2025;
Law 141/2025 art. V(2)). Other tobacco, sparkling wine, intermediates, small producers and heating fuels remain grade C. -/
def acc25 : List ExciseRule :=
  -- Ordinary duty-paid cigarettes, Codul fiscal art. 343(2), (4)-(6), Annex 1 item 6.
  -- Official text: https://legislatie.just.ro/Public/DetaliiDocument/171282
  -- Specific: Order 265/2024 art. 1, Order 485/2025 art. 1, Law 141/2025 art. V(2).
  -- Total minima: MF tables tabel1_regimaccize27112024.pdf / tabel1_regimaccize01082025.pdf.
  -- Consumer amount is the declared tax-inclusive retail selling price, art. 343(8)-(11).
  [{ good := .cigarettes, name := "Acciza (țigarete)", perUnitNum := 54381, perUnitDen := 100000,
     adValoremBp := 1100, minNum := 67292, minDen := 100000,
     validFrom := some (TaxKernel.Global.CalDay.ymd 2025 1 1), validTo := some (TaxKernel.Global.CalDay.ymd 2025 4 1),
     statute := "Codul fiscal art. 343(2), (4)c), (5)-(6); Ordinul MF 265/2024 art. 1: 543,81 lei/1000 + 11% preț cu amănuntul, minim 672,92 lei/1000 (anexa 1 pct. 6)" },
   { good := .cigarettes, name := "Acciza (țigarete)", perUnitNum := 56086, perUnitDen := 100000,
     adValoremBp := 1000, minNum := 67292, minDen := 100000,
     validFrom := some (TaxKernel.Global.CalDay.ymd 2025 4 1), validTo := some (TaxKernel.Global.CalDay.ymd 2025 8 1),
     statute := "Codul fiscal art. 343(2), (4)d), (5)-(6); Ordinul MF 485/2025 art. 1: 560,86 lei/1000 + 10% preț cu amănuntul, minim 672,92 lei/1000 (anexa 1 pct. 6)" },
   { good := .cigarettes, name := "Acciza (țigarete)", perUnitNum := 57636, perUnitDen := 100000,
     adValoremBp := 1000, minNum := 70347, minDen := 100000,
     validFrom := some (TaxKernel.Global.CalDay.ymd 2025 8 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 1 1),
     statute := "Codul fiscal art. 343(2), (4)d), (6); Legea 141/2025 art. V(2): 576,360 lei/1000 + 10% preț cu amănuntul, minim 703,47 lei/1000 (anexa 1 pct. 6)" }] ++
  [{ good := .beer, name := "Acciza (bere)", perPlatoNum := 482, perPlatoDen := 10000, validTo := some (TaxKernel.Global.CalDay.ymd 2025 8 1), minAbvBp := 50, statute := "Codul fiscal art. 342 (1), anexa 1 pct. 1: 4,82 lei/hl/grad Plato (MF tabel 1, 1.1.2025)" },
   { good := .wine, name := "Acciza (vinuri liniștite)", validTo := some (TaxKernel.Global.CalDay.ymd 2025 8 1), statute := "Codul fiscal anexa 1 pct. 2.1: vinuri liniștite 0 lei/hl (MF tabel 1, 1.1.2025)" },
   { good := .spirits, name := "Acciza (alcool etilic)", perUnitNum := 483346, perUnitDen := 10000, onPureAlcohol := true, validTo := some (TaxKernel.Global.CalDay.ymd 2025 8 1), statute := "Codul fiscal anexa 1 pct. 5: 4833,46 lei/hl alcool pur (MF tabel 1, 1.1.2025)" },
   { good := .petrol, name := "Acciza (benzină fără plumb)", perUnitNum := 252876, perUnitDen := 100000, validTo := some (TaxKernel.Global.CalDay.ymd 2025 8 1), statute := "Codul fiscal anexa 1 pct. 6: 2528,76 lei/1 000 l (MF tabel 1, 1.1.2025)" },
   { good := .diesel, name := "Acciza (motorină)", perUnitNum := 231759, perUnitDen := 100000, validTo := some (TaxKernel.Global.CalDay.ymd 2025 8 1), statute := "Codul fiscal anexa 1 pct. 7: 2317,59 lei/1 000 l (MF tabel 1, 1.1.2025)" }] ++
  [{ good := .beer, name := "Acciza (bere)", perPlatoNum := 530, perPlatoDen := 10000, validFrom := some (TaxKernel.Global.CalDay.ymd 2025 8 1), minAbvBp := 50, statute := "Codul fiscal art. 342 (1), anexa 1 pct. 1: 5,30 lei/hl/grad Plato (MF tabel 1, from 1.8.2025)" },
   { good := .wine, name := "Acciza (vinuri liniștite)", perUnitNum := 10, perUnitDen := 100, validFrom := some (TaxKernel.Global.CalDay.ymd 2025 8 1), statute := "Codul fiscal anexa 1 pct. 2.1: vinuri liniștite 10 lei/hl (MF tabel 1, from 1.8.2025; 2025 fix, errata reviewer L2 ro 2)" },
   { good := .spirits, name := "Acciza (alcool etilic)", perUnitNum := 531681, perUnitDen := 10000, onPureAlcohol := true, validFrom := some (TaxKernel.Global.CalDay.ymd 2025 8 1), statute := "Codul fiscal anexa 1 pct. 5: 5316,81 lei/hl alcool pur (MF tabel 1, from 1.8.2025)" },
   { good := .petrol, name := "Acciza (benzină fără plumb)", perUnitNum := 278164, perUnitDen := 100000, validFrom := some (TaxKernel.Global.CalDay.ymd 2025 8 1), statute := "Codul fiscal anexa 1 pct. 6: 2781,64 lei/1 000 l (MF tabel 1, from 1.8.2025)" },
   { good := .diesel, name := "Acciza (motorină)", perUnitNum := 254935, perUnitDen := 100000, validFrom := some (TaxKernel.Global.CalDay.ymd 2025 8 1), statute := "Codul fiscal anexa 1 pct. 7: 2549,35 lei/1 000 l (MF tabel 1, from 1.8.2025)" }]

-- 2025 fix: 100 l of still wine, 10 lei/hl from 1.8.2025, 0 before
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (acc25.filter (fun r => r.good == .wine)).map (·.dutyOn { good := .wine, amount := 0, quantity := 100000, abvBp := 1200 } {}) == [0, 10]

/-- Codul fiscal343(2),(4)-(6),Annex1item6; MFOrders265/2024 and485/2025,
Law141/2025V(2). Art342(2) applies Annex1item6 from April1; Law296/2023VI(2) retains672.92 through March31. April-July minimum687.97; August-December703.47.
Keep fractions through addition/comparison and through undated calendar allocation.
https://legislatie.just.ro/Public/DetaliiDocument/171282 -/
def cigaretteNumerator2025 (s : Spend) (specific adv minimum : Int) : Int :=
  max (pos s.quantity * specific + pos s.amount * adv * 10000) (pos s.quantity * minimum)

def cigaretteDue2025 (s : Spend) (x : SpendX) : Int :=
  let jan := cigaretteNumerator2025 s 54381 1100 67292
  let apr := cigaretteNumerator2025 s 56086 1000 68797
  let aug := cigaretteNumerator2025 s 57636 1000 70347
  match dayOfYear? 2025 x.date.text with
  | some day => divR .down (if day < 90 then jan else if day < 212 then apr else aug) 100000000
  | none => divR .down (jan * 90 + apr * 122 + aug * 153) (365 * 100000000)

def cigaretteCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2025 then exciseRuleCharges (acc25.filter (fun r => r.good == .cigarettes)) g else
  ((consumptionX g).filter (fun (s, _) => s.good == .cigarettes)).map fun (s, x) =>
    charge .excise "Acciza (țigarete)" s.quantity id (fun _ => cigaretteDue2025 s x)
      (event := "cigarettes") (bearer := .consumer)
      (statute := "Codul fiscal343(2),(4)-(6),Annex1item6; MF265/2024,MF485/2025,Law141/2025V(2); exactcomponent sum and datedminimum before wholeRON reporting; https://legislatie.just.ro/Public/DetaliiDocument/171282")

def accF : Family :=
  { name := "5121 Accize armonizate (bere, vin, alcool, carburanți)", covers := [.excise],
    run := fun _ g _ => exciseRuleCharges (acc25.filter (fun r => r.good != .cigarettes)) g ++ cigaretteCharges g }

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 TVA (two rate periods)", covers := [.vat],
     run := fun args g prev =>
       roVat.basketCharges g ++ businessVatCharges roVat g },
   accF]

def absent : List Absent :=
  []

def notes : List String := ["RO 5111: art. 291 19/9/5 % to 31 July 2025, 21/11 % from 1 August 2025 (kernel 2.1 DatedVat)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if smallEnterprise g then (if smallEnterpriseNeedsFacts g then ["5111: Codul fiscal art. 310 ceiling reached or exceeded (300 000 lei before 1.9.2025 and for undated 2025 lines, 395 000 lei after): ordinary VAT charged on the turnover above the ceiling (art. 310 (6)); supply dates and the registration date would fix the exact split"] else []) else
    (if g.entity == .company then ["small-business exemption (art. 310: 88 500 euro equivalent, 395 000 lei from 1.9.2025) not applied"] else []))
  ++ (if g.consumption.any (fun s => s.good == .nonAlcoholic) then ["non-alcoholic drinks taken at the standard rate (NC 2202 drinks are excluded from the reduced rate; other drinks are 9 % / 11 %)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .food) then ["food with added sugar of at least 10 g/100 g is excluded from the reduced rate: food taken wholly at 9 % / 11 %"] else [])
  ++ (if g.consumption.any (fun s => s.good == .recreation) then ["access to museums and monuments (9 % / 5 % / 11 %) not separated from recreation (standard)"] else [])
  ++ (if !g.consumption.isEmpty then ["undated basket lines split by days between the 19 % and 21 % periods"] else [])
  ++ (if !g.consumption.isEmpty || g.entity == .company then ["5121 Excise duties: beer (by platoBp), still wine, ethyl alcohol, petrol, diesel and ordinary cigarettes modelled; other tobacco, sparkling wine, intermediates and heating fuels not modelled (grade C)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat1.embedded { good := .clothing, amount := 119 } == 19
#guard vat1.embedded { good := .food, amount := 109 } == 9
#guard vat1.embedded { good := .books, amount := 105 } == 5
#guard vat2.embedded { good := .clothing, amount := 121 } == 21
#guard vat2.embedded { good := .restaurants, amount := 111 } == 11
#guard vat2.embedded { good := .books, amount := 111 } == 11
#guard vat2.embedded { good := .health, amount := 100 } == 0

-- 2025 fix guards (builder 5): 100 l of 12 degree Plato beer 57,84 -> 57 (to 31.7) / 63,60 -> 63 (from 1.8); 1 l spirits at
-- 40 %: 19,33 / 21,26; 100 l petrol 252 / 278; 100 l diesel 231 / 254
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (acc25.filter (·.appliesTo 2025 { good := .beer, amount := 0, quantity := 100000, abvBp := 500 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 7 31)), platoBp := 1200 })).map (·.dutyOn { good := .beer, amount := 0, quantity := 100000, abvBp := 500 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 7 31)), platoBp := 1200 }) == [57]
#guard (acc25.filter (·.appliesTo 2025 { good := .beer, amount := 0, quantity := 100000, abvBp := 500 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 8 1)), platoBp := 1200 })).map (·.dutyOn { good := .beer, amount := 0, quantity := 100000, abvBp := 500 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 8 1)), platoBp := 1200 }) == [63]
#guard (acc25.filter (·.appliesTo 2025 { good := .spirits, amount := 0, quantity := 1000, abvBp := 4000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 3 1)) })).map (·.dutyOn { good := .spirits, amount := 0, quantity := 1000, abvBp := 4000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 3 1)) }) == [19]
#guard (acc25.filter (·.appliesTo 2025 { good := .spirits, amount := 0, quantity := 1000, abvBp := 4000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 9 1)) })).map (·.dutyOn { good := .spirits, amount := 0, quantity := 1000, abvBp := 4000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 9 1)) }) == [21]
#guard (acc25.filter (·.appliesTo 2025 { good := .petrol, amount := 0, quantity := 100000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 3 1)) })).map (·.dutyOn { good := .petrol, amount := 0, quantity := 100000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 3 1)) }) == [252]
#guard (acc25.filter (·.appliesTo 2025 { good := .petrol, amount := 0, quantity := 100000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 9 1)) })).map (·.dutyOn { good := .petrol, amount := 0, quantity := 100000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 9 1)) }) == [278]
#guard (acc25.filter (·.appliesTo 2025 { good := .diesel, amount := 0, quantity := 100000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 3 1)) })).map (·.dutyOn { good := .diesel, amount := 0, quantity := 100000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 3 1)) }) == [231]
#guard (acc25.filter (·.appliesTo 2025 { good := .diesel, amount := 0, quantity := 100000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 9 1)) })).map (·.dutyOn { good := .diesel, amount := 0, quantity := 100000 } { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 9 1)) }) == [254]

-- O3C statute test: Codul fiscal art. 310 alin. (1) (held law/cf_20261211.txt, in force 2026): "nu depășește plafonul de
-- 395.000 lei, poate aplica scutirea de taxă".
-- provenance: statute (Codul fiscal art. 310 alin. (1), in force 2026)
#guard smallEnterpriseLimit { id := "c", year := 2026, household := { id := "c" } } == 395000

end RoGlobal.Consumption
