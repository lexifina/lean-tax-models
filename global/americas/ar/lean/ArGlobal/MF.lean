import ArGlobal.Model
import ArGlobal.CxxConcepts
import ArGlobal.CxxConcepts
import ArGlobal.Y2026.Model
import ArGlobal.CxeConcepts
import ArGlobal.HouseholdConcepts
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# AR: statutory corrections to the household and company lines (cover/MF), 2025 and the 2026 key

Argentina, Ley de Impuesto a las Ganancias (t.o. 2019).

* Household `dividends`: impuesto cedular of 7 % on dividends and profit distributions of Argentine companies to resident individuals (art. 97), withheld by the company.
* Household `interest`: qualifying deposits in Argentine financial institutions are exempt (art. 26 h). Ordinary other interest is second-category income under art. 48 a), taxed at the art. 94 scale; arts. 95 and 96 were repealed from fiscal period 2020 by Ley27.541 art.32. An aggregate paid by a company, individual, fund or other is stacked as nonwage taxable income.
* Company `disposals`: Argentina: every result of a company, including gains on the sale of property and shares, is a ganancia taxed at the corporate rates (LIG art. 2 inc. 2, 73); a net loss is not set off here (specific share losses only offset share gains).
* Company `dividendsReceived`: LIG (t.o. 2019; art. 68 of the held text `lig_actualizado.txt`): dividends are not computable by their recipients in determining their net income.

* Adults' `pension` (MF6): jubilaciones and pensiones are fourth-category income (art. 82 (c)); the deductions of art. 30 (a), (b) and (c) 2 (increment of 3.8 times (a), total 4.8 times (a), with the twelfth) apply as to wages, and the deduccion especifica of eight haberes minimos garantizados per month of the year replaces (a) and (c) when it is larger, for a person whose other net income does not exceed (a) (the Bienes Personales condition is not read; the twelfth is not added to the deduccion especifica: reading). The pension's tax is the person's tax with the pension less the model's tax without it. Annual amounts: ARCA tables 2025 (29.194.257,68) and 2026 (to October, November and December at October's haber).

Taxable rental income in the household and rent records is combined in the pension calculation when the adult's rental share exceeds article 30 (a) and self-employment income is nonnegative. On 2026, property.use must identify a nonresidential letting. Lower rental income, negative self-employment and unclassified 2026 use retain the earlier treatment pending complete pension source review. In these ordinary-pension/rent cases, the special deduction, including the additional twelfth, is limited to qualifying net work/pension income under Decreto 862/2019 Annex article 98.

National monotributo social contributions (OECD2300), both year keys: qualifying enrolled sole self-employed adults, age at least18, without wage or pension income; input selfEmployment is gross annual receipts for the income-only category profile requested by the owner brief. First applicable A..K ceiling; published SIPA plus individual obra social monthly amounts, no adherents, multiplied by12. This is the declared constant-payment snapshot profile, using August2025-January2026 on2025 and February-July2026 on2026, not a calendar-year sum of all published periods. Optional adhesion, qualifying activity/physical parameters, provincial professional coverage, promoted/social regimes, startup/history, other pension exemptions and actual adherents remain outside this input profile. The model does not infer general autonomous contributions above K. Income tax and the impuesto integrado are unchanged in this correction. Official source URLs/versions/SHA256 and original-language words beside every figure: owners/AR/law/MONOTRIBUTO_MODEL_SOURCE_PACKET.json.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace ArGlobal.MF
open TaxKernel TaxKernel.Global Lean

def pct (bp x : Int) : Int := divR .down (bp * x) BP

/-- An adult's wages raised by `d` (the year's own PIT then taxes the amount at its scale). -/
def addWages (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«wages».name (toJson (TaxKernel.K.«wages».int a + d)))) else c.raw }

/-- An adult's self-employment income raised by `d` (for models whose PIT taxes it at the scale). -/
def addSE (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with selfEmployment := a.selfEmployment + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«selfEmployment».name (toJson (TaxKernel.K.«selfEmployment».int a + d)))) else c.raw }

/-- Income tax (the 1100 charges of the year's PIT line) with `prev ++ adds` added to the adults' wages, less with
`prev` alone: the amounts taxed at the scale on top of the income already there. -/
def stackedFrom (m : GlobalModel) (args : List String) (g : CanonGlobal) (fld : String) (prev adds : List (Nat × Int)) : Int :=
  if adds.all (·.2 == 0) then 0 else
  let add := fun (c : HouseholdLine) (p : Nat × Int) => if fld == "selfEmployment" then addSE c p.1 p.2 else addWages c p.1 p.2
  let c0 := prev.foldl add (m.route g)
  jsonIncomeTax (m.pit args (adds.foldl add c0)) - jsonIncomeTax (m.pit args c0)

/-- A household total split between the adults as the kernel splits investment income (half each for a couple). -/
def split (g : CanonGlobal) (x : Int) : List (Nat × Int) :=
  if 2 ≤ g.household.adults.length then [(0, half1 (pos x)), (1, half2 (pos x))] else [(0, pos x)]

/-- Each adult's self-employment income. -/
def seOf (g : CanonGlobal) : List (Nat × Int) := g.household.adults.zipIdx.map fun (a, i) => (i, pos a.selfEmployment)

/-- Who pays a household aggregate (`incomePayers.<k>.payer`: bank, company, government, fund, individual, other;
"" when not given). -/
def payerOf (g : CanonGlobal) (k : String) : String :=
  match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
  | .ok o => (match o.getObjVal? k with
      | .ok f => (match f.getObjVal? TaxKernel.K.«payer».name with | .ok (.str s) => s | _ => "")
      | _ => "")
  | _ => ""

/-- The aggregate is paid by someone other than a bank or the government (a company, an individual, a fund). -/
def otherPayer (g : CanonGlobal) (k : String) : Bool :=
  let p := payerOf g k
  p == "company" || p == "individual" || p == "fund" || p == "other"

/-- The year's own family of that name run on a household aggregate as one more `incomes` record of the kind: the
charges of that record (rates, bands and dates as the family applies them), booked under `event`. -/
def viaRecord (m : GlobalModel) (args : List String) (g : CanonGlobal) (name : String) (k : IncomeKind) (x : Int)
    (event : String) : List Charge :=
  if x ≤ 0 then [] else
  match m.families.find? (·.name == name) with
  | none => []
  | some f =>
    let n := g.incomes.length
    let g' : CanonGlobal := { g with incomes := g.incomes ++ [{ kind := k, amount := x }] }
    -- L057 (reviewer D10): the record's charges by the index the making rule tags (`Charge.record`), not by the event text
    ((f.run args g' []).filter (fun c => c.record == some n)).map fun c => { c with event := event, record := none }

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  (if true then (let x := h.dividends + isum ((g.incomes.filter (·.kind == .dividend)).map (·.amount)); if 0 < x then [charge .pit "Impuesto cedular sobre dividendos (7 %)" x (fun y => pct 10000 (pos y)) (fun y => pct 700 y) (event := "household dividends") (statute := "LIG art. 97 (7 %)")] else []) else [])
  ++ (if true then ((let x := h.interest; if 0 < x && otherPayer g "interest" then (let t := stackedFrom m args g "selfEmployment" [] (split g x); if 0 < t then [flatCharge .pit "Impuesto a las ganancias sobre intereses (escala art. 94)" t (event := "household interest") (statute := "LIG art. 48 a), art. 94 (scale; second-category income stacked on the income already there); arts. 95 and 96 (impuesto cedular) repealed from fiscal period 2020 by Ley 27.541 art. 32; deposits in Argentine financial institutions exempt (art. 26 h)")] else []) else [])) else [])
  ++ (if (m.year == 2025) then (let c := m.route g;
  let n := c.adults.length;
  if c.adults.all (fun a => a.pension ≤ 0) then [] else
  let share := fun (x : Int) (i : Nat) => if n = 1 then x else if i = 0 then half1 x else half2 x;
  let rentTotal := c.rentalIncome + isum ((g.incomes.filter (·.kind == .rent)).map (·.amount));
  let rentalOf := fun (i : Nat) =>
    let r := share rentTotal i;
    if decide (ArTax.mni < r * 100) && ((c.adults[i]?).map (fun a => decide (0 ≤ a.selfEmployment))).getD false
    then r else share c.rentalIncome i;
  let w5 := (c.bool? "w5Contrib").getD true;
  let espec : Int := 2919425768;
  let lowB := fun (j : Nat) (withP : Bool) => ((c.adults[j]?).map (fun a => c.married && decide ((a.wages + a.selfEmployment + (if withP then pos a.pension else 0)) * 100 - ArTax.wageContrib a.wages w5 ≤ ArTax.mni))).getD false;
  let ptp := fun (wages self rental pension : Int) (married : Bool) (kids : Nat) =>
    (let w := wages * 100;
     let p := pos pension * 100;
     let contrib := if w5 then divR .halfUp (ArTax.contribRate * ArTax.sipaBase w) BP else divR .halfUp (ArTax.contribRate * w) BP;
     let net := w - contrib + p + self * 100 + rental * 100;
     let famB := (if married then ArTax.conyuge else 0) + ArTax.hijo * (kids : Int);
     let esp := if 0 < wages ∨ 0 < p then min ArTax.especial2 (pos (w - contrib) + p) else 0;
     let special := esp + (if 0 < wages ∨ 0 < p then divR .down (ArTax.mni + famB + esp) 12 else 0);
     let ordinary := ArTax.mni < rental * 100 ∧ 0 ≤ self;
     let reg := ArTax.mni + famB + (if ordinary then min special (pos (w - contrib) + p) else special);
     let other := pos (w - contrib) + self * 100 + rental * 100;
     let ded := if 0 < p ∧ other ≤ ArTax.mni ∧ ArTax.mni + esp < espec then espec + famB else reg;
     ArTax.sched.tax (Rule.mk .halfUp 1) (pos (net - ded)));
  let rows := c.adults.zip (List.range n);
  let kidsOf := fun (i : Nat) => if i = 0 then c.childrenUnder 18 else 0;
  let withP := sumInts (rows.map fun (a, i) => ptp a.wages a.selfEmployment (rentalOf i) a.pension (lowB (1 - i) true) (kidsOf i));
  let without := sumInts (rows.map fun (a, i) => (ArTax.personTax a.wages a.selfEmployment (rentalOf i) (lowB (1 - i) false) (kidsOf i) w5).1);
  let amt := divR .halfUp withP 100 - divR .halfUp without 100;
  if 0 < amt then [flatCharge .pit "Impuesto a las ganancias: jubilaciones y pensiones (art. 82 c)" amt (event := "pensions") (statute := "LIG art. 82 (c), art. 30 (a), (b), (c) 2 and the deduccion especifica of 8 haberes minimos garantizados (Ley 24.241 art. 125): ARCA, Deduccion especifica mensual acumulada 2025 (ANSES Res. 1247/2024 to 359/2025): 29.194.257,68") (base := sumInts (c.adults.map fun a => pos a.pension))] else []) else [])
  ++ (if (m.year == 2026) then (let c := m.route g;
  let n := c.adults.length;
  if c.adults.all (fun a => a.pension ≤ 0) then [] else
  let share := fun (x : Int) (i : Nat) => if n = 1 then x else if i = 0 then half1 x else half2 x;
  let rentTotal := if ArGlobal.Y2026.Capital.rentResidential g == some false then c.rentalIncome + isum ((g.incomes.filter (·.kind == .rent)).map (·.amount)) else 0;
  let rentalOf := fun (i : Nat) =>
    let r := share rentTotal i;
    if decide (ArTax26.mni < r * 100) && ((c.adults[i]?).map (fun a => decide (0 ≤ a.selfEmployment))).getD false
    then r else share (if ArTax26.rentTaxable c then c.rentalIncome else 0) i;
  let w5 := (c.bool? "w5Contrib").getD true;
  let espec : Int := 3858087952;
  let lowB := fun (j : Nat) (withP : Bool) => ((c.adults[j]?).map (fun a => c.married && decide ((a.wages + a.selfEmployment + (if withP then pos a.pension else 0)) * 100 - ArTax26.wageContrib a.wages w5 ≤ ArTax26.mni))).getD false;
  let ptp := fun (wages self rental pension : Int) (married : Bool) (kids : Nat) =>
    (let w := wages * 100;
     let p := pos pension * 100;
     let contrib := if w5 then divR .halfUp (ArTax26.contribRate * ArTax26.sipaBase w) BP else divR .halfUp (ArTax26.contribRate * w) BP;
     let net := w - contrib + p + self * 100 + rental * 100;
     let famB := (if married then ArTax26.conyuge else 0) + ArTax26.hijo * (kids : Int);
     let esp := if 0 < wages ∨ 0 < p then min ArTax26.especial2 (pos (w - contrib) + p) else 0;
     let special := esp + (if 0 < wages ∨ 0 < p then divR .down (ArTax26.mni + famB + esp) 12 else 0);
     let ordinary := ArTax26.mni < rental * 100 ∧ 0 ≤ self;
     let reg := ArTax26.mni + famB + (if ordinary then min special (pos (w - contrib) + p) else special);
     let other := pos (w - contrib) + self * 100 + rental * 100;
     let ded := if 0 < p ∧ other ≤ ArTax26.mni ∧ ArTax26.mni + esp < espec then espec + famB else reg;
     ArTax26.sched.tax (Rule.mk .halfUp 1) (pos (net - ded)));
  let rows := c.adults.zip (List.range n);
  -- LIG (t.o. Decreto 824/2019) art. 30 inc. b) ap. 2; Decreto 862/2019 art. 101:
  -- assign child deductions symmetrically to the parent with taxable gains (greatest tax saving), never by index 0.
  let kids := c.childrenUnder 18;
  let pickChild := fun (eval : Adult → Nat → Nat → Int) =>
    if kids == 0 || n ≤ 1 then 0
    else
      (rows.foldl (fun (acc : Nat × Int) (pair : Adult × Nat) =>
        let (a, i) := pair;
        let save := eval a i 0 - eval a i kids;
        if save > acc.2 then (i, save) else acc) (0, -1)).1;
  let evalWithP := fun (a : Adult) (i : Nat) (k : Nat) => ptp a.wages a.selfEmployment (rentalOf i) a.pension (lowB (1 - i) true) k;
  let evalWithout := fun (a : Adult) (i : Nat) (k : Nat) => (ArTax26.personTax a.wages a.selfEmployment (rentalOf i) (lowB (1 - i) false) k w5).1;
  let claimWithP := pickChild evalWithP;
  let claimWithout := pickChild evalWithout;
  let withP := sumInts (rows.map fun (a, i) => evalWithP a i (if i = claimWithP then kids else 0));
  let without := sumInts (rows.map fun (a, i) => evalWithout a i (if i = claimWithout then kids else 0));
  let amt := divR .halfUp withP 100 - divR .halfUp without 100;
  if 0 < amt then [flatCharge .pit "Impuesto a las ganancias: jubilaciones y pensiones (art. 82 c)" amt (event := "pensions") (statute := "LIG art. 82 (c), art. 30 (a), (b), (c) 2 and the deduccion especifica of 8 haberes minimos garantizados (Ley 24.241 art. 125): ARCA, Deduccion especifica mensual acumulada 2026 (ANSES Res. 381/2025 to 284/2026: 31.608.903,36 to October; November and December at October's haber 435.748,51)") (base := sumInts (c.adults.map fun a => pos a.pension))] else []) else [])
  ++ (if (m.year == 2025) then (let table : List (Int × Int × Int) := [
    -- A: Ingresos brutos: 8.992.597,87; Aportes al SIPA: 13.663,17; Aportes obra social: 19.239,97
    (899259787, 1366317, 1923997),
    -- B: Ingresos brutos: 13.175.201,52; Aportes al SIPA: 15.029,49; Aportes obra social: 19.239,97
    (1317520152, 1502949, 1923997),
    -- C: Ingresos brutos: 18.473.166,15; Aportes al SIPA: 16.532,44; Aportes obra social: 19.239,97
    (1847316615, 1653244, 1923997),
    -- D: Ingresos brutos: 22.934.610,05; Aportes al SIPA: 18.185,68; Aportes obra social: 22.864,90
    (2293461005, 1818568, 2286490),
    -- E: Ingresos brutos: 26.977.793,60; Aportes al SIPA: 20.004,25; Aportes obra social: 27.884,02
    (2697779360, 2000425, 2788402),
    -- F: Ingresos brutos: 33.809.379,57; Aportes al SIPA: 22.004,67; Aportes obra social: 32.066,63
    (3380937957, 2200467, 3206663),
    -- G: Ingresos brutos: 40.431.835,35; Aportes al SIPA: 30.806,54; Aportes obra social: 34.576,19
    (4043183535, 3080654, 3457619),
    -- H: Ingresos brutos: 61.344.853,64; Aportes al SIPA: 43.129,16; Aportes obra social: 41.547,19
    (6134485364, 4312916, 4154719),
    -- I: Ingresos brutos: 68.664.410,05; Aportes al SIPA: 60.380,82; Aportes obra social: 51.306,61
    (6866441005, 6038082, 5130661),
    -- J: Ingresos brutos: 78.632.948,76; Aportes al SIPA: 84.533,15; Aportes obra social: 57.580,51
    (7863294876, 8453315, 5758051),
    -- K: Ingresos brutos: 94.805.682,90; Aportes al SIPA: 118.346,41; Aportes obra social: 65.806,30
    (9480568290, 11834641, 6580630)];
  let monthly := fun (a : Adult) =>
    if a.age < 18 || 0 < a.wages || 0 < a.pension || a.selfEmployment ≤ 0 then 0 else
    match table.find? (fun row => decide (a.selfEmployment * 100 ≤ row.1)) with
    | none => 0
    | some row => row.2.1 + row.2.2;
  let annualCents := 12 * isum (h.adults.map monthly);
  if 0 < annualCents then
    [flatCharge .sscSelf "Cotizaciones previsionales del monotributo (SIPA y obra social)" (divR .halfUp annualCents 100)
      (event := "self-employed social contributions") (level := .social)
      (statute := "Ley24.977 Anexo arts8/9/39/40/52; ARCA Vigentes desde el 01/08/2025 al 31/01/2026; cotizaciones SIPA + obra social, sin adherentes; 12 pagos mensuales iguales")]
  else []) else [])
  ++ (if (m.year == 2026) then (let table : List (Int × Int × Int) := [
    -- A: Ingresos brutos: 10.277.988,13; Aportes al SIPA: 15.616,17; Aportes obra social: 21.990,11
    (1027798813, 1561617, 2199011),
    -- B: Ingresos brutos: 15.058.447,71; Aportes al SIPA: 17.177,79; Aportes obra social: 21.990,11
    (1505844771, 1717779, 2199011),
    -- C: Ingresos brutos: 21.113.696,52; Aportes al SIPA: 18.895,57; Aportes obra social: 21.990,11
    (2111369652, 1889557, 2199011),
    -- D: Ingresos brutos: 26.212.853,42; Aportes al SIPA: 20.785,13; Aportes obra social: 26.133,18
    (2621285342, 2078513, 2613318),
    -- E: Ingresos brutos: 30.833.964,37; Aportes al SIPA: 22.863,64; Aportes obra social: 31.869,73
    (3083396437, 2286364, 3186973),
    -- F: Ingresos brutos: 38.642.048,36; Aportes al SIPA: 25.150,00; Aportes obra social: 36.650,19
    (3864204836, 2515000, 3665019),
    -- G: Ingresos brutos: 46.211.109,37; Aportes al SIPA: 35.210,00; Aportes obra social: 39.518,47
    (4621110937, 3521000, 3951847),
    -- H: Ingresos brutos: 70.113.407,33; Aportes al SIPA: 49.294,00; Aportes obra social: 47.485,89
    (7011340733, 4929400, 4748589),
    -- I: Ingresos brutos: 78.479.211,62; Aportes al SIPA: 69.011,60; Aportes obra social: 58.640,31
    (7847921162, 6901160, 5864031),
    -- J: Ingresos brutos: 89.872.640,30; Aportes al SIPA: 96.616,24; Aportes obra social: 65.810,99
    (8987264030, 9661624, 6581099),
    -- K: Ingresos brutos: 108.357.084,05; Aportes al SIPA: 135.262,74; Aportes obra social: 75.212,57
    (10835708405, 13526274, 7521257)];
  let monthly := fun (a : Adult) =>
    if a.age < 18 || 0 < a.wages || 0 < a.pension || a.selfEmployment ≤ 0 then 0 else
    match table.find? (fun row => decide (a.selfEmployment * 100 ≤ row.1)) with
    | none => 0
    | some row => row.2.1 + row.2.2;
  let annualCents := 12 * isum (h.adults.map monthly);
  if 0 < annualCents then
    [flatCharge .sscSelf "Cotizaciones previsionales del monotributo (SIPA y obra social)" (divR .halfUp annualCents 100)
      (event := "self-employed social contributions") (level := .social)
      (statute := "Ley24.977 Anexo arts8/9/39/40/52; ARCA Vigentes desde el 01/02/2026 al 31/07/2026; cotizaciones SIPA + obra social, sin adherentes; 12 pagos mensuales iguales")]
  else []) else [])

/-- Dividends a company receives that the statute leaves out of its taxable profit (participation or intercorporate
dividend rule; see the module doc). `company.foreignDividendsReceived`: the part of `dividendsReceived` paid by
non-resident companies, outside the domestic rule (absent: 0). -/
def exemptDivs (m : GlobalModel) (g : CanonGlobal) : Int :=
  let co := g.company
  let dom := pos (co.dividendsReceived - pos (TaxKernel.K.«foreignDividendsReceived».int (match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Json.null) 0))
  min (pos co.dividendsReceived) (0 + (if true && decide (0 ≤ g.company.participationBp) then pct 10000 dom else 0))

set_option linter.unusedVariables false in
/-- The taxable part of the net gain on a company line's `disposals` (proceeds less indexed cost and costs; a net
loss is not set off here: see the module doc). -/
def coGains (m : GlobalModel) (g : CanonGlobal) : Int :=
  (if true then pct 10000 (pos (isum (g.disposals.map fun d => d.proceeds - divR .down (d.cost * d.indexBp) BP - d.costs))) else 0)

def adjust (m : GlobalModel) (g : CanonGlobal) : CanonGlobal :=
  let ex := exemptDivs m g
  let ga := coGains m g
  let co := g.company
  let co' : Company := { co with profit := co.profit - ex + ga, dividendsReceived := co.dividendsReceived - ex }
  { g with company := co' }

/-- The corporate income tax families see the company with the exempt dividends taken out of profit and the taxable
gains on its disposals added. -/
def wrapCit (m : GlobalModel) (f : Family) : Family :=
  if f.covers.any (· == .cit) then
    { f with run := fun a g p =>
        if g.entity == .company && (0 < exemptDivs m g || coGains m g != 0) then f.run a (adjust m g) p else f.run a g p }
  else f

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [],
     run := fun args g _ => charges m args g ++ coCharges m args g }

def withMF (m : GlobalModel) : GlobalModel := { m with families := m.families.map (wrapCit m) ++ [family m] }

-- base: ArGlobal.dated
def before : DatedModel := ArGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end ArGlobal.MF
