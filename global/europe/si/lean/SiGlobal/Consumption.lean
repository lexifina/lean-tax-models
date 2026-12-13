import SiGlobal.Pit
import TaxKernel.Global2
import TaxKernel.WellFormed

/-!
# SI 2025: Davek na dodano vrednost (5111); excises not modelled in this pass

Source: rates: FURS (Finančna uprava, official guide) "Stopnje DDV", 11. izdaja, April 2025, as captured by the Internet Archive on 2025-06-01 (`si/law/furs_stopnje_ddv_wb20250601.docx`); threshold: ZDDV-1O, Uradni list RS 104/2024 (an archived copy 2025-12-14, `si/law/zddv1o_ul104_2024_wb.html`); the act's own čl. 41 not reached (pisrs.si script-only); sha256 in `law/SHA256SUMS`.
* FURS: "DDV se obračunava in plačuje po splošni, 22 % stopnji od davčne osnove ... za dobave blaga in storitev iz Priloge I k ZDDV-1 ... po nižji, 9,5 % stopnji ..., za dobave blaga in storitev iz Priloge IV pa po posebni nižji stopnji 5 %"; Priloga I: "HRANA (VKLJUČNO S PIJAČO, RAZEN ALKOHOLNIH PIJAČ IN PIJAČ Z DODANIM SLADKORJEM ...)"; Priloga IV: "DOBAVA KNJIG, ČASOPISOV, PERIODIČNIH PUBLIKACIJ"
* ZDDV-1O: a taxable person "ki utemeljeno pričakuje, da v tekočem koledarskem letu ne bo presegel zneska 60.000 eurov letnega prometa" (čl. 94 threshold from 1.1.2025)


## 5121 Excise duties (alcohol, tobacco, motor and heating fuel) (gap pass, grade B)
Source: European Commission, Taxes in Europe Database (TEDB), SI excise records for the situation on 1 July 2025 (tobacco 4152, alcohol 4150, energy 4151; data supplied by the member state; REST service of the TEDB web application, read 2026-11-21, held as `si/law/tedb_*.json`).
* TEDB SI still wine (1.7.2025): 0 EUR per hl of product
* TEDB SI energy products (1.7.2025): unleaded petrol 496.93 EUR per 1 000 l
-/

namespace SiGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Davek na dodano vrednost", standard := 2200, reduced := 950, superReduced := 500, threshold := 60000,
    classOf := fun gd => match gd with
      | .health | .education | .financial | .insurance | .rent => .exempt
      | .food | .water | .medicines | .transport | .restaurants | .hotels => .reduced
      | .books | .newspapers => .superReduced
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "ZDDV-1 čl. 41 (22 %, 9,5 %, 5 %; Priloga I, Priloga IV), čl. 94 (1) (60.000 eurov, ZDDV-1O, Uradni list RS 104/2024)"

def excise : Excise :=
  { rates := [
      { good := .wine, name := "Excise duty on still wine", statute := "TEDB SI still wine (1.7.2025): 0 EUR per hl of product" }] }

-- provenance: property (well-formedness of the parameter record)
theorem excise_valid : TaxKernel.Global.Excise.wf excise = true := by decide

/-! 2025 fix (builder 5, research c2025/si.json entry 3, B): excise amounts by date. FURS 'Pregled sprememb zneskov
trošarine od julija 1999' (xlsx, last change 22. 9. 2026, `si/law/furs_pregled_sprememb_zneskov_trosarine_20261122.xlsx`;
marked informative, the decrees themselves not opened: B). Energy (EUR per 1 000 l, Uredba o določitvi zneskov trošarine
za energente): unleaded petrol (1.3/1.4) 496,93 to 25. 8. 2025, then 501,77 (Ur. l. RS 64/25), 487,03 (89/25, 18. 11.),
499,34 (106/25, 16. 12.); diesel (2.1) 458,78 (75/24), 432,50 (49/25, 1. 7.), 450,22, 412,50, 438,69; heating gas oil
(2.2) 195,22, 167,00, 186,76, 146,19, 177,00. Alcohol (ZTro-1, Ur. l. RS 35/25 from 1. 6. 2025): beer 12,10 -> 12,95 EUR
per 1 vol % per hl (= per litre of pure alcohol), ethyl alcohol 1 320 -> 1 412,40 EUR per hl of pure alcohol.
Cigarettes (Ur. l. RS 34/25 from 1. 6. 2025): specific 93,5533 -> 97,09 EUR per 1 000, ad valorem 22,0328 % -> 21,6 %
of the retail price (22,0328 % read as 22,03 %: the kernel's basis points), minimum 145 -> 150 EUR per 1 000.
Windows by the purchase date (an undated purchase is split by days). Not modelled (C): intermediate drinks, tobacco other
than cigarettes, LPG, kerosene, electricity, natural gas. -/
/-- `(from, to, act, EUR per 1 000 l x 100)` -/
def petrolWin25 : List (Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × String × Int) :=
  [(none, (some (TaxKernel.Global.CalDay.ymd 2025 8 26)), "in force on 1. 1. 2025 (TEDB 1. 7. 2025)", 49693), (some (TaxKernel.Global.CalDay.ymd 2025 8 26), (some (TaxKernel.Global.CalDay.ymd 2025 11 18)), "Ur. l. RS 64/25", 50177),
   (some (TaxKernel.Global.CalDay.ymd 2025 11 18), (some (TaxKernel.Global.CalDay.ymd 2025 12 16)), "Ur. l. RS 89/25", 48703), (some (TaxKernel.Global.CalDay.ymd 2025 12 16), none, "Ur. l. RS 106/25", 49934)]
def dieselWin25 : List (Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × String × Int) :=
  [(none, (some (TaxKernel.Global.CalDay.ymd 2025 7 1)), "Ur. l. RS 75/24", 45878), (some (TaxKernel.Global.CalDay.ymd 2025 7 1), (some (TaxKernel.Global.CalDay.ymd 2025 8 26)), "Ur. l. RS 49/25", 43250), (some (TaxKernel.Global.CalDay.ymd 2025 8 26), (some (TaxKernel.Global.CalDay.ymd 2025 11 18)), "Ur. l. RS 64/25", 45022),
   (some (TaxKernel.Global.CalDay.ymd 2025 11 18), (some (TaxKernel.Global.CalDay.ymd 2025 12 16)), "Ur. l. RS 89/25", 41250), (some (TaxKernel.Global.CalDay.ymd 2025 12 16), none, "Ur. l. RS 106/25", 43869)]
def heatWin25 : List (Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × String × Int) :=
  [(none, (some (TaxKernel.Global.CalDay.ymd 2025 7 1)), "Ur. l. RS 75/24", 19522), (some (TaxKernel.Global.CalDay.ymd 2025 7 1), (some (TaxKernel.Global.CalDay.ymd 2025 8 26)), "Ur. l. RS 49/25", 16700), (some (TaxKernel.Global.CalDay.ymd 2025 8 26), (some (TaxKernel.Global.CalDay.ymd 2025 11 18)), "Ur. l. RS 64/25", 18676),
   (some (TaxKernel.Global.CalDay.ymd 2025 11 18), (some (TaxKernel.Global.CalDay.ymd 2025 12 16)), "Ur. l. RS 89/25", 14619), (some (TaxKernel.Global.CalDay.ymd 2025 12 16), none, "Ur. l. RS 106/25", 17700)]
/-- `(from, to, act, beer EUR per litre of pure alcohol x 100, ethyl alcohol EUR per hl of pure alcohol x 10)` -/
def alcWin25 : List (Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × String × Int × Int) :=
  [(none, (some (TaxKernel.Global.CalDay.ymd 2025 6 1)), "amounts to 31. 5. 2025", 1210, 13200), (some (TaxKernel.Global.CalDay.ymd 2025 6 1), none, "Ur. l. RS 35/25", 1295, 14124)]
/-- `(from, to, act, specific EUR per 1 000 x 10 000, ad valorem bp, minimum EUR per 1 000)` -/
def cigWin25 : List (Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × String × Int × Int × Int) :=
  [(none, (some (TaxKernel.Global.CalDay.ymd 2025 6 1)), "amounts to 31. 5. 2025", 935533, 2203, 145), (some (TaxKernel.Global.CalDay.ymd 2025 6 1), none, "Ur. l. RS 34/25", 970900, 2160, 150)]
def siAmt (c : Int) : String := s!"{c / 100},{c % 100 / 10}{c % 10}"
def siFuel (good : Good) (name what : String) (w : List (Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × String × Int)) : List ExciseRule :=
  w.map fun (f, t, d, v) =>
    { good := good, name := name, perUnitNum := v, perUnitDen := 100000, validFrom := f, validTo := t,
      statute := s!"ZTro-1; Uredba o določitvi zneskov trošarine za energente ({d}): {what} {siAmt v} EUR / 1 000 l (FURS overview of amount changes, informative)" }
def siAlc (w : List (Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × String × Int × Int)) : List ExciseRule :=
  w.flatMap fun (f, t, d, b, e) =>
    [{ good := .beer, name := "Excise duty on beer", perUnitNum := b, perUnitDen := 100, onPureAlcohol := true, validFrom := f, validTo := t,
       statute := s!"ZTro-1 ({d}): pivo {siAmt b} EUR za 1 vol % alk./hl (FURS overview)" },
     { good := .spirits, name := "Excise duty on ethyl alcohol (spirits)", perUnitNum := e, perUnitDen := 1000, onPureAlcohol := true, validFrom := f, validTo := t,
       statute := s!"ZTro-1 ({d}): etilni alkohol {e / 10},{e % 10} EUR za 100 vol % alk./hl (FURS overview)" }]
def siCig (w : List (Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × String × Int × Int × Int)) : List ExciseRule :=
  w.map fun (f, t, d, sp, av, mn) =>
    { good := .cigarettes, name := "Excise duty on cigarettes", perUnitNum := sp, perUnitDen := 10000000, adValoremBp := av, minNum := mn, minDen := 1000,
      validFrom := f, validTo := t,
      statute := s!"ZTro-1; Uredba o določitvi zneskov trošarine za tobačne izdelke ({d}): {sp / 10000},{sp % 10000 / 1000}{sp % 1000 / 100}{sp % 100 / 10}{sp % 10} EUR / 1 000 + {av / 100},{av % 100 / 10}{av % 10} % of the retail price, minimum {mn} EUR / 1 000 (FURS overview)" }
def siRules (p d h : List (Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × String × Int)) (a : List (Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × String × Int × Int))
    (c : List (Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × String × Int × Int × Int)) : List ExciseRule :=
  siFuel .petrol "Excise duty on unleaded petrol" "neosvinčen bencin" p ++ siFuel .diesel "Excise duty on diesel" "plinsko olje za pogonski namen" d
  ++ siFuel .heatingOil "Excise duty on heating gas oil" "plinsko olje za ogrevanje" h ++ siAlc a ++ siCig c
def si25 : List ExciseRule := siRules petrolWin25 dieselWin25 heatWin25 alcWin25 cigWin25

/-- ZTro-1article86(1),(2),(9): specific per1000 plusproportional designatedretailprice includingVATandexcise; article110delegatesrates. Readheldofficialtext; existingdatedratesfromofficialFURS2025overview retained, exactcomponentaddition; https://pisrs.si/pregledPredpisa?id=ZAKO7128 -/
def cigaretteDue2025 (r : ExciseRule) (s : Spend) : Int :=
  let ordinary := divR .down
    (pos s.quantity * r.perUnitNum * BP + pos s.amount * r.adValoremBp * r.perUnitDen * 1000)
    (r.perUnitDen * 1000 * BP)
  max ordinary (divR .down (pos s.quantity * r.minNum) (r.minDen * 1000))

def measuredCharges2025 (rules : List ExciseRule) (g : CanonGlobal) : List Charge :=
  if g.year != 2025 then exciseRuleCharges rules g else
  exciseRuleCharges (rules.filter (fun r => r.good != .cigarettes)) g ++
  (consumptionX g).flatMap fun (s,x) =>
    (rules.filter (fun r => r.good == .cigarettes && r.appliesTo g.year s x)).map fun r =>
      let sx := r.scaled g.year s x
      charge .excise r.name sx.1.quantity id (fun _ => cigaretteDue2025 r sx.1)
        (event := "cigarettes") (bearer := .consumer)
        (statute := r.statute ++ "; ZTro-1article86: componentaddition before wholeEUR reporting; https://pisrs.si/pregledPredpisa?id=ZAKO7128")

set_option linter.unusedVariables false in
def vatExFamily (rules : List ExciseRule) : Family :=
  { name := "5111 Davek na dodano vrednost", covers := [.vat, .excise],
     run := fun args g prev =>
       (if g.consumption.isEmpty then [] else [vat.basketCharge g.consumption vatStatute])
       ++ (if g.entity == .company && !g.company.sales.isEmpty then [vat.businessCharge g.company vatStatute] else [])
       ++ excise.charges g.consumption ++ measuredCharges2025 rules g }

def families : List Family := [vatExFamily si25]

def absent : List Absent :=
  []

def notes : List String := ["SI 5111: FURS guide April 2025; ZDDV-1O in force 1.1.2025", "SI 5121 gap pass: Excise duties (alcohol, tobacco, motor and heating fuel) (B, TEDB situation on 1.7.2025)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .health || s.good == .education || s.good == .rent || s.good == .financial || s.good == .insurance) then ["exempt supplies taken from the act's structure (EU/EEA standard exemptions), not quoted item by item"] else [])
  ++ (if g.consumption.any (fun s => s.good == .nonAlcoholic) then ["non-alcoholic drinks at 22 % (drinks with added sugar left Priloga I in 2025; unsweetened drinks are 9,5 %)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel || s.good == .heatingOil || s.good == .cigarettes || s.good == .beer || s.good == .spirits) then ["5121 SI: excise amounts by purchase date from the FURS overview of amount changes (informative; the decrees not opened): grade B"] else [])
  ++ (if g.consumption.any (fun s => s.good == .wine || s.good == .spirits) then ["5121 SI: intermediate drinks (vmesne pijače, 141,24 EUR per hl from 1. 6. 2025) not modelled: wine read as still wine (0)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .electricity || s.good == .gas || s.good == .tobaccoOther) then ["5121 SI: excise on electricity, natural gas and tobacco other than cigarettes not modelled (gap pass)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 12200 } == 2200
#guard vat.embedded { good := .food, amount := 10950 } == 950
#guard vat.embedded { good := .books, amount := 10500 } == 500
#guard vat.net { turnover := 60000, sales := [{ good := .other, net := 60000 }] } == 0
#guard excise.duty { good := .wine, amount := 800, quantity := 100000, abvBp := 1200 } == 0
-- 2025 fix guards (builder 5): 100 000 l of each fuel in every window; 2 000 l of beer at 5 % and 250 l of spirits at
-- 40 % (100 l of pure alcohol) and 1 000 cigarettes at 250 / 150 EUR before and from 1. 6. 2025 (minimum binds at 150)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (siFuel .petrol "p" "" petrolWin25).map (fun e => e.dutyOn { good := .petrol, amount := 170000, quantity := 100000000 } {}) == [49693, 50177, 48703, 49934]
#guard (siFuel .diesel "d" "" dieselWin25).map (fun e => e.dutyOn { good := .diesel, amount := 160000, quantity := 100000000 } {}) == [45878, 43250, 45022, 41250, 43869]
#guard (siFuel .heatingOil "h" "" heatWin25).map (fun e => e.dutyOn { good := .heatingOil, amount := 120000, quantity := 100000000 } {}) == [19522, 16700, 18676, 14619, 17700]
#guard ((siAlc alcWin25).filter (·.good == .beer)).map (fun e => e.dutyOn { good := .beer, amount := 6000, quantity := 2000000, abvBp := 500 } {}) == [1210, 1295]
#guard ((siAlc alcWin25).filter (·.good == .spirits)).map (fun e => e.dutyOn { good := .spirits, amount := 5000, quantity := 250000, abvBp := 4000 } {}) == [1320, 1412]
#guard (siCig cigWin25).map (fun e => e.dutyOn { good := .cigarettes, amount := 250, quantity := 1000000 } {}) == [148, 151]
#guard (siCig cigWin25).map (fun e => e.dutyOn { good := .cigarettes, amount := 150, quantity := 1000000 } {}) == [145, 150]
#guard si25.length == 20

end SiGlobal.Consumption

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/furs_stopnje_ddv_wb20250601.txt: "oziroma 1209, se za sušena bučna semena, ki ob uvozu ne morejo več kaliti in se uvrščajo pod tarifno oznako 1212 99 95, obračuna in plačuje splošna, 22 % stopnja DDV. Prav tako se za sušena", quoted): standard rate 22 % on a round base; a supply not listed for another rate (`.other`) of net 1,000,000 bears 220,000, and a tax-inclusive price of 1,220,000 holds 220,000
#guard SiGlobal.Consumption.vat.outputTax [{ good := .other, net := 1000000 }] == 220000
#guard SiGlobal.Consumption.vat.embedded { good := .other, amount := 1220000 } == 220000
-- B3 statute tests: end
