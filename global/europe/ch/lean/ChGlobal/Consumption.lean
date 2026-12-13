import ChGlobal.Pit
import TaxKernel.Global2
import TaxKernel.WellFormed

/-!
# Switzerland 2025: Mehrwertsteuer (5111) and the main federal excises (5121)

Sources: fedlex consolidations in force on 1 July 2025 (`ch/law/*.html`, sha256 in `law/SHA256SUMS`, URLs in
`law/ARCHIVE_INDEX.tsv`): MWSTG SR 641.20 (version 2025-03-31), TStG SR 641.31 (2025-01-01), MinöStG SR 641.61
(2025-01-01), AlkV SR 680.11 (2022-01-01, the last consolidation before 2025-07-01), AlkG SR 680 (2024-06-01).
* **MWSTG Art. 25 (1)**: "Die Steuer beträgt 8,1 Prozent (Normalsatz)"; **(2)** "Der reduzierte Steuersatz von 2,6
  Prozent findet Anwendung: a. auf der Lieferung folgender Gegenstände: 1. Wasser in Leitungen, 2. Lebensmittel nach
  dem Lebensmittelgesetz ..., mit Ausnahme alkoholischer Getränke, ... 8. Medikamente, 9. Zeitungen, Zeitschriften,
  Bücher"; **(4)** "Die Steuer auf Beherbergungsleistungen beträgt 3,8 Prozent (Sondersatz)".
* **Art. 21 (2)** exempt: Ziff. 2, 3 hospital and medical treatment, 11 education, 18 insurance, 19 money and capital
  transactions, 21 letting of immovable property. **Art. 10 (2) lit. a**: not liable if "weniger als 100 000 Franken
  Umsatz".
* **MinöStG Art. 12 (1)** and Anhang 1: petrol ("Benzin und seine Fraktionen", Treibstoff) 431.20 Fr., Dieselöl 458.70
  Fr. je 1000 l bei 15 °C; **Art. 12 (2)**: "Der Mineralölsteuerzuschlag beträgt 300 Franken je 1000 l bei 15 °C".
* **TStG** (cigarettes): "Die Steuer beträgt 11,832 Rappen je Stück und 25 Prozent des Kleinhandelspreises, mindestens
  21,210 Rappen je Stück."
* **AlkV Art. 21** (Art. 22 Abs. 1 AlkG): "Die Steuer beträgt 29 Franken je Liter reinen Alkohol."
-/

namespace ChGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Mehrwertsteuer", standard := 810, reduced := 260, reduced2 := 380, threshold := 99999,
    classOf := fun gd => match gd with
      | .food | .nonAlcoholic | .water | .medicines | .books | .newspapers => .reduced
      | .hotels => .reduced2
      | .health | .education | .insurance | .financial | .rent => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "MWSTG Art. 25 (1) 8,1 %, (2) 2,6 %, (4) 3,8 %; Art. 21 (2) Ziff. 2, 3, 11, 18, 19, 21; Art. 10 (2) lit. a (< 100 000 Fr.)"

/- MWSTG Art.24(1): "Die Steuer wird vom tatsächlich empfangenen Entgelt berechnet."
Art.24(6)(a): "... die auf der Leistung geschuldete Mehrwertsteuer selbst"
is excluded from the base; Art.25(1)/(2)/(4) supplies the unchanged rates.
Held official version31March2025 SHA256
82b9eecf0e85356e458d262ccccd68a6f611df385881cfc4a8d0fba6b13d9015.
Current ESTV27Nov2026: "Aktuell geltende Mehrwertsteuersätze" / "Normalsatz:8,1%",
"Reduzierter Satz:2,6%", "Sondersatz für Beherbergung:3,8%"; effective1Jan2024.
https://www.estv.admin.ch/de/mwst-steuersaetze-schweiz
SHA256 fb5748d2b7dc6c1c937772481de8dc869e33f35013971ec4091eaeaf77453af5.
For baskets of named goods, use an exact common denominator for the three positive rate classes, then
convert the basket tax to the existing wholeCHF downward representation.
This representation does not declare a legal wholeCHF exemption or minimum.
Same calculation for2025/2026; goods classification and supplier scope unchanged.
Baskets containing the catch-all .other category keep their existing precision
pending referee review; this is a retained model limitation, not a tax exemption. -/
def vatBasketDenominator : Int :=
  (BP + vat.standard) * (BP + vat.reduced) * (BP + vat.reduced2)

def vatBasket (xs : List Spend) : Int :=
  -- Art.24/25 exact consideration for named goods; catch-all goods precision deferred.
  if xs.any (fun s => s.good == .other) then vat.basket xs else
  let den := vatBasketDenominator
  let num := xs.foldl (fun total s =>
    let rate := vat.rateOf s.good
    if rate == 0 then total
    else total + pos s.amount * rate * (den / (BP + rate))) 0
  divR .down num den

def vatBasketCharge (xs : List Spend) : Charge :=
  charge .vat vat.name (isum (xs.map (·.amount))) id (fun _ => vatBasket xs)
    (eventTag := some .basket) (bearer := .consumer)
    (statute := vatStatute ++ "; Art.24(1),(6)(a); " ++
      if xs.any (fun s => s.good == .other) then
        "catch-all goods: existing per-item wholeCHF precision retained pending consideration review"
      else "named goods: exact tax-inclusive basket before wholeCHF representation")

def excise : Excise :=
  { rates := [
      { good := .petrol, name := "Mineralölsteuer + Zuschlag (Benzin)", perUnitNum := 73120, perUnitDen := 100000, statute := "MinöStG Art. 12 (1) Anhang 1 (431.20 Fr.) + Art. 12 (2) (300 Fr.) je 1000 l" },
      { good := .diesel, name := "Mineralölsteuer + Zuschlag (Dieselöl)", perUnitNum := 75870, perUnitDen := 100000, statute := "MinöStG Art. 12 (1) Anhang 1 (458.70 Fr.) + Art. 12 (2) (300 Fr.) je 1000 l" },
      { good := .cigarettes, name := "Tabaksteuer (Zigaretten)", perUnitNum := 11832, perUnitDen := 100000, adValoremBp := 2500, minNum := 21210, minDen := 100000, statute := "TStG: 11,832 Rp./Stück + 25 % des Kleinhandelspreises, mindestens 21,210 Rp./Stück" },
      { good := .spirits, name := "Alkoholsteuer", perUnitNum := 29, onPureAlcohol := true, statute := "AlkV Art. 21 (AlkG Art. 22): 29 Fr. je Liter reinen Alkohol" }] }

-- provenance: property (well-formedness of the parameter record)
theorem excise_valid : TaxKernel.Global.Excise.wf excise = true := by decide

/-- 2025 fix (builder 5, research reviewer I c2025/ch.json entry 5): Biersteuer, BStG (SR 641.411) Art. 11 Abs. 1 (fedlex
consolidation 2023-09-01, AS 2022 491, the last BStG version: switzerland-law commit d28ce0572ae3): "bis 10,0 Grad
Plato (Leichtbier) Fr. 16.88 je Hektoliter", "von 10,1 bis 14,0 Grad Plato (Normal- und Spezialbier) Fr. 25.32",
"ab 14,1 Grad Plato (Starkbier) Fr. 33.76"; Abs. 2: no tax on beer of at most 0,5 % vol. The band is read from the
line's "platoBp" (degree Plato x 100): up to 1 000, 1 001-1 400, above 1 400 (an extract between 14,0 and 14,1 is
taken as Starkbier). Per litre 0,1688 / 0,2532 / 0,3376 Fr. (quantity in ml), rounded down to whole francs. The
reduced rates of Art. 14 for breweries below 55 000 hl a year are not applied (the brewery's output is not an input). -/
def bstLeicht : ExciseRule := { good := .beer, name := "Biersteuer", perUnitNum := 1688, perUnitDen := 10000, minAbvBp := 50, statute := "BStG Art. 11 Abs. 1 a: bis 10,0 Grad Plato (Leichtbier) Fr. 16.88 je Hektoliter" }
def bstNormal : ExciseRule := { good := .beer, name := "Biersteuer", perUnitNum := 2532, perUnitDen := 10000, minAbvBp := 50, statute := "BStG Art. 11 Abs. 1 b: von 10,1 bis 14,0 Grad Plato (Normal- und Spezialbier) Fr. 25.32 je Hektoliter" }
def bstStark : ExciseRule := { good := .beer, name := "Biersteuer", perUnitNum := 3376, perUnitDen := 10000, minAbvBp := 50, statute := "BStG Art. 11 Abs. 1 c: ab 14,1 Grad Plato (Starkbier) Fr. 33.76 je Hektoliter" }
def bstFrei : ExciseRule := { good := .beer, name := "Biersteuer", maxAbvBp := 50, statute := "BStG Art. 11 Abs. 2: Bier mit höchstens 0,5 Volumenprozent (alkoholfreies Bier): keine Steuer" }

/-- the rule for a beer line: alcohol-free beer 0; else by the Plato band; none when the line gives no Plato -/
def bstFor (s : Spend) (x : SpendX) : Option ExciseRule :=
  if s.abvBp ≤ 50 then some bstFrei
  else if x.platoBp ≤ 0 then none
  else if x.platoBp ≤ 1000 then some bstLeicht
  else if x.platoBp ≤ 1400 then some bstNormal
  else some bstStark

def bstF : Family :=
  { name := "5121 Biersteuer", covers := [.excise],
    run := fun _ g _ => (consumptionX g).flatMap fun (s, x) =>
      if s.good == .beer then ((bstFor s x).filter (·.appliesTo g.year s x)).toList.map (·.toCharge g.year s x) else [] }

def bstUnsupported (g : CanonGlobal) : List String :=
  (if (consumptionX g).any (fun (s, x) => s.good == .beer && (bstFor s x).isNone) then ["5121 Biersteuer: a beer line above 0,5 % vol without \"platoBp\" (degree Plato x 100) bears no Biersteuer (grade C)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .beer) then ["5121 Biersteuer: the reduced rates of BStG Art. 14 (breweries below 55 000 hl a year) are not applied"] else [])

/-- TStG AnhangI, Anmerkung2 (2025-01-01): ordinary combined rate per1000
is rounded up to five Rappen after discarding fractional Rappen; statutory minimum
21.210 Rappen/stick. AlkV21:29CHF per litre pure alcohol.
https://www.fedlex.admin.ch/eli/cc/1969/645_665_663/20250101/de
Retain quantity and strength fractions before the final wholeCHF report. -/
def cigaretteDue2025 (s : Spend) : Int :=
  let q := pos s.quantity
  if q == 0 then 0 else
  let ordinaryRappen := 11832 + divR .down (pos s.amount * 25000000) q
  let roundedRappen := divR .down (ordinaryRappen + 4) 5 * 5
  divR .down (q * max roundedRappen 21210) 100000000

def measuredCharges (g : CanonGlobal) : List Charge :=
  let lines := g.consumption.filter (fun s => s.good == .cigarettes || s.good == .spirits)
  if g.year != 2025 then excise.charges lines else
  lines.map fun s => charge .excise (if s.good == .cigarettes then "Tabaksteuer (Zigaretten)" else "Alkoholsteuer") s.quantity id
    (fun _ => if s.good == .cigarettes then cigaretteDue2025 s else
      divR .down (pos s.quantity * pos s.abvBp * 29) 10000000)
    (event := "consumption") (bearer := .consumer)
    (statute := "TStG AnhangI and Anmerkung2:11.832Rp/stick+25%retail, minimum21.210Rp/stick, per1000rate up to5Rp after fractionalRp discarded; AlkV21:29CHF/Lpure; https://www.fedlex.admin.ch/eli/cc/1969/645_665_663/20250101/de")

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 MWST, 5121 MinöSt TSt AlkSt", covers := [.vat, .excise],
     run := fun args g prev =>
       (if g.consumption.isEmpty then [] else [vatBasketCharge g.consumption])
       ++ (if g.entity == .company && !g.company.sales.isEmpty then [vat.businessCharge g.company vatStatute] else [])
       ++ excise.charges (g.consumption.filter (fun s => s.good != .cigarettes && s.good != .spirits))
       ++ measuredCharges g },
   bstF]

def absent : List Absent :=
  []

def notes : List String := ["CH 5111/5121: fedlex consolidations in force on 2025-07-01"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  bstUnsupported g
  ++ (if g.consumption.any (fun s => s.good == .restaurants) then ["restaurant meals taken at the standard rate (gastgewerbliche Leistungen; Art. 25 (3) not quoted)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .tobaccoOther || s.good == .heatingOil || s.good == .gas) then ["fine-cut tobacco, cigars, heating oil and gas taxes (incl. CO2-Abgabe) not modelled"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 1081 } == 81
#guard vat.embedded { good := .food, amount := 1026 } == 26
#guard vat.embedded { good := .hotels, amount := 1038 } == 38
#guard vat.net { turnover := 99999, sales := [{ good := .other, net := 99999 }] } == 0
#guard vat.net { turnover := 100000, sales := [{ good := .other, net := 100000 }] } == 8100
#guard excise.duty { good := .petrol, amount := 2000, quantity := 1000000 } == 731
#guard excise.duty { good := .diesel, amount := 2000, quantity := 1000000 } == 758
-- 100 000 cigarettes: the minimum (21 210 Fr.) binds at a retail price of 30 000 Fr. (11 832 + 7 500)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard excise.duty { good := .cigarettes, amount := 30000, quantity := 100000000 } == 21210
#guard excise.duty { good := .cigarettes, amount := 60000, quantity := 100000000 } == 11832 + 15000
#guard excise.duty { good := .spirits, amount := 3000, quantity := 100000, abvBp := 4000 } == 1160

-- 2025 fix guards (builder 5): Biersteuer by Plato band, 100 l (Fr. 16.88 / 25.32 / 33.76 per hl, down to whole francs)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard bstLeicht.dutyOn { good := .beer, amount := 300, quantity := 100000, abvBp := 300 } {} == 16
#guard bstNormal.dutyOn { good := .beer, amount := 300, quantity := 100000, abvBp := 500 } {} == 25
#guard bstStark.dutyOn { good := .beer, amount := 300, quantity := 100000, abvBp := 800 } {} == 33
#guard bstNormal.dutyOn { good := .beer, amount := 3000, quantity := 1000000, abvBp := 500 } {} == 253
-- band edges: 10,0 / 10,1 and 14,0 / 14,1 degree Plato; alcohol-free at 0,5 % vol, taxed above
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (bstFor { good := .beer, amount := 0, abvBp := 500 } { platoBp := 1000 }).map (·.perUnitNum) == some 1688
#guard (bstFor { good := .beer, amount := 0, abvBp := 500 } { platoBp := 1010 }).map (·.perUnitNum) == some 2532
#guard (bstFor { good := .beer, amount := 0, abvBp := 500 } { platoBp := 1400 }).map (·.perUnitNum) == some 2532
#guard (bstFor { good := .beer, amount := 0, abvBp := 500 } { platoBp := 1410 }).map (·.perUnitNum) == some 3376
#guard (bstFor { good := .beer, amount := 0, abvBp := 50 } { platoBp := 1200 }).map (·.perUnitNum) == some 0
#guard (bstFor { good := .beer, amount := 0, abvBp := 51 } { platoBp := 1200 }).map (·.perUnitNum) == some 2532
#guard (bstFor { good := .beer, amount := 0, abvBp := 500 } {}).isNone

end ChGlobal.Consumption

-- B4 excise statute tests: begin (expected values: the specific rate printed in the saved official text x a round quantity, arithmetic only; not the model's output)
-- provenance: statute (law/alkv_20220101.txt: "und die Verwendungsbewilligung sind vorbehalten. 5 SR 631.0 3. Abschnitt: Steuerbemessung Art. 21 Steuersatz (Art. 22 Abs. 1 AlkG) Die Steuer beträgt 29 Franken je Liter reinen Alkohol. Art. 2", quoted; 29 Franken je Liter reinen Alkohol): 1,000 l at 40 % vol = 400 l of pure alcohol x 29 = 11,600
#guard (ChGlobal.Consumption.excise.rates[3]!).specific { good := .spirits, amount := 0, quantity := 1000000, abvBp := 4000 } == 11600
-- provenance: statute (law/bstg11_gl_20070701.txt: "# Art. 11 Steuersatz 1 Der Steuersatz beträgt: - a. | bis 10,0 Grad Plato (Leichtbier) | Fr. 16.88 je Hektoliter; - b. | von 10,1 bis 14,0", quoted; 16.88 Fr. je Hektoliter, bis 10,0 Grad Plato): 10,000 litres x 0.1688 = 1,688.0000
#guard ChGlobal.Consumption.bstLeicht.perUnit { good := .beer, amount := 0, quantity := 10000000 } == 1688
-- provenance: statute (law/bstg11_gl_20070701.txt: "rsatz beträgt: - a. | bis 10,0 Grad Plato (Leichtbier) | Fr. 16.88 je Hektoliter; - b. | von 10,1 bis 14,0 Grad Plato (Normal- und Spezialbier) | Fr. 25.32 je Hektoliter; - c. | ab 14,1 Grad Plat", quoted; 25.32 Fr. je Hektoliter, 10,1 bis 14,0 Grad Plato): 10,000 litres x 0.2532 = 2,532.0000
#guard ChGlobal.Consumption.bstNormal.perUnit { good := .beer, amount := 0, quantity := 10000000 } == 2532
-- provenance: statute (law/bstg11_gl_20070701.txt: "8 je Hektoliter; - b. | von 10,1 bis 14,0 Grad Plato (Normal- und Spezialbier) | Fr. 25.32 je Hektoliter; - c. | ab 14,1 Grad Plato (Starkbier) | Fr. 33.76 je Hektoliter. 2 Auf Bier mit einem Alk", quoted; 33.76 Fr. je Hektoliter, ab 14,1 Grad Plato): 10,000 litres x 0.3376 = 3,376.0000
#guard ChGlobal.Consumption.bstStark.perUnit { good := .beer, amount := 0, quantity := 10000000 } == 3376
-- B4 excise statute tests: end

-- B9 statute tests: begin (mineral oil and beer tax at large quantities, wrong-number detection)
/- B9: the existing guards use 1 000 litres of fuel and 1 hl of beer, so the rappen of each rate round away (731.20 -> 731;
16.88 -> 16). MinöStG Anhang 1 (law/minostg_20250101.txt: Benzin Fr. 431.20, Dieselöl Fr. 458.70 je 1000 l) and Art. 12 Abs. 2
("Der Mineralölsteuerzuschlag beträgt 300 Franken je 1000 l"): 1 234 567 l of petrol x 0.7312 = 902 715.39 -> 902 715; of
diesel x 0.7587 = 936 665.98 -> 936 665. BStG Art. 11 Abs. 1 (law/bstg11_gl_20070701.txt: Fr. 16.88 / 25.32 / 33.76 je
Hektoliter, bands to 10,0 / 10,1-14,0 / from 14,1 Grad Plato): 10 000 hl -> 168 800 / 253 200 / 337 600; through bstFor at
10,00 / 10,01 / 14,00 / 14,01 °P -> 168 800 / 253 200 / 253 200 / 337 600 (francs, rounded down). -/
-- provenance: statute (MinöStG Anhang 1, Art. 12 Abs. 2, law/minostg_20250101.txt; BStG Art. 11 Abs. 1, law/bstg11_gl_20070701.txt)
#guard ChGlobal.Consumption.excise.duty { good := .petrol, amount := 1, quantity := 1234567000 } == 902715
#guard ChGlobal.Consumption.excise.duty { good := .diesel, amount := 1, quantity := 1234567000 } == 936665
#guard [(1000, 168800), (1001, 253200), (1400, 253200), (1401, 337600)].all fun (p, due) =>
  (ChGlobal.Consumption.bstFor { good := .beer, amount := 1, quantity := 1000000000, abvBp := 500 } { platoBp := p }).map
    (fun r => r.dutyOn { good := .beer, amount := 1, quantity := 1000000000, abvBp := 500 } { platoBp := p }) == some due
-- B9 statute tests: end
