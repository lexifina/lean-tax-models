import ItGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# IT 2025: Imposta sul valore aggiunto (5111); selected Accise (5121), with documented scope limits

Source: DPR 26 ottobre 1972 n. 633, Normattiva (official) multivigente text "!vig=2025-07-01" (`it/law/dpr633_art16.html`); sha256 in `law/SHA256SUMS`.
* art. 16: "L'aliquota dell'imposta è stabilita nella misura del ventidue per cento"
* "L'aliquota è ridotta al quattro, al cinque e al dieci per cento per le operazioni che hanno per oggetto i beni e i servizi elencati, rispettivamente, nella parte II, nella parte II-bis e nella parte III dell'allegata tabella A"

## Accise (5121), pass 2
Sources: D.Lgs. 26 ottobre 1995 n. 504 (TUA), normattiva Akoma Ntoso export `vigente al 2025-07-01`
(`it/law/tua504_akn20250701.xml`), and the Decreto MEF 14 maggio 2025 (G.U. 14/5/2025 n. 110, 25A02968,
`it/law/dm20250514_accise.html`); sha256 in `law/SHA256SUMS`.
* **DM 14 maggio 2025**, premise: "l'aliquota di accisa sulla benzina e' pari a euro 728,40 per mille litri e quella
  dell'aliquota di accisa sul gasolio impiegato come carburante e' pari a euro 617,40"; art. 1: from the day after
  publication (15.5.2025) petrol "ridotta di 1,50 centesimi di euro per litro", diesel "aumentata di 1,50 centesimi";
  art. 2 c. 1 (TUA All. I, AGGIORNAMENTO (130)): "a) benzina: euro 713,40 per mille litri; b) gasolio usato come
  carburante: euro 632,40 per mille litri".
* **TUA art. 39-octies c. 3**: cigarettes "a) un importo specifico fisso ... a decorrere dall'anno 2025, in 29,50 euro
  per 1.000 sigarette; b) ... l'aliquota di base, di cui alla voce "Tabacchi lavorati", lettera c), dell'allegato I, al
  prezzo di vendita al pubblico"; All. I "c) sigarette 49,50 per cento"; **c. 10** "non puo' essere inferiore a euro
  90 per mille sigarette".
* **Birra**: L. 30 dicembre 2021 n. 234 art. 1 c. 986 (as amended by D.L. 198/2022), All. I AGGIORNAMENTO (114):
  "a decorrere dal 1° gennaio 2024, in euro 2,99 per ettolitro e per grado-Plato". **Vino**: All. I "Vino: lire zero".
* Not modelled: alcole etilico. All. I prints 765,44 EUR per hl anidro; D.L. 104/2013 art. 25 c. 3 b) set 1019,21
  from 2015; the rate actually applied since 2015 comes from an ADM determinazione that is not in normattiva (not read).

## FT review (2026-11-26): heating oil
The held Normattiva TUA All. I text as of 2025-07-01 still prints the original lire 747.470 for gasolio used for heating.
ADM's official national excise tables for 1 January and 15 May 2025 both state EUR 403.21391 per 1,000 litres and cite
DPCM 15 January 1999 in the heating-use column. L. 160/2019 art. 1(631)(b)(1) is printed in the separate electricity-production column and is not the heating-rate citation. The 2025 heating-oil event is now
modelled at that national headline rate. Regional/special uses and reliefs are not inferred from the generic event.


## 5121 Accisa sull'alcole etilico (gap pass, grade B)
Source: European Commission, Taxes in Europe Database (TEDB), IT excise records for the situation on 1 July 2025 (alcohol 4095; data supplied by the member state; REST service of the TEDB web application, read 2026-11-21, held as `it/law/tedb_*.json`).
* TEDB IT ethyl alcohol (1.7.2025): 1035.52 EUR per hl of pure alcohol
-/

namespace ItGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Imposta sul valore aggiunto", standard := 2200, reduced := 1000, reduced2 := 500, superReduced := 400, threshold := 0,
    classOf := fun gd => match gd with
      | .food | .water | .medicines | .hotels | .restaurants | .transport | .electricity | .gas => .reduced
      | .books | .newspapers => .superReduced
      | .health | .education | .financial | .insurance | .rent => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "DPR 633/1972 art. 16 (22 %; 4, 5, 10 % per tabella A parti II, II-bis, III, incl. n. 103 energia elettrica uso domestico e n. 127-bis gas metano usi civili fino a 480 mc/anno); art. 10 (esenzioni)"

def excise : Excise :=
  { rates := [
      { good := .spirits, name := "Excise duty on ethyl alcohol", perUnitNum := 6472, perUnitDen := 625, onPureAlcohol := true, statute := "TEDB IT ethyl alcohol (1.7.2025): 1035.52 EUR per hl of pure alcohol" }] }

-- provenance: property (well-formedness of the parameter record)
theorem excise_valid : TaxKernel.Global.Excise.wf excise = true := by decide

/-- TUA All. I, benzina, before the DM 14 maggio 2025 (its premise: 728,40 EUR per 1 000 l). -/
def petrolTo : ExciseRule := { good := .petrol, name := "Accisa sulla benzina", perUnitNum := 72840, perUnitDen := 100000, validTo := some (TaxKernel.Global.CalDay.ymd 2025 5 15), statute := "D.Lgs. 504/1995 All. I (benzina 728,40 EUR / 1 000 l, DM 14.5.2025 premessa), to 14.5.2025" }
def petrolFrom : ExciseRule := { good := .petrol, name := "Accisa sulla benzina", perUnitNum := 71340, perUnitDen := 100000, validFrom := some (TaxKernel.Global.CalDay.ymd 2025 5 15), statute := "D.Lgs. 504/1995 All. I; DM 14.5.2025 art. 2 c. 1 a) (713,40 EUR / 1 000 l from 15.5.2025)" }
def dieselTo : ExciseRule := { good := .diesel, name := "Accisa sul gasolio usato come carburante", perUnitNum := 61740, perUnitDen := 100000, validTo := some (TaxKernel.Global.CalDay.ymd 2025 5 15), statute := "D.Lgs. 504/1995 All. I (gasolio 617,40 EUR / 1 000 l, DM 14.5.2025 premessa), to 14.5.2025" }
def dieselFrom : ExciseRule := { good := .diesel, name := "Accisa sul gasolio usato come carburante", perUnitNum := 63240, perUnitDen := 100000, validFrom := some (TaxKernel.Global.CalDay.ymd 2025 5 15), statute := "D.Lgs. 504/1995 All. I; DM 14.5.2025 art. 2 c. 1 b) (632,40 EUR / 1 000 l from 15.5.2025)" }
def cigarettes : ExciseRule := { good := .cigarettes, name := "Accisa sui tabacchi lavorati (sigarette)", perUnitNum := 2950, perUnitDen := 100000, adValoremBp := 4950, minNum := 90, minDen := 1000, statute := "D.Lgs. 504/1995 art. 39-octies c. 3 (29,50 EUR / 1 000 + 49,50 % of the retail price, All. I c)), c. 10 (at least 90 EUR / 1 000)" }
/-- TUA39-octies(3),(6)-(10): sum the specific and retail components;
the overall minimum includes VAT, hence subtract actual retail VAT before comparison.
Official Normattiva text valid2025-07-01: https://www.normattiva.it/uri-res/N2Ls?urn:nir:stato:decreto.legislativo:1995-10-26;504
Published TEDB/Italian authority minimum:204.63EUR/1000 from1January2025,
209.30EUR/1000 from1February2025 (dated20250101/20250701 officialtables,footnote1).
All alternatives share denominator122*100000000; no intermediate whole-EUR rounding. -/
def cigaretteNumerator (s : Spend) (overallCents : Int) : Int :=
  let q := pos s.quantity
  let p := pos s.amount
  let ordinary := q * 2950 * 122 + p * 4950 * 10000 * 122
  let overall := q * overallCents * 122 - p * 22 * 100000000
  let absolute := q * 9000 * 122
  max ordinary (max overall absolute)

def cigaretteDue2025 (s : Spend) (x : SpendX) : Int :=
  match dayOfYear? 2025 x.date.text with
  | some day => divR .down (cigaretteNumerator s (if day < 31 then 20463 else 20930)) (122 * 100000000)
  | none =>
    -- An undated yearly basket is spread over31Januarydays and334remainingdays,
    -- retaining fractional values through both periods before whole-EUR reporting.
    divR .down (cigaretteNumerator s 20463 * 31 + cigaretteNumerator s 20930 * 334) (365 * 122 * 100000000)

def cigaretteCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2025 then exciseRuleCharges [cigarettes] g else
  ((consumptionX g).filter (fun (s, _) => s.good == .cigarettes)).map fun (s, x) =>
    charge .excise cigarettes.name s.quantity id (fun _ => cigaretteDue2025 s x)
      (event := "cigarettes") (bearer := .consumer)
      (statute := "TUA39-octies3,6-10; overallminimum204.63EUR/1000Jan2025,209.30fromFeb2025 lessretailVAT; absolute90EUR/1000; https://www.normattiva.it/uri-res/N2Ls?urn:nir:stato:decreto.legislativo:1995-10-26;504")

def beer : ExciseRule := { good := .beer, name := "Accisa sulla birra", perPlatoNum := 299, perPlatoDen := 10000, statute := "D.Lgs. 504/1995 All. I; L. 234/2021 art. 1 c. 986 (2,99 EUR per hl and degree Plato from 2024)" }
def heatingOil : ExciseRule := { good := .heatingOil, name := "Accisa sul gasolio usato come combustibile per riscaldamento", perUnitNum := 40321391, perUnitDen := 100000000, statute := "D.Lgs. 504/1995 All. I, gasolio per riscaldamento; ADM national rate EUR 403.21391 / 1 000 l in 2025 (heating-use column cites DPCM 15.1.1999): https://www.normattiva.it/uri-res/N2Ls?urn:nir:stato:decreto.legislativo:1995-10-26;504!vig=2025-07-01; https://www.adm.gov.it/portale/documents/20182/43975520/Aliquote+nazionali++aggiornamento+al+15+maggio+2025.pdf/f992e040-435e-2937-bb88-a5b675f6ae4f" }

/-- ADM national tables,15May2025 and24November2026, page2:
"Oli da gas o gasolio" / "Uso riscaldamento" / "EUR403,21391 per mille litri".
The existing volume-based amount needs the physical quantity. A positive price
with no positive volume is incomplete input, not a statutory zero. No volume
is inferred from expenditure. Both years share this condition. -/
def heatingOilQuantityMissing (s : Spend) : Bool :=
  s.good == .heatingOil && decide (0 < s.amount) && decide (s.quantity ≤ 0)

/-- Preserve the existing dated rule evaluation for every complete basket line. -/
def completeExciseCharges (rs : List ExciseRule) (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s, x) =>
    if heatingOilQuantityMissing s then [] else
      (rs.filter (·.appliesTo g.year s x)).map (·.toCharge g.year s x)

def heatingOilQuantityNotes (g : CanonGlobal) : List String :=
  if g.consumption.any heatingOilQuantityMissing then
    ["5121 heating oil excise calculation is incomplete (grade C): a positive purchase value has no positive volume. The national charge is per litre; expenditure does not establish volume. No excise amount is computed for that line, not a statutory exemption. Other known-volume lines retain their separate charges."]
  else []

def rules : List ExciseRule := [petrolTo, petrolFrom, dieselTo, dieselFrom, heatingOil, cigarettes, beer]

def domesticSupplies? (g : CanonGlobal) : Option Lean.Json := do
  guard (g.year == 2025 || g.year == 2026)
  let company := g.raw.getObjValD TaxKernel.K.«company».name
  let regime := company.getObjValD TaxKernel.K.«itForfetarioVat».name
  let sole := Lean.Json.str "soleProprietor"
  let legalForm := company.getObjValD TaxKernel.K.«legalForm».name
  let kinds := [company.getObjValD TaxKernel.K.«entityKind».name, g.raw.getObjValD TaxKernel.K.«entityKind».name]
  guard ((legalForm == sole || kinds.contains sole) && (legalForm == .null || legalForm == sole) &&
    kinds.all (fun kind => kind == .null || kind == sole || kind == .str "smallCompany")) -- L. 190/2014 art. 1(54): persone fisiche, not a size class alone.
  let negatives := [company.getObjValD TaxKernel.K.«itForfetarioExcluded».name, regime.getObjValD TaxKernel.K.«ordinaryElection».name]
  guard (regime.getObjValD TaxKernel.K.«residentRegimeInForce».name == .bool true &&
    regime.getObjValD TaxKernel.K.«ordinaryDomesticCashOperations».name == .bool true &&
    negatives.all (fun value => value == .null || value == .bool false))
  let prior ← (regime.getObjValD TaxKernel.K.«priorAnnualizedReceipts».name).getInt?.toOption
  let labour ← (regime.getObjValD TaxKernel.K.«priorGrossPersonnelCosts».name).getInt?.toOption
  let opening ← (regime.getObjValD TaxKernel.K.«receiptsBeforeSales».name).getInt?.toOption
  guard (0 ≤ prior && prior ≤ 85000 && 0 ≤ labour && labour ≤ 20000 && 0 ≤ opening) -- L. 190/2014 art. 1(54), (57), (70).
  let mut receipts := opening
  let mut taxable := #[]
  for sale in TaxKernel.K.«sales».arr company do
    let net ← (sale.getObjValD TaxKernel.K.«net».name).getInt?.toOption
    guard (0 ≤ net)
    receipts := receipts + net
    if receipts > 100000 then taxable := taxable.push sale -- Art. 1(71): VAT from the entire operation crossing the limit.
  let inputs := if taxable.isEmpty then #[] else (TaxKernel.K.«inputs».arr company).filter
    (fun purchase => purchase.getObjValD TaxKernel.K.«itDeductiblePostExit».name == .bool true)
  return (company.setObjVal! TaxKernel.K.«sales».name (.arr taxable)).setObjVal! TaxKernel.K.«inputs».name (.arr inputs)

def domesticBusinessVat (g : CanonGlobal) (ordinaryStatute : String) : Charge :=
  match domesticSupplies? g with
  | none => vat.businessCharge g.company ordinaryStatute
  | some company => vat.businessCharge (parseCompany company) (ordinaryStatute ++
      "; L. 190/2014 art. 1(54),(57)–(61),(70)–(71): operazioni nazionali del contribuente forfetario; IVA dall'operazione che supera EUR 100.000")

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 IVA, 5121 accise", covers := [.vat, .excise, .excise],
     run := fun args g prev =>
       (if g.consumption.isEmpty then [] else [vat.basketCharge g.consumption vatStatute])
       ++ (if g.entity == .company && !g.company.sales.isEmpty then [domesticBusinessVat g vatStatute] else [])
       ++ excise.charges g.consumption
       ++ completeExciseCharges (rules.filter (fun r => r.good != .cigarettes)) g
       ++ cigaretteCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["IT 5111: Normattiva vigente al 2025-07-01", "IT 5121: TUA vigente 2025-07-01 (normattiva AKN), DM 14.5.2025; vino lire zero (All. I)", "IT 5121 gap pass: Accisa sull'alcole etilico (B, TEDB situation on 1.7.2025)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  heatingOilQuantityNotes g ++
  (if g.consumption.any (fun s => s.good == .food) then ["food at 10 % (tabella A parte III); bread, milk, fresh produce and other parte II items are 4 %: tabella A not read item by item"] else [])
  ++ (if g.consumption.any (fun s => s.good == .gas) then ["gas at 10 % (DPR 633/1972 Tabella A parte III n. 127-bis: somministrazione di gas metano per usi civili limitatamente a 480 metri cubi annui; consumption above 480 m3/year is taxed at 22 % — volume cap not modelled without m3 quantity)"] else [])
  ++ (if g.entity == .company then ["IVA: no general company threshold. For a resident sole proprietor, itForfetarioVat requires confirmed eligibility and ordinary domestic sales collected in listed order; only documented post-exit input VAT is deducted. Imports, reverse charge and transition adjustments require separate facts."] else [])
  ++ (if g.consumption.any (fun s => s.good == .spirits) then ["accisa sull'alcole etilico not modelled: the rate applied in 2025 is set by an ADM determinazione not in normattiva (All. I prints 765,44; D.L. 104/2013 art. 25 c. 3 b) 1019,21 from 2015)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .beer) then ["accisa sulla birra by the line's \"platoBp\" (degree Plato x 100); a beer line without it bears none"] else [])
  ++ (if g.consumption.any (fun s => s.good == .cigarettes) then ["cigarettes:2025 onere fiscale minimo applied under art.39-octies6-8; datedJan204.63/1000,Feb-Dec209.30/1000. Undated2025basket spread31/365 and334/365. Other years retain legacyminimum and need a separate dated overallminimum. Retailprice is the line amount."] else [])
  ++ (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel) then ["fuel: undated lines are split 134/365 at the rate before and 231/365 after 15.5.2025; regional surcharges and the 2026 riallineamento (D.Lgs. 43/2025) not applied"] else [])
  ++ (if g.consumption.any (fun s => s.good == .electricity || s.good == .gas || s.good == .tobaccoOther) then ["5121 IT: excise on electricity, natural gas and tobacco other than cigarettes not modelled (gap pass)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 12200 } == 2200
#guard vat.embedded { good := .food, amount := 11000 } == 1000
#guard vat.embedded { good := .books, amount := 10400 } == 400
#guard petrolTo.dutyOn { good := .petrol, amount := 1800, quantity := 1000000 } {} == 728
#guard petrolFrom.dutyOn { good := .petrol, amount := 1800, quantity := 1000000 } {} == 713
#guard dieselTo.dutyOn { good := .diesel, amount := 1700, quantity := 1000000 } {} == 617
#guard dieselFrom.dutyOn { good := .diesel, amount := 1700, quantity := 1000000 } {} == 632
#guard heatingOil.dutyOn { good := .heatingOil, amount := 915, quantity := 1000000 } {} == 403
-- 1 000 cigarettes at 400 EUR: 29,50 + 198,00 (rounded down); at 100 EUR: 29,50 + 49,50 = 79 < 90 (c. 10 binds)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cigarettes.dutyOn { good := .cigarettes, amount := 400, quantity := 1000000 } {} == 227
#guard cigarettes.dutyOn { good := .cigarettes, amount := 100, quantity := 1000000 } {} == 90
#guard beer.dutyOn { good := .beer, amount := 300, quantity := 100000 } { platoBp := 1200 } == 35
#guard excise.duty { good := .spirits, amount := 2000, quantity := 100000, abvBp := 4000 } == 414

end ItGlobal.Consumption

-- B4 excise statute tests: begin (expected values: the specific rate printed in the saved official text x a round quantity, arithmetic only; not the model's output)
-- provenance: statute (law/tua504_akn20250701.txt: "approvato con il decreto legislativo 26 ottobre 1995, n. 504 , e successive modificazioni, sono rideterminate nelle seguenti misure: a) benzina: euro 713,40 per mille litri; b) gasolio usato come", quoted; 713.40 euro per mille litri, benzina): 10,000 litres x 0.7134 = 7,134.0000
#guard ItGlobal.Consumption.petrolFrom.perUnit { good := .petrol, amount := 0, quantity := 10000000 } == 7134
-- provenance: statute (law/dlgs504_1995_art39octies_vig20261201_20261211.txt: "o, determinato, per l'anno 2023, in 28 euro per 1.000 sigarette, per l'anno 2024, in 29,30 euro per 1.000 sigarette e, a decorrere dall'anno 2025, in 29,50 euro per 1.000 sigarette; ((133)) b) un", quoted; 29.50 euro per 1.000 sigarette from 2025 (importo fisso)): 10,000 sticks x 0.0295 = 295.0000
#guard ItGlobal.Consumption.cigarettes.perUnit { good := .cigarettes, amount := 0, quantity := 10000000 } == 295
-- B4 excise statute tests: end
