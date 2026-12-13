import DeGlobal.Sub
import TaxKernel.Global2
import DeGlobal.GainPrecision
import DeGlobal.AssessedEstate
import DeGlobal.EstateFacts
import DeGlobal.EstateAnnuity
import DeGlobal.EstateLimited
import DeGlobal.EstateExtended
import DeGlobal.ForeignEstate
import DeTax.Legacy
import TaxKernel.Global
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import DeGlobal.FamilyIds
import DeGlobal.ChargeIds

/-!
# Germany 2025 on kernel 2.0 (pilot)

The 1.x model (`DeTax`, vendored from `cmp/de/lean`, sha256 in `VENDORED_FROM_cmp_de.sha256`; its `Main.lean` is
`DeTax/Legacy.lean` with `main` renamed `legacyMain`, nothing else changed) stays the PIT, through its own per-line
function `runHousehold` (`GlobalModel.ofLine`): legacy lines through this exe are byte-identical to `detax`.

Sources: www.gesetze-im-internet.de as archived in 2025 (Internet Archive copies of the official pages, timestamps and
sha256 in `global/pilots/de/law/archived2025/ARCHIVE_INDEX.tsv`; the 2026 current texts are saved beside them).
Read against 2025:
* **KStG § 23 (1)**: "Veranlagungszeiträume bis 2027 15 Prozent". **§ 8b (1), (4), (5)**: dividends "bleiben … außer
  Ansatz" unless "die Beteiligung zu Beginn des Kalenderjahres unmittelbar weniger als 10 Prozent" (abs. 4); "5 Prozent
  als Ausgaben, die nicht als Betriebsausgaben abgezogen werden dürfen" (abs. 5): 95 % exempt in effect.
  **EStG § 10d (2)** (applied through KStG § 8 (1)): losses "bis zu einem Gesamtbetrag der Einkünfte von 1 Million
  Euro unbeschränkt, darüber hinaus bis zu 70 Prozent".
* **SolZG § 3 (1) Nr. 1, § 4**: 5,5 % of the assessed corporation tax (the exemption limit of § 3 (3) is for
  "einkommensteuerpflichtige Personen" only).
* **GewStG § 8 Nr. 1** (one quarter of interest etc. "soweit die Summe den Betrag von 200 000 Euro übersteigt"),
  **§ 8 Nr. 5** (dividends exempt under KStG § 8b added back unless § 9 Nr. 2a applies), **§ 9 Nr. 2a** (holding of
  "mindestens 15 Prozent"), **§ 11 (1) S. 3, (2)** (trade income rounded down to 100 €; Freibetrag 24 500 € only for
  natural persons and partnerships; "Die Steuermesszahl … beträgt 3,5 Prozent"), **§ 16 (1), (4)** (the municipality's
  Hebesatz; 2025 wording: "Er beträgt 200 Prozent, wenn die Gemeinde nicht einen höheren Hebesatz bestimmt hat"; the
  280 % of the current text applies from 2027, § 36 (5b)). Input `deHebesatz` (percent); without it the 2025 minimum.
* **EStG § 20 (2) S. 1 Nr. 1, § 32d (1)** (gains on shares: capital income at 25 %; the 1.x model computes it with the
  Sparer-Pauschbetrag of § 20 (9) and the § 32d (6) test), **§ 23 (1) Nr. 1** (land: taxable if held "nicht mehr als
  zehn Jahre", except own residential use "im Jahr der Veräußerung und in den beiden vorangegangenen Jahren"), **§ 23 (1)
  Nr. 2** (other assets held not more than one year, "Gegenstände des täglichen Gebrauchs" excepted), **§ 23 (3) S. 5**
  ("steuerfrei, wenn der … Gesamtgewinn im Kalenderjahr weniger als 1 000 Euro betragen hat"). § 23 gains are tariff
  income: stacked on the 1.x model as other tariff income (its `rentalIncome` field). § 17 holdings (≥ 1 %): not
  modelled.
* **UStG § 12 (1)** 19 %, **§ 12 (2) Nr. 1** + Anlage 2 (7 %: food, books, newspapers, tap water), **Nr. 10** (local
  passenger transport), **Nr. 11** (accommodation); **§ 19 (1)** small business: prior year ≤ 25 000 € and current year
  ≤ 100 000 € (the pilot takes `turnover` as both); exemptions **§ 4 Nr. 8** (financial), **Nr. 10** (insurance),
  **Nr. 12** (letting of land), **Nr. 14** (medical care), **Nr. 21** (education) read in the current text.
* **EnergieStG § 2 (1) Nr. 1 b)** petrol "654,50 EUR" per 1 000 l, **Nr. 4 b)** diesel "470,40 EUR" per 1 000 l.
* **ErbStG § 10 (1) S. 6** (taxable acquisition rounded down to full 100 €), **§ 14 (1), (3)** (ten-year
  aggregation; the tax for the last acquisition alone is a floor; "nicht mehr als 50 Prozent dieses Erwerbs"),
  **§ 15** (classes), **§ 16 (1)** (500 000 / 400 000 / 200 000 / 100 000 / 20 000 / 20 000), **§ 17** (Versorgungs-
  freibetrag on death: spouse 256 000; children 52 000 / 41 000 / 30 700 / 20 500 / 10 300 by age), **§ 19 (1)** table
  and **§ 19 (3)** hardship relief (half of the excess at rates up to 30 %, three quarters above).
* **GrEStG § 11** (3,5 %, rounded down to full euros); a Land's own rate (Art. 105 (2a) GG) by input `deGrEStRateBp`.
-/

namespace DeGlobal
open TaxKernel TaxKernel.Global Lean

/-! ## The 1.x model as a line function -/

/-- The 1.x options, exactly as `legacyMain` builds them. -/
def deOpts (args : List String) : DeTax.Opts :=
  let kist : Int := (args.filterMap fun a =>
    if a.startsWith "--kist=" then (a.drop 7).toString.toInt? else none).headD 0
  let compat := args.contains "--gettsim-compat"
  { kistBp := kist, joint := !args.contains "--separate",
    perChild := !(compat || args.contains "--all-children-together" || args.contains "--oecd"),
    opt32d6 := !(compat || args.contains "--no-32d6"), g := compat,
    gTariff := args.contains "--g-tariff", gVors := args.contains "--g-vors", gAlte := args.contains "--g-alte",
    gSv := args.contains "--g-sv" }

def pitLine (args : List String) (j : Json) : Json := _root_.runHousehold (deOpts args) j

def pitOf (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (pitLine args c.raw)

/-! ## 1200: Körperschaftsteuer, Solidaritätszuschlag, Gewerbesteuer -/

def kst : CorpRegime :=
  { name := "Körperschaftsteuer", sched := Schedule.flat 1500, lossFull := 1000000, lossExcessBp := 7000,
    participationBp := 9500, participationMinBp := 1000 }

-- provenance: property (well-formedness of the parameter record)
theorem kst_valid : TaxKernel.Global.CorpRegime.wf kst = true := by decide

def hebesatzPct (g : CanonGlobal) : Int := TaxKernel.K.«deHebesatz».int g.raw 200

/-- Gewerbeertrag before rounding: the KSt income before losses + § 8 Nr. 1 (a quarter of interest above 200 000 €)
+ § 8 Nr. 5 (the exempt dividends back when the holding is below 15 %). -/
def gewerbeertrag (co : Company) : Int :=
  kst.beforeLosses co + divR .down (pos (co.interestExpense - 200000)) 4
    + (if co.participationBp < 1500 then kst.participationExempt co else 0)

def gewerbesteuer (hebesatz : Int) (co : Company) : Int :=
  -- GewStG §11(1) Sätze2–3,(2), §16(1),2025/2026: "3,5 Prozent"; only the Gewerbeertrag is rounded to100 EUR.
  -- Preserve the fractional Steuermessbetrag until the existing whole-EUR ledger conversion.
  divR .down (35 * hebesatz * (toMultiple .down 100 (pos (gewerbeertrag co)))) 100000

/-- Amount removed only from the local-business-tax base after the applicable statute's activity and purity tests.
Absent or zero is neutral and does not alter corporation tax. -/
def localBusinessTaxDeduction (g : CanonGlobal) : Int :=
  pos (TaxKernel.K.«localBusinessTaxDeduction».int (g.raw.getObjValD TaxKernel.K.«company».name))

def gewerbesteuerBase (hebesatz tradeIncome : Int) : Int :=
  -- GewStG §11(1) Sätze2–3,(2), §16(1): "auf volle 100 Euro nach unten abzurunden", then "3,5 Prozent".
  divR .down (35 * hebesatz * (toMultiple .down 100 (pos tradeIncome))) 100000

/-- Two additions to a company's income, read from the company record:
* KStG § 8 Abs. 3 Satz 2 (gesetze-im-internet.de): "Auch verdeckte Gewinnausschüttungen ... mindern das Einkommen
  nicht." Rent paid to a shareholder above the market rent is such a distribution: `relatedRentPaid` (rent paid to the
  shareholder, as deducted in the stated profit) less `marketRent` is added back (both keys needed).
* UmwStG § 15 Abs. 2 Satz 2-5: § 11 Abs. 2 (book values) does not apply "wenn durch die Spaltung die Veräußerung an
  außenstehende Personen vollzogen oder vorbereitet wird"; where within five years shares "die mehr als 20 Prozent des
  Wertes der Anteile an der übertragenden Körperschaft ... ausmachen, an außenstehende Personen veräußert" are sold,
  this "ist unwiderlegbar zu vermuten". `demergerHiddenReserves` (common value less book value of the assets split
  off) is added to the transferring company's income when `demergedSharesSoldBp` is above 2000. -/
def hiddenDistributionAddBack (g : CanonGlobal) : Int :=
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  let rent := pos (TaxKernel.K.«relatedRentPaid».int c 0)
  let vga : Int := match c.getObjVal? TaxKernel.K.«marketRent».name with
    | .ok _ => pos (rent - pos (TaxKernel.K.«marketRent».int c 0))
    | _ => 0
  let dem : Int := if TaxKernel.K.«demergedSharesSoldBp».int c 0 > 2000 then pos (TaxKernel.K.«demergerHiddenReserves».int c 0) else 0
  vga + dem

def corporate : Family :=
  { name := "1200 KSt, SolZ, GewSt", id := some DeGlobal.FamilyIds.fam1200KstSolzGewst, covers := [.cit],
    run := fun _ g0 _ =>
      if g0.entity != .company then [] else
      let g : CanonGlobal := if hiddenDistributionAddBack g0 == 0 then g0
        else { g0 with company := { g0.company with addBacks := g0.company.addBacks + hiddenDistributionAddBack g0 } }
      -- f29 correction (2026-11-26): KStG § 8b (1) Satz 2 (held europe/de/law/archived2025/kstg_1977___8b.txt): "Satz 1
      -- gilt nur, soweit die Bezüge das Einkommen der leistenden Körperschaft nicht gemindert haben": the part of the
      -- dividends the payer deducted (`dividendsDeductibleAtSource`) is outside the 95 % exemption and stays in income.
      let ded := min (pos (TaxKernel.K.«dividendsDeductibleAtSource».int (g.raw.getObjValD TaxKernel.K.«company».name) 0)) (pos g.company.dividendsReceived)
      let co := if ded == 0 then g.company else { g.company with dividendsReceived := g.company.dividendsReceived - ded }
      let k := kst.citTax co
      let ge := gewerbeertrag co
      let tradeRelief := min (pos ge) (localBusinessTaxDeduction g)
      let geAfter := pos (ge - tradeRelief)
      [kst.citCharge co (if ded == 0 then "KStG § 23 (1) 15 %; § 8b (1), (4), (5); EStG § 10d (2) (1 Mio + 70 %)" else "KStG § 23 (1) 15 %; § 8b (1) Satz 1, Satz 2 (no exemption for dividends that reduced the payer's income), (4), (5); EStG § 10d (2) (1 Mio + 70 %)"),
       charge .cit "Solidaritätszuschlag" k id (fun x => divR .down (550 * x) BP) (statute := "SolZG § 3 (1) Nr. 1, § 4 (5,5 %)"),
       charge .cit "Gewerbesteuer" (chargeId := some DeGlobal.ChargeIds.Gewerbesteuer) ge (fun _ => toMultiple .down 100 geAfter)
         (fun _ => gewerbesteuerBase (hebesatzPct g) geAfter) (level := .local)
         (statute := if tradeRelief == 0 then
           s!"GewStG §§ 8 Nr. 1, 5, 9 Nr. 2a, 11 (3,5 %), 16 (Hebesatz {hebesatzPct g} %)"
         else
           s!"GewStG § 9 Nr. 1 Sätze 2-6 (extended reduction for an exclusively qualifying own-property undertaking); §§ 11, 16 (Hebesatz {hebesatzPct g} %)")] }

/-! ## 1100: gains (EStG §§ 20 (2), 23) stacked on the 1.x model -/

def isAbgeltung (d : Disposal) : Bool := (d.kind.isShares && decide (d.stakeBp < 100)) || d.kind == .bonds

def isPrivateSale (d : Disposal) : Bool :=
  (d.kind.isRealEstate && !d.mainHome && decide (d.heldMonths ≤ 120))
  || ((d.kind == .other) && decide (d.heldMonths ≤ 12))

def s23Gain (ds : List Disposal) : Int :=
  let tot := isum ((ds.filter isPrivateSale).map (·.gain))
  ({ amount := 1000, threshold := true } : AnnualExempt).apply tot

def gainsCharges (args : List String) (g : CanonGlobal) : List Charge :=
  let ds := g.disposals
  let abg := isum ((ds.filter isAbgeltung).map (·.gain))
  let s23 := s23Gain ds
  let st := DeGlobal.GainPrecision.stacked (fun c => pitLine args c.raw) (DeGlobal.GainPrecision.assessmentHousehold g)
  let tAbg := st { capitalGains := abg }
  let tBoth := st { capitalGains := abg, rentalIncome := s23 }
  [charge .pit "Einkommensteuer + SolZ auf Veräußerungsgewinne (§ 20 (2))" abg id (fun _ => tAbg)
     (event := "shares and bonds") (statute := "EStG § 20 (2) S. 1 Nr. 1, Nr. 7, § 32d (1); stacked on the 1.x model"),
   charge .pit "Einkommensteuer + SolZ auf private Veräußerungsgeschäfte (§ 23)"
     (isum ((ds.filter isPrivateSale).map (·.gain))) (fun _ => s23) (fun _ => tBoth - tAbg)
     (event := "land ≤ 10 years, other ≤ 1 year") (statute := "EStG § 23 (1) Nr. 1, 2, (3) S. 5 (< 1 000 € exempt); tariff, stacked")]

def capitalGains : Family :=
  { name := "1100 Veräußerungsgewinne", covers := [],
    run := fun args g _ => if g.entity == .company || g.disposals.isEmpty then [] else gainsCharges args g }

/-! ## 5111 Umsatzsteuer, 5121 Energiesteuer -/

def ust : Vat :=
  { name := "Umsatzsteuer", standard := 1900, reduced := 700, threshold := 25000,
    classOf := fun gd => match gd with
      | .food | .books | .newspapers | .water | .hotels | .transport => .reduced
      | .rent | .health | .education | .financial | .insurance => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem ust_valid : TaxKernel.Global.Vat.wf ust = true := by decide

/-- UStG § 19 (1)-(3), in force from 2025: distinct prior/current received turnover and a valid waiver.
Source: https://www.gesetze-im-internet.de/ustg_1980/__19.html, read 2026-11-26;
EC Germany SME rules (2025 calendar): prior threshold 25 000 EUR; current limit 100 000 EUR.
Absent optional facts retain the existing steady-turnover interpretation. -/
def ustHasFacts (g : CanonGlobal) : Bool :=
  let j := g.raw.getObjValD TaxKernel.K.«company».name
  (j.getObjVal? TaxKernel.K.«vatPreviousYearTurnover».name).isOk || TaxKernel.K.«vatExemptionWaived».bool j false

/-- A current-year crossing requires transaction timing; an annual aggregate cannot allocate it. -/
def ustNeedsDatedSales (g : CanonGlobal) : Bool :=
  let j := g.raw.getObjValD TaxKernel.K.«company».name
  g.entity == .company && (j.getObjVal? TaxKernel.K.«vatPreviousYearTurnover».name).isOk
    && !TaxKernel.K.«vatExemptionWaived».bool j false
    && decide (TaxKernel.K.«vatPreviousYearTurnover».int j g.company.turnover ≤ 25000)
    && decide (g.company.turnover > 100000)

/-- f29 correction (2026-11-26): UStG § 19 (1) Satz 1 (gesetze-im-internet.de, fetched 2026-11-26) exempts a supply
"wenn der Gesamtumsatz ... im vorangegangenen Kalenderjahr 25 000 Euro nicht überschritten hat und im laufenden
Kalenderjahr 100 000 Euro nicht überschreitet": the supply with which the current-year total passes 100 000 EUR and
every later supply bear ordinary VAT; the earlier ones stay exempt. With an annual total only, the supplies after
the crossing are taken as the turnover above 100 000 EUR, each supply and each input scaled by that share (input
tax on the exempt part is not deductible, § 15 (2) Nr. 1). The crossing supply itself is taxable in full, so the
charge is a lower bound by at most one supply. -/
def ustAfterCrossing (co : Company) : Company :=
  let t := co.turnover
  let sc := fun (ss : List Supply) => ss.map fun (s : Supply) => { s with net := divR .down (s.net * (t - 100000)) t }
  { co with sales := sc co.sales, inputs := sc co.inputs }

def ustBusinessCharge (v : Vat) (g : CanonGlobal) (st : String) : Charge :=
  if !ustHasFacts g then v.businessCharge g.company st else
  if ustNeedsDatedSales g then
    ({ v with threshold := -1 }).businessCharge (ustAfterCrossing g.company)
      (st ++ "; UStG § 19 (1) Satz 1: prior year at most 25 000 EUR, current year over 100 000 EUR: ordinary VAT from the crossing supply, taken as the turnover above 100 000 EUR (annual total; inputs in the same share)")
  else
  let j := g.raw.getObjValD TaxKernel.K.«company».name
  let prior := TaxKernel.K.«vatPreviousYearTurnover».int j g.company.turnover
  let exempt := !TaxKernel.K.«vatExemptionWaived».bool j false && decide (prior ≤ 25000)
    && decide (g.company.turnover ≤ 100000)
  let applied := { v with threshold := if exempt then g.company.turnover else -1 }
  applied.businessCharge g.company (st ++ "; UStG § 19 (1)-(3): prior-year/current-year turnover and waiver stated separately")

def energie : Excise :=
  { rates := [{ good := .petrol, name := "Energiesteuer (Benzin)", perUnitNum := 65450, perUnitDen := 100000,
                statute := "EnergieStG § 2 (1) Nr. 1 b): 654,50 EUR / 1 000 l" },
              { good := .diesel, name := "Energiesteuer (Diesel)", perUnitNum := 47040, perUnitDen := 100000,
                statute := "EnergieStG § 2 (1) Nr. 4 b): 470,40 EUR / 1 000 l" },
              -- FT review (2026-11-21, second pass): EnergieStG § 2 (3) Nr. 1 b) "für 1 000 l ordnungsgemäß
              -- gekennzeichnete Gasöle ... mit einem Schwefelgehalt von höchstens 50 mg/kg 61,35 EUR" (heating oil)
              { good := .heatingOil, name := "Energiesteuer (Heizöl, gekennzeichnetes Gasöl)", perUnitNum := 6135, perUnitDen := 100000,
                statute := "EnergieStG § 2 (3) Nr. 1 b): 61,35 EUR / 1 000 l (gekennzeichnete Gasöle, höchstens 50 mg/kg Schwefel)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem energie_valid : TaxKernel.Global.Excise.wf energie = true := by decide

/-- Complete dates for the2025 qualified-product input boundary. -/
def productDate2025 (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    ys == "2025" && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0
  | _ => false

/-- UStG12(3)1/4, official text held at3July2025:
https://www.gesetze-im-internet.de/ustg_1980/__12.html.
The pv sub classifications are established legal facts: supply to the operator,
registered gross power<=30kWp OR installation on/near a qualifying residential
or public-interest building; installation services qualify only for those goods.
Ordinary electricity and medicines remain at19% under12(1). -/
def productRate (s : Spend) (x : SpendX) : Option Int :=
  if x.imported || s.amount < 0 then none else
  if DeGlobal.DeSub.ofText x.sub == DeGlobal.DeSub.unstated then some (ust.rateOf s.good) else
  match s.good with
  | .other =>
    if [DeGlobal.DeSub.«pvOperatorAtMost30kWp», DeGlobal.DeSub.«pvOperatorEligibleBuilding», DeGlobal.DeSub.«pvQualifyingInstallation»].contains (DeGlobal.DeSub.ofText x.sub) then some 0
    else if DeGlobal.DeSub.ofText x.sub == DeGlobal.DeSub.«pvNonqualifyingSupply» then some 1900 else none
  | .electricity => if DeGlobal.DeSub.ofText x.sub == DeGlobal.DeSub.«ordinaryElectricity» then some 1900 else none
  | .medicines => if DeGlobal.DeSub.ofText x.sub == DeGlobal.DeSub.«ordinaryMedicine» then some 1900 else none
  | _ => none

def qualifiedProductRoute (g : CanonGlobal) : Bool :=
  (consumptionX g).any (fun (_,x) => DeGlobal.DeScope.ofText x.sub == .scoped || DeGlobal.DeSub.ofText x.sub == DeGlobal.DeSub.«ordinaryElectricity» || DeGlobal.DeSub.ofText x.sub == DeGlobal.DeSub.«ordinaryMedicine»)

def qualifiedProductsReady (g : CanonGlobal) : Bool :=
  g.year == 2025 && (consumptionC g).all (fun (s,x,c) =>
    c.origin == TaxKernel.Global.OriginIn.absent && (x.date == TaxKernel.Global.DateIn.absent || productDate2025 x.date.text) && (productRate s x).isSome)

def qualifiedBasket (g : CanonGlobal) : List Charge :=
  if g.consumption.isEmpty then [] else
  if !qualifiedProductRoute g then
    [ust.basketCharge g.consumption "UStG § 12 (1), (2) Nr. 1 + Anlage 2, Nr. 10, 11; § 4 Nr. 8, 10, 12, 14, 21"]
  else if !qualifiedProductsReady g then [] else
  let due := isum ((consumptionX g).map fun (s,x) =>
    let r := (productRate s x).getD 0
    divR .down (s.amount * r) (BP+r))
  [charge .vat ust.name (isum (g.consumption.map (·.amount))) id (fun _ => due)
    (eventTag := some .basket) (bearer := .consumer)
    (statute := "UStG12(1),(3)1/4,2025: explicit qualifying operator solar supplies/installation0%; ordinary electricity/medicines19%; https://www.gesetze-im-internet.de/ustg_1980/__12.html")]

def consumption : Family :=
  { name := "5111 USt, 5121 EnergieSt", covers := [.vat, .excise],
    run := fun _ g _ =>
      qualifiedBasket g
      ++ energie.charges g.consumption
      ++ (if g.entity == .company && !g.company.sales.isEmpty then
            [ustBusinessCharge ust g "UStG §§ 12, 15, 19 (1) (25 000 €)"] else []) }

/-! ## 4300 Erbschaft- und Schenkungsteuer -/

def rowsI : List (Int × Int) := [(75000, 700), (300000, 1100), (600000, 1500), (6000000, 1900), (13000000, 2300), (26000000, 2700)]
def rowsII : List (Int × Int) := [(75000, 1500), (300000, 2000), (600000, 2500), (6000000, 3000), (13000000, 3500), (26000000, 4000)]
def rowsIII : List (Int × Int) := [(75000, 3000), (300000, 3000), (600000, 3000), (6000000, 3000), (13000000, 5000), (26000000, 5000)]

/-- § 19 (3): the excess may be covered by half (rate ≤ 30 %) or three quarters (rate > 30 %) of the excess value. -/
def relief19 (r : Int) : Int := if r ≤ 3000 then 5000 else 7500

def cls (allow : Int) (rows : List (Int × Int)) (top : Int) : TaxClass :=
  { allowance := allow, slab := rows, slabTop := top, relief := some relief19, baseRound := Rule.downTo 100 }

/-- § 15 / § 16: 0 spouse (I, 500 000), 1 child (I, 400 000), 2 grandchild (I, 200 000), 3 other class I (100 000),
4 class II (20 000), 5 class III (20 000). Parents: class I on death, class II for gifts; other relatives are taken
as class III (cousins; in-laws and step-parents, class II, are not distinguished by the input). -/
def classIdx (gift : Bool) (r : Relation) : Nat :=
  match r with
  | .spouse => 0 | .child => 1 | .grandchild => 2
  | .parent => if gift then 4 else 3
  | .sibling | .nieceNephew => 4
  | _ => 5

/-- § 17: on death, 256 000 for the spouse; for a child by age. -/
def versorgung (t : Transfer) : Int :=
  if t.kind == .gift then 0 else
  match t.relation with
  | .spouse => 256000
  | .child => if t.recipientAge ≤ 5 then 52000 else if t.recipientAge ≤ 10 then 41000 else if t.recipientAge ≤ 15 then 30700
              else if t.recipientAge ≤ 20 then 20500 else if t.recipientAge < 27 then 10300 else 0
  | _ => 0

def erbst (gift : Bool) : InheritanceTax :=
  { name := if gift then "Schenkungsteuer" else "Erbschaftsteuer", classOf := classIdx gift, lookbackYears := 10,
    extraAllowance := versorgung,
    classes := [cls 500000 rowsI 3000, cls 400000 rowsI 3000, cls 200000 rowsI 3000, cls 100000 rowsI 3000,
                cls 20000 rowsII 4300, cls 20000 rowsIII 5000] }

/-- § 14 (1) S. 4 and (3): never less than the tax on this acquisition alone, never more than half of it. -/
def erbstTax (t : Transfer) : Int :=
  let it := erbst (t.kind == .gift)
  let alone := it.taxOn t t.statutoryValue
  min (max (it.tax t) alone) (pos t.statutoryValue / 2)

/-- ErbStG10(2),(5)3 and17, readofficialtexts;37(21) makes the15000expense
lump sum applicable after2024. Costs are an allocated qualified amount, and survivor benefits
are their statutory capital value, neither inferred from the recipient share or annual pension.
https://www.gesetze-im-internet.de/erbstg_1974/__10.html
https://www.gesetze-im-internet.de/erbstg_1974/__17.html
Only complete domestic cash acquisitions without prior transfers or exempt assets use these facts. -/
def statedErbstReady25 (t : Transfer) (raw : Lean.Json) : Bool :=
  TaxKernel.K.«deCompleteAcquisitionFacts».bool raw && t.prior.isEmpty &&
    t.homeValue == 0 && t.businessValue == 0 &&
    TaxKernel.K.«deEstateExpenses».int raw (-1) >= 0 &&
    TaxKernel.K.«deSurvivorBenefitsCapitalValue».int raw (-1) >= 0

def statedErbst25 (t : Transfer) (raw : Lean.Json) : InheritanceTax :=
  { (erbst (t.kind == .gift)) with
    extraAllowance := fun a => if a.kind == .gift then 0 else
      pos (versorgung a - TaxKernel.K.«deSurvivorBenefitsCapitalValue».int raw 0) }

def statedErbstValue25 (t : Transfer) (raw : Lean.Json) : Int :=
  let value := pos (t.statutoryValue -
    (if t.kind == .inheritance then TaxKernel.K.«deEstateExpenses».int raw 0 else 0))
  if TaxKernel.K.«deTaxPaidByOther».bool raw then
    value + (statedErbst25 t raw).taxOn t value else value

/-- ErbStG14(1)3: a higher actual tax on prior acquisitions replaces the hypothetical
credit, subject to the minimum on the current acquisition and the50%limit in14(3).
https://www.gesetze-im-internet.de/erbstg_1974/__14.html
BMF H E14.1(3) independentlyprints800000spousegift/prior150000actual39000/final33000,
and500000childgift/prior300000actual49006/final11000.
Only an actual credit that dominates the unrestricted current-class tax on ALL prior value
is resolved here. It therefore also dominates any hypothetical credit reduced by allowances.
Smaller actual credits need historical consumed-allowance and relief facts; they retain the
existing route. Published prior value may be net enrichment after statutory asset relief. -/
def statedPriorPaid25 (t : Transfer) (raw : Lean.Json) : Option Int :=
  let records := (TaxKernel.K.«prior».arr raw).toList
  if t.prior.isEmpty || records.length != t.prior.length ||
      t.homeValue != 0 || t.businessValue != 0 ||
      !records.all (fun r => TaxKernel.K.«taxPaid».int r (-1) >= 0 &&
        TaxKernel.K.«yearsAgo».int r (-1) >= 0) then none else
  let it := erbst (t.kind == .gift)
  let paid := isum ((records.filter (fun r => TaxKernel.K.«yearsAgo».int r 10 < 10)).map
    (fun r => TaxKernel.K.«taxPaid».int r 0))
  let unrestricted := { (it.classFor t) with allowance := 0 }
  let upper := unrestricted.tax (unrestricted.baseRound.apply (pos (it.priorWithin t)))
  if paid >= upper then some paid else none

def erbstWithStatedPrior25 (t : Transfer) (raw : Lean.Json) : Int :=
  match statedPriorPaid25 t raw with
  | none => erbstTax t
  | some paid =>
    let it := erbst (t.kind == .gift)
    let current := it.taxOn t t.statutoryValue
    let combined := it.taxOn t (it.priorWithin t + t.statutoryValue)
    min (max (pos (combined - paid)) current) (pos t.statutoryValue / 2)

/-- ErbStG §14(1): "von derselben Person" and "dem letzten Erwerb die früheren
Erwerbe ... zugerechnet". Link ordinary cash gifts within the input year only
when both party identifiers and valid acquisition dates are supplied. The
existing explicit prior history remains authoritative; never add it twice.
Current official §14 and §37(18) (the 2020 amendment affects paragraph 2),
read 2026-11-27; existing 2025/2026 tariffs and allowances are unchanged.
Sources/hashes: jobs/owndeb/X-1b0c5fbf-law.json. -/
def ordinaryDatedCashGift (g : CanonGlobal) (t : Transfer) (r : Lean.Json) : Bool :=
  (g.year == 2025 || g.year == 2026) && t.kind == .gift && t.prior.isEmpty &&
  t.homeValue == 0 && t.businessValue == 0 && t.statutoryValue > 0 &&
  TaxKernel.K.«assetKind».str r "cash" == "cash" &&
  TaxKernel.K.«donorId».str r != "" && TaxKernel.K.«recipientId».str r != "" &&
  (dateKey? (TaxKernel.K.«date».str r)).isSome && dateYear? (TaxKernel.K.«date».str r) == some g.year &&
  !TaxKernel.K.«deTaxPaidByOther».bool r && !TaxKernel.K.«deCompleteAcquisitionFacts».bool r

def sameYearGiftPrior (g : CanonGlobal) (t : Transfer) (r : Lean.Json) : Transfer :=
  if !ordinaryDatedCashGift g t r then t else
  let earlier := g.transfers.zipIdx.filterMap fun (p, i) =>
    let q := (TaxKernel.K.«transfers».arr g.raw).getD i Lean.Json.null
    if ordinaryDatedCashGift g p q && p.relation == t.relation &&
        p.person == t.person && TaxKernel.K.«donorId».str q == TaxKernel.K.«donorId».str r &&
        TaxKernel.K.«recipientId».str q == TaxKernel.K.«recipientId».str r &&
        decide (TaxKernel.K.«date».str q < TaxKernel.K.«date».str r) then
      some (p.statutoryValue, (0 : Nat)) else none
  { t with prior := earlier }

/-- ErbStG §§10(1),14(1),(3): two current-year cash acquisitions can have a
determinate total without a determinate order. Do not assign a fictitious date,
a paid-tax assumption beyond the two ordinary assessments, or separate allowances. -/
def unorderedCashGiftPair (g : CanonGlobal) (conditional : Bool := false) : Option (List Charge) := do
  if (g.year != 2025 && g.year != 2026) || TaxKernel.K.«year».int g.raw != (g.year : Int) then none else
  let [first, second] := g.transfers | none
  let [left, right] := (TaxKernel.K.«transfers».arr g.raw).toList | none
  -- ErbStG §14(1): the explicitly indexed sole recipient ("person" or "recipient" index 0) needs no second name; never infer donor identity.
  let soleRecipient0 (raw : Json) : Bool :=
    match (raw.getObjVal? TaxKernel.K.«person».name).toOption, (raw.getObjVal? TaxKernel.K.«recipient».name).toOption with
    | some p, some r => p == toJson (0 : Nat) && r == toJson (0 : Nat)
    | some p, none => p == toJson (0 : Nat)
    | none, some r => r == toJson (0 : Nat)
    | none, none => false
  let recipientIdx (gift : Transfer) (raw : Json) : Nat :=
    match (raw.getObjVal? TaxKernel.K.«recipient».name).toOption.bind (fun v => v.getNat?.toOption) with
    | some n => n
    | none => gift.person
  let records := [left, right]
  let indexed := g.entity == .household && (TaxKernel.K.«adults».arr g.household.raw).size == 1 &&
    first.statutoryValue == second.statutoryValue && records.all (fun raw =>
      soleRecipient0 raw && (raw.getObjVal? TaxKernel.K.«recipientId».name).toOption.isNone)
  if conditional && !(records.all (fun raw => (raw.getObjVal? TaxKernel.K.«donorId».name).toOption.isNone)) then none else
  let simple (gift : Transfer) (raw : Json) : Bool :=
    let ordinaryKeys := match raw with
      | .obj fields => fields.toList.all (fun item =>
          ["id", "kind", "value", "relation", "assetKind", "person", "recipient", "donorId", "recipientId", "date", "year", "prior"].contains item.1)
      | _ => false
    let recipientOK := match (raw.getObjVal? TaxKernel.K.«person».name).toOption, (raw.getObjVal? TaxKernel.K.«recipient».name).toOption with
      | some p, some r => p == r && r.getNat?.toOption.isSome
      | none, some r => r.getNat?.toOption.isSome
      | _, none => true
    let dateOK := match raw.getObjVal? TaxKernel.K.«date».name with
      | .error _ => true
      | .ok (.str date) => (dateKey? date).isSome && dateYear? date == some g.year
      | _ => false
    let yearOK := match raw.getObjVal? TaxKernel.K.«year».name with
      | .error _ => true
      | .ok value => value == toJson g.year
    let noPrior := match raw.getObjVal? TaxKernel.K.«prior».name with
      | .error _ => true
      | .ok value => value == Json.arr #[]
    ordinaryKeys && recipientOK && dateOK && yearOK && noPrior && gift.prior.isEmpty && gift.kind == .gift &&
      TaxKernel.K.«kind».str raw == "gift" && TaxKernel.K.«relation».str raw == "unrelated" &&
      TaxKernel.K.«assetKind».str raw "cash" == "cash" && (conditional || TaxKernel.K.«donorId».str raw != "") &&
      (indexed || (TaxKernel.K.«recipientId».str raw != "" && TaxKernel.K.«donorId».str raw != TaxKernel.K.«recipientId».str raw)) &&
      gift.statutoryValue == TaxKernel.K.«value».int raw && gift.statutoryValue > 0
  if !simple first left || !simple second right || first.person != second.person ||
      recipientIdx first left != recipientIdx second right ||
      TaxKernel.K.«donorId».str left != TaxKernel.K.«donorId».str right || TaxKernel.K.«recipientId».str left != TaxKernel.K.«recipientId».str right then none else
  let leftDate := TaxKernel.K.«date».str left
  let rightDate := TaxKernel.K.«date».str right
  -- ErbStG §14(1): "Mehrere innerhalb von zehn Jahren von derselben Person anfallende Vermögensvorteile werden zusammengerechnet"; different dates do not prevent aggregation when donorId matches.
  if false then none else
  let tariff := erbst true
  let total := first.statutoryValue + second.statutoryValue
  let due := tariff.taxOn first total
  -- §14(1) Sätze 2–4, (3): check the credit, individual floor and half-value cap in both orders.
  let afterFirst := { second with prior := [(first.statutoryValue, 0)] }
  let afterSecond := { first with prior := [(second.statutoryValue, 0)] }
  if erbstTax first + erbstTax afterFirst != due || erbstTax second + erbstTax afterSecond != due then none else
  let statute := "ErbStG §§10(1),14(1),(3),15(1) III,16(1) Nr.7,19(1)"
  if first.statutoryValue == second.statutoryValue then
    let stage (gift : Transfer) (event : String) := charge .estate tariff.name gift.statutoryValue
      (fun value => tariff.taxableOf gift (tariff.priorWithin gift + value)) (fun _ => erbstTax gift)
      (event := event) (statute := statute)
    some [stage first "first of two equal cash acquisitions", stage afterFirst "second of two equal cash acquisitions"]
  else some [charge .estate tariff.name total (tariff.taxableOf first) (fun _ => due)
    (event := "two identified current-year cash gifts; aggregate tax") (statute := statute)]

/-- ErbStG §14(1): unidentified parties cannot be treated as the same donor. -/
def sameYearGiftUnsupported (g : CanonGlobal) : List String :=
  if g.transfers.length < 2 || (unorderedCashGiftPair g).isSome then [] else
  -- ErbStG §§10,14,16,19: unknown donor identity leaves conditional totals, not a determined separate assessment.
  if let some possible := unorderedCashGiftPair g true then
    let linked := possible.foldl (fun total item => total + item.due) (0 : Int)
    let unlinked := g.transfers.foldl (fun total item => total + erbstTax item) (0 : Int)
    [s!"ErbStG §14: donor identity undetermined. If the two gifts share a donor: EUR {linked}; if donors are distinct: EUR {unlinked}. The ledger shows the separate-donor scenario, not an established assessment."] else
  let records := (TaxKernel.K.«transfers».arr g.raw).toList
  let sameDate := records.zipIdx.any (fun (r, idx) => records.zipIdx.any (fun (other, otherIdx) =>
    idx < otherIdx && TaxKernel.K.«kind».str r == "gift" && TaxKernel.K.«kind».str other == "gift" &&
    TaxKernel.K.«date».str r != "" && TaxKernel.K.«date».str r == TaxKernel.K.«date».str other &&
    TaxKernel.K.«donorId».str r != "" && TaxKernel.K.«donorId».str r == TaxKernel.K.«donorId».str other &&
    TaxKernel.K.«recipientId».str r != "" && TaxKernel.K.«recipientId».str r == TaxKernel.K.«recipientId».str other))
  if sameDate then ["ErbStG §14: same-day transfer order, prior tax or special acquisition facts not determined"] else
  if g.transfers.zipIdx.any (fun (t, i) =>
      let r := (TaxKernel.K.«transfers».arr g.raw).getD i Lean.Json.null
      t.kind == .gift && t.prior.isEmpty && !ordinaryDatedCashGift g t r) then
    ["ErbStG §14: multiple gifts require donorId, recipientId and dated ordinary cash acquisitions, or explicit same-donor prior history; unlinked transfers assessed separately"] else []

def ordinaryErbschaft : Family :=
  { name := "4300 ErbSt", id := some DeGlobal.FamilyIds.fam4300Erbst, covers := [.estate],
    run := fun _ g _ =>
      if let some grouped := unorderedCashGiftPair g then grouped else
      let indexed := g.transfers.zipIdx.filter (fun (t, _) => t.relation != .charity)
      indexed.zipIdx.map fun ((t, rawIndex), i) =>
        let raw := (TaxKernel.K.«transfers».arr g.raw).getD rawIndex Lean.Json.null
        let t := sameYearGiftPrior g t raw -- ErbStG §14(1), same donor and recipient
        -- f29 parity correction (2026-11-26): these stated-fact rules (ot3) were on the 2025 key only. ErbStG § 14 (1)
        -- ("Mehrere innerhalb von zehn Jahren von derselben Person anfallende Vermögensvorteile werden in der Weise
        -- zusammengerechnet ...") and § 17 (1) ("ein besonderer Versorgungsfreibetrag von 256 000 Euro") as on
        -- gesetze-im-internet.de on 2026-11-26 are the text the 2025 rule follows; the model's 2026 plan holds
        -- §§ 16, 19 unchanged. Same rule on both keys.
        let stated := (g.year == 2025 || g.year == 2026) && statedErbstReady25 t raw
        let it := if stated then statedErbst25 t raw else erbst (t.kind == .gift)
        let value := if stated then statedErbstValue25 t raw else t.statutoryValue
        charge .estate it.name value (fun v => it.taxableOf t (it.priorWithin t + v))
          (fun _ => if stated then it.taxOn t value else
            if g.year == 2025 || g.year == 2026 then erbstWithStatedPrior25 t raw else erbstTax t)
          (event := s!"{if t.kind == .gift then "gift" else "inheritance"} {i + 1}")
          (statute := if stated then
            "ErbStG2025 §§10(2),(5)3,17 and37(21), §§15,16,19: statedallocatedestateexpenses andtax-exemptsurvivorbenefitcapital; third-party-tax assumption adds initiallycomputedtaxonce; no prioracquisitions/exemptassets"
            else "ErbStG § 10 (1) S. 6, § 14 (1), (3), §§ 15, 16, 17, 19 (1), (3)") }

/-- Separately stated taxable acquisition selects the statutory tariff stage. -/
def erbschaft : Family :=
  { ordinaryErbschaft with run := fun args g prior =>
      if ForeignEstate.enabled g then ForeignEstate.charges g
      else if EstateExtended.enabled g then EstateExtended.charges g
      else if EstateLimited.enabled g then EstateLimited.charges g
      else if EstateAnnuity.enabled g then EstateAnnuity.charges g
      else if EstateFacts.enabled g then EstateFacts.charges g
      else if AssessedEstate.enabled g then AssessedEstate.charges g
      else ordinaryErbschaft.run args g prior }

/-! ## 4400 Grunderwerbsteuer -/

def grest (g : CanonGlobal) : TransferDuty :=
  { name := "Grunderwerbsteuer", sched := Schedule.flat (TaxKernel.K.«deGrEStRateBp».int g.raw 350) }

def grunderwerb : Family :=
  { name := "4400 GrESt", covers := [.transactions],
    run := fun _ g _ => (grest g).charges g.purchases s!"GrEStG § 11 ({TaxKernel.K.«deGrEStRateBp».int g.raw 350} bp; Land rate by input), rounded down" (level := .state) }

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if ForeignEstate.enabled g then ["foreign inheritance credit at separately assessed stage: statutory foreign/total asset allocation supplied; valuation, exemptions, debt allocation, prior gifts, currency conversion and treaty calculations require further facts"] else []) ++
  (if qualifiedProductRoute g && !qualifiedProductsReady g then ["5111 grade C: qualified2025 domestic solar product facts and valid date required; imports and unknown classifications unpriced"] else []) ++
  (if g.company.lossesForward ≠ 0 then ["Gewerbesteuer: loss carry-forward (GewStG § 10a) not read; trade tax computed without it"] else [])
  ++ (if g.entity == .company && (TaxKernel.K.«deHebesatz».int g.raw 0) == 0 then ["Gewerbesteuer at the 2025 statutory minimum Hebesatz (200 %): give deHebesatz for the municipality"] else [])

  ++ sameYearGiftUnsupported g
  ++ (if g.transfers.any (·.relation == .charity) then ["ErbStG § 13 exemptions for charities not modelled"] else [])
  ++ (if g.transfers.any (fun t => t.homeValue ≠ 0 || t.businessValue ≠ 0) then ["ErbStG § 13 (1) Nr. 4b/4c family home and §§ 13a-13c business reliefs not modelled"] else [])
  ++ (if g.assets.any (·.kind.isRealEstate) then ["Grundsteuer (GrStG 2025 Messzahlen, municipal Hebesatz) not modelled in the pilot"] else [])
  ++ (if g.consumption.any (fun s => s.good == .spirits || s.good == .beer || s.good == .wine || s.good == .cigarettes || s.good == .tobaccoOther) then ["alcohol and tobacco duties not modelled in the pilot (VAT only)"] else [])

def model : GlobalModel :=
  { (GlobalModel.ofLine "DE" "Germany" "EUR" 2025 pitLine) with
    families := [corporate, capitalGains, consumption, erbschaft, grunderwerb], unsupported,
    notes := ["Germany 2025 kernel-2.0 pilot (global/pilots/de): statutes as archived in 2025"] }

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- Every 1.x output is unchanged: the PIT is the 1.x line function on the household's own line. -/
theorem model_pit (args : List String) (c : HouseholdLine) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = _root_.runHousehold (deOpts args) c.raw := rfl

/-! ## Checks against the statute's own arithmetic -/

-- KSt: 2 Mio profit, 5 Mio losses: 1 Mio + 70 % of 1 Mio offset, 15 % of 300 000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard kst.citTax { profit := 2000000, lossesForward := 5000000 } == 45000
-- § 8b: dividends from a 10 % holding 95 % exempt; from 9,99 % taxable
#guard kst.citTax { profit := 1000000, dividendsReceived := 1000000, participationBp := 1000 } == 7500
#guard kst.citTax { profit := 1000000, dividendsReceived := 1000000, participationBp := 999 } == 150000
-- GewSt: 1 Mio trade income, 400 % Hebesatz: 3,5 % × 1 Mio × 4 = 140 000; interest 600 000: + ¼ × 400 000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard gewerbesteuer 400 { profit := 1000000 } == 140000
#guard gewerbesteuer 400 { profit := 1000000, interestExpense := 600000 } == 140000 + 14000
-- § 8 Nr. 5: a 10 % holding's dividends come back into trade income, a 15 % holding's do not
#guard gewerbeertrag { profit := 1000000, dividendsReceived := 1000000, participationBp := 1000 } == 1000000
#guard gewerbeertrag { profit := 1000000, dividendsReceived := 1000000, participationBp := 1500 } == 50000
-- ErbSt: child inherits 475 000 at 30: 75 000 taxable at 7 %
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard erbstTax { kind := .inheritance, value := 475000, relation := .child, recipientAge := 30 } == 5250
-- § 19 (3): 75 100 taxable: 11 % would be 8 261; relief: 5 250 + half of 100
#guard erbstTax { kind := .inheritance, value := 475100, relation := .child, recipientAge := 30 } == 5300
-- § 17: a 4-year-old child: 52 000 more
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard erbstTax { kind := .inheritance, value := 475000, relation := .child, recipientAge := 4 } == 1610
-- § 14: second gift of 300 000 to a child after 300 000 four years before: tax on 600 000 less tax on 300 000
#guard erbstTax { kind := .gift, value := 300000, relation := .child, prior := [(300000, 4)] } == 22000
-- class III: 100 000 to an unrelated person: 80 000 at 30 %
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard erbstTax { kind := .inheritance, value := 100000, relation := .unrelated } == 24000
-- § 23 (3) S. 5: 999 € of private sale gains is exempt, 1 000 € is taxed in full
#guard s23Gain [{ kind := .realEstate, proceeds := 100999, cost := 100000, heldMonths := 24 }] == 0
#guard s23Gain [{ kind := .realEstate, proceeds := 101000, cost := 100000, heldMonths := 24 }] == 1000
#guard s23Gain [{ kind := .realEstate, proceeds := 200000, cost := 100000, heldMonths := 121 }] == 0
#guard s23Gain [{ kind := .home, proceeds := 200000, cost := 100000, heldMonths := 24, mainHome := true }] == 0
#guard ust.embedded { good := .food, amount := 107 } == 7
#guard energie.duty { good := .petrol, amount := 1700, quantity := 1000000 } == 654
#guard energie.duty { good := .heatingOil, amount := 1000, quantity := 1000000 } == 61

end DeGlobal

-- B4 excise statute tests: begin (expected values: the specific rate printed in the saved official text x a round quantity, arithmetic only; not the model's output)
-- provenance: statute (law/energiestg___2_20261211.txt: "0 12 49 der Kombinierten Nomenklatur a) mit einem Schwefelgehalt von mehr als 10 mg/kg 669,80 EUR, b) mit einem Schwefelgehalt von höchstens 10 mg/kg 654,50 EUR, 2. für 1 000 l Benzin der Unterpos", quoted; 654.50 EUR per 1 000 l Benzin, at most 10 mg/kg sulphur): 10,000 litres x 0.6545 = 6,545.0000
#guard (DeGlobal.energie.rates[0]!).specific { good := .petrol, amount := 0, quantity := 10000000 } == 6545
-- B4 excise statute tests: end

-- B6 statute tests: begin (euros, acquisitions without prior gifts; expected values by arithmetic from the anchored ErbStG § 19 (1) tables (DeGlobal/Anchors.lean) and the quoted ErbStG provisions; not the model's output)
/- ErbStG § 16 (1) allowances: spouse 500 000, child 400 000, class II / III 20 000; § 17 (1): spouse 256 000 more on death;
   § 10 (1) S. 6: taxable acquisition rounded down to 100; § 19 (1): the whole acquisition at the rate of its bracket;
   § 19 (3): above a bracket limit the tax is at most the tax at the limit plus half (rate up to 30 %) of the excess.
   child (age 30), inheritance 475 000: 75 000 x 7 % = 5 250
   child, 1 000 000: 600 000 x 15 % = 90 000
   child, 1 000 100: 600 100 x 19 % = 114 019 > 90 000 + 50 % x 100 = 90 050 -> 90 050
   child, gift 500 000: 100 000 x 11 % = 11 000 (§ 19 (3) bound 5 250 + 12 500 not reached)
   spouse, inheritance 1 000 000: 1 000 000 - 500 000 - 256 000 = 244 000 x 11 % = 26 840
   sibling (class II), inheritance 120 000: 100 000 x 20 % = 20 000
   unrelated (class III), inheritance 100 000: 80 000 x 30 % = 24 000 -/
-- provenance: statute (ErbStG § 19 (1) Steuerklassen I-III, via anchors anchor_DeGlobal_rowsI / anchor_DeGlobal_rowsII / anchor_DeGlobal_rowsIII; §§ 10 (1), 16, 17, 19 (3))
#guard DeGlobal.erbstTax { kind := .inheritance, value := 475000, relation := .child, recipientAge := 30 } == 5250
#guard DeGlobal.erbstTax { kind := .inheritance, value := 1000000, relation := .child, recipientAge := 30 } == 90000
#guard DeGlobal.erbstTax { kind := .inheritance, value := 1000100, relation := .child, recipientAge := 30 } == 90050
#guard DeGlobal.erbstTax { kind := .gift, value := 500000, relation := .child, recipientAge := 30 } == 11000
#guard DeGlobal.erbstTax { kind := .inheritance, value := 1000000, relation := .spouse, recipientAge := 60 } == 26840
#guard DeGlobal.erbstTax { kind := .inheritance, value := 120000, relation := .sibling } == 20000
#guard DeGlobal.erbstTax { kind := .inheritance, value := 100000, relation := .unrelated } == 24000
/- The same through the class tables of erbst directly (§ 14 bounds not involved): child 1 000 000 -> 90 000; sibling 120 000 -> 20 000; unrelated 100 000 -> 24 000. -/
-- provenance: statute (ErbStG § 19 (1), via anchors anchor_DeGlobal_rowsI / anchor_DeGlobal_rowsII / anchor_DeGlobal_rowsIII)
#guard (DeGlobal.erbst false).tax { kind := .inheritance, value := 1000000, relation := .child, recipientAge := 30 } == 90000
#guard (DeGlobal.erbst false).tax { kind := .inheritance, value := 120000, relation := .sibling } == 20000
#guard (DeGlobal.erbst false).tax { kind := .inheritance, value := 100000, relation := .unrelated } == 24000
-- B6 statute tests: end

-- B7 statute tests: begin (euros, 2026 company lines; expected values by arithmetic from the anchored GewStG § 11 measure (DeGlobal/Anchors.lean); not the model's output)
section B7GewSt
private def b7g (s : String) : TaxKernel.Global.CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
private def b7gewst (s : String) : List Int :=
  ((DeGlobal.corporate.run [] (b7g s) []).filter ((·.isId DeGlobal.ChargeIds.Gewerbesteuer))).map (·.due)
/- GewStG § 11 Abs. 1 Satz 3: the Gewerbeertrag "auf volle 100 Euro nach unten abzurunden"; Abs. 2: Steuermesszahl 3,5 %;
   § 16 Abs. 1: the measure times the Hebesatz (Abs. 4: at least 200 %); no Freibetrag for a corporation.
   Profit 100 099, Hebesatz 400 %: 100 000 x 3,5 % = 3 500 x 4 = 14 000; profit 100 000: 14 000;
   profit 200 000, Hebesatz 490 %: 7 000 x 4,9 = 34 300; profit 100 000 without a Hebesatz (200 %): 7 000. -/
-- provenance: statute (GewStG §§ 11 (1) Satz 3, (2), 16 (1), (4), via anchor anchor_DeGlobal_gewerbesteuerBase)
#guard ((DeGlobal.corporate.run [] (b7g "{\"id\":\"d\",\"year\":2026,\"entity\":\"company\",\"deHebesatz\":400,\"company\":{\"profit\":100099}}") []).filter (·.tax == "Gewerbesteuer")).map (·.due) == [14000]
#guard ((DeGlobal.corporate.run [] (b7g "{\"id\":\"d\",\"year\":2026,\"entity\":\"company\",\"deHebesatz\":400,\"company\":{\"profit\":100000}}") []).filter (·.tax == "Gewerbesteuer")).map (·.due) == [14000]
#guard ((DeGlobal.corporate.run [] (b7g "{\"id\":\"d\",\"year\":2026,\"entity\":\"company\",\"deHebesatz\":490,\"company\":{\"profit\":200000}}") []).filter (·.tax == "Gewerbesteuer")).map (·.due) == [34300]
#guard ((DeGlobal.corporate.run [] (b7g "{\"id\":\"d\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":100000}}") []).filter (·.tax == "Gewerbesteuer")).map (·.due) == [7000]
end B7GewSt
-- B7 statute tests: end

-- B9 statute tests: begin (Energiesteuer at a large quantity, wrong-number detection)
/- B9: the existing guards use 1 000 litres (654,50 -> 654; 61,35 -> 61) and no diesel at all. EnergieStG § 2 (1) Nr. 1 b)
654,50 EUR and Nr. 4 b) 470,40 EUR, § 2 (3) Nr. 1 b) 61,35 EUR je 1 000 l (law/energiestg___2_20261211.txt; the 2026 family
DeGlobal.Y2026.Consumption.consumption charges `energie`): 1 234 567 l of petrol -> 808 024,10 -> 808 024; of diesel ->
580 740,32 -> 580 740; of heating oil -> 75 740,68 -> 75 740 (euros, rounded down). -/
-- provenance: statute (EnergieStG § 2 (1) Nr. 1 b), Nr. 4 b), (3) Nr. 1 b), law/energiestg___2_20261211.txt, via anchors anchor_DeGlobal_energie_a / anchor_DeGlobal_energie_b)
#guard [TaxKernel.Global.Good.petrol, .diesel, .heatingOil].map (fun g => DeGlobal.energie.duty { good := g, amount := 1, quantity := 1234567000 }) == [808024, 580740, 75740]
-- B9 statute tests: end
