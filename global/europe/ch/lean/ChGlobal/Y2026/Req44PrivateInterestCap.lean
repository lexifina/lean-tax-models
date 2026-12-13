import ChGlobal.Y2026.PitLine
import ChGlobal.Y2026.Cantons
import TaxKernel.Keys

/-!
# Switzerland 2026: private debt interest deduction cap including Art. 20a investment income

## Official 2026 statutory sources (verified held copies)
1. **DBG — Bundesgesetz über die direkte Bundessteuer (SR 642.11, Stand am 1. Januar 2026)**
   - Held copy: `exchange/law/CH/ch_dbg_20260101.pdf`
   - URL: `https://www.fedlex.admin.ch/filestore/fedlex.data.admin.ch/eli/cc/1991/1184_1184_1184/20260101/de/pdf-a/fedlex-data-admin-ch-eli-cc-1991-1184_1184_1184-20260101-de-pdf-a.pdf`
   - SHA-256: `36fd1db1b4176230e19ea1ebe4241704155caa8fbcb93d2ff553e13613c90279`
   - **Art. 33 Abs. 1 lit. a**: *"Von den Einkünften werden abgezogen: a. die privaten Schuldzinsen im Umfang der
     nach den Artikeln 20, 20a und 21 steuerbaren Vermögenserträge und weiterer 50 000 Franken. Nicht abzugsfähig
     sind Schuldzinsen für Darlehen, die eine Kapitalgesellschaft einer an ihrem Kapital massgeblich beteiligten
     oder ihr sonst wie nahe stehenden natürlichen Person zu Bedingungen gewährt, die erheblich von den im
     Geschäftsverkehr unter Dritten üblichen Bedingungen abweichen;"*
   - **Art. 20 Abs. 1bis**: *"Dividenden, Gewinnanteile, Liquidationsüberschüsse und geldwerte Vorteile aus Aktien,
     Anteilen an Gesellschaften mit beschränkter Haftung, Genossenschaftsanteilen und Partizipationsscheinen ...
     sind im Umfang von 70 Prozent steuerbar, wenn diese Beteiligungsrechte mindestens 10 Prozent des Grund- oder
     Stammkapitals einer Kapitalgesellschaft oder Genossenschaft darstellen."*
   - **Art. 20a Abs. 1**: *"Als Ertrag aus beweglichem Vermögen im Sinne von Artikel 20 Absatz 1 Buchstabe c gilt
     auch:"*
     - **lit. a** (indirekte Teilliquidation): *"der Erlös aus dem Verkauf einer Beteiligung von mindestens 20
       Prozent am Grund- oder Stammkapital einer Kapitalgesellschaft oder Genossenschaft aus dem Privatvermögen in
       das Geschäftsvermögen einer anderen natürlichen oder einer juristischen Person, soweit innert fünf Jahren
       nach dem Verkauf, unter Mitwirkung des Verkäufers, nicht betriebsnotwendige Substanz ausgeschüttet wird, die
       im Zeitpunkt des Verkaufs bereits vorhanden und handelsrechtlich ausschüttungsfähig war..."*
     - **lit. b** (Transponierung): *"der Erlös aus der Übertragung einer Beteiligung am Grund- oder Stammkapital
       einer Kapitalgesellschaft oder Genossenschaft aus dem Privatvermögen in das Geschäftsvermögen einer
       Personenunternehmung oder einer juristischen Person, an welcher der Veräusserer oder Einbringer nach der
       Übertragung zu mindestens 50 Prozent am Kapital beteiligt ist, soweit die gesamthaft erhaltene Gegenleistung
       die Summe aus dem Nennwert der übertragenen Beteiligung und den Reserven aus Kapitaleinlagen nach Artikel 20
       Absätze 3–7 übersteigt..."*
2. **StHG — Steuerharmonisierungsgesetz (SR 642.14, Stand am 1. Januar 2025, in force 2026)**
   - Held copy: `global/europe/ch/law/sthg_20250101.html`
   - URL: `https://fedlex.data.admin.ch/filestore/fedlex.data.admin.ch/eli/cc/1991/1256_1256_1256/20250101/de/html/fedlex-data-admin-ch-eli-cc-1991-1256_1256_1256-20250101-de-html-12.html`
   - SHA-256: `4a0aaa47bed0073d3bde7a492d735106bdb4f910b8f3998a3fc3ff50dc12c35a`
   - **Art. 9 Abs. 2 lit. a**: *"die privaten Schuldzinsen im Umfang des nach den Artikeln 7 und 7a steuerbaren
     Vermögensertrages und weiterer 50 000 Franken;"*
3. **StG ZH — Steuergesetz des Kantons Zürich (LS 631.1, Nachtrag 132, Stand am 1. April 2026)**
   - Held copy: `exchange/law/CH/ch_stgzh_132_adj35.pdf`
   - SHA-256: `7b1ed7b46ed0c4801993857424480805e493127835f54f430285c286ee4cb6d7`
   - **§ 20 Abs. 2**: *"sind im Umfang von 50 Prozent steuerbar, wenn diese Beteiligungsrechte mindestens 10 Prozent
     des Grund- oder Stammkapitals einer Kapitalgesellschaft oder Genossenschaft darstellen."*
   - **§ 20 a Abs. 1**: *"Als Vermögensertrag im Sinne von § 20 Abs. 1 lit. c gilt auch:"* (lit. a indirect partial
     liquidation, lit. b transposition).
   - **§ 31 Abs. 1 lit. a**: *"die privaten Schuldzinsen im Umfang der nach den §§ 20, 20 a und 21 steuerbaren
     Vermögenserträge und weiterer Fr. 50 000"* (no statutory second sentence matching DBG Art. 33 Abs. 1 lit. a).

## Statutory conditions & modelling status
- Cap formula `CHF 50,000 + taxable investment returns (Arts. 20, 20a, 21 / §§ 20, 20a, 21)`: **modelled** (per layer,
  using the layer's partial taxation rate: 70% federal, 50% Canton/City of Zürich when qualifying).
- Partial taxation threshold ≥ 10% participation (DBG Art. 20 Abs. 1bis; StG ZH § 20 Abs. 2): **input flag**
  (`art20aQualifying`, `iplQualifying`, `art20aParticipationPct`, or `qualifying`; `indirectPartialLiquidation`
  defaults to qualifying because sole-seller Art. 20a Abs. 1 lit. a requires ≥ 20% participation; generic
  `art20aIncome` and `transpositionIncome` default to non-qualifying because Art. 20a Abs. 1 lit. b has no 10%
  minimum since 2020).
- Substantive qualification of Art. 20a Abs. 1 lit. a (≥ 20% sale, 5-year distribution, seller cooperation, existing
  distributable non-operating substance) and lit. b (≥ 50% post-transfer stake, excess over nominal value + KER):
  **input flag** (gross taxable Art. 20a proceeds supplied as input).
- DBG Art. 33 Abs. 1 lit. a second sentence (non-arm's-length shareholder loan interest disallowance): **input flag**
  on the federal layer (`nonArmLengthShareholderLoanInterest` / `chNonArmLengthLoanInterest`).
- Non-Zürich cantonal tax (StHG Art. 7a, 9 Abs. 2 lit. a): **not modelled** (federal DBG adjustment is applied;
  cantonal adjustment is applied for Canton/City of Zürich only).

## Input keys read (new and example keys)
- Per-adult investment income on `household.adults[i]` (not parsed by `TaxKernel.HouseholdLine.parseAdult`):
  - `interest`, `dividends`, `rentalIncome` (alias `rental`)
  - `art20aIncome`, `chArt20aIncome`
  - `indirectPartialLiquidation`, `chIndirectPartialLiquidation`
  - `transpositionIncome`, `chTranspositionIncome`
- Household-level Art. 20a income (on `household` or top-level record):
  - `art20aIncome`, `chArt20aIncome`
  - `indirectPartialLiquidation`, `chIndirectPartialLiquidation`
  - `transpositionIncome`, `chTranspositionIncome`
- Qualification flags (on `household` or top-level record):
  - `art20aQualifying` (Bool), `iplQualifying` (Bool), `art20aParticipationPct` (Int), fallback `qualifying` (Bool)
- Private debt interest (read when `household.chPrivateDebtInterest` is absent, avoiding double-counting):
  - `household.deductions.privateInterest`, `household.deductions.privateDebtInterest`, `household.privateInterest`,
    `deductions.privateInterest`, `deductions.privateDebtInterest`
- Non-arm's-length shareholder loan interest (DBG Art. 33 Abs. 1 lit. a sentence 2, federal layer):
  - `household.nonArmLengthShareholderLoanInterest`, `household.chNonArmLengthLoanInterest`,
    `household.deductions.nonArmLengthShareholderLoanInterest`
-/

namespace ChGlobal.Y2026.Req44PrivateInterestCap
open TaxKernel TaxKernel.Global Lean

private def intKey (j : Json) (k : String) : Int :=
  match j.getObjVal? k with
  | .ok v => (v.getInt?).toOption.getD 0
  | .error _ => 0

private def boolKey? (j : Json) (k : String) : Option Bool :=
  match j.getObjVal? k with
  | .ok v => (v.getBool?).toOption
  | .error _ => none

private def intKey? (j : Json) (k : String) : Option Int :=
  match j.getObjVal? k with
  | .ok v => (v.getInt?).toOption
  | .error _ => none

private def firstOpt {α : Type} : List (Option α) → Option α
  | [] => none
  | some x :: _ => some x
  | none :: xs => firstOpt xs

private def firstPos (xs : List Int) : Int :=
  match xs.find? (fun x => decide (x > 0)) with
  | some x => x
  | none => 0

private def adultsJson (g : CanonGlobal) : List Json :=
  match g.household.raw.getObjValD TaxKernel.K.«adults».name with
  | .arr xs => xs.toList
  | _ => []

private structure AdultInv where
  interest : Int := 0
  dividends : Int := 0
  rental : Int := 0
  ipl : Int := 0
  transp : Int := 0
  deriving Repr, Inhabited

private def parseAdultInv (j : Json) : AdultInv :=
  { interest := pos (intKey j "interest"),
    dividends := pos (intKey j "dividends"),
    rental := pos (intKey j "rentalIncome" + intKey j "rental"),
    ipl := pos (intKey j "indirectPartialLiquidation" + intKey j "chIndirectPartialLiquidation"),
    transp := pos (intKey j "art20aIncome" + intKey j "chArt20aIncome" +
                   intKey j "transpositionIncome" + intKey j "chTranspositionIncome") }

private structure ExtraInputs where
  adults : List AdultInv := []
  hhIpl : Int := 0
  hhTransp : Int := 0
  iplQual : Bool := true
  transpQual : Bool := false
  basePrivInt : Int := 0
  extraPrivInt : Int := 0
  nonArmLength : Int := 0
  deriving Repr, Inhabited

private def parseExtra (g : CanonGlobal) : ExtraInputs :=
  let h := g.household.raw
  let r := g.raw
  let hd := h.getObjValD TaxKernel.K.«deductions».name
  let rd := r.getObjValD TaxKernel.K.«deductions».name
  let adults := (adultsJson g).map parseAdultInv
  let hhIpl := pos (firstPos [intKey h "indirectPartialLiquidation", intKey h "chIndirectPartialLiquidation",
                              intKey r "indirectPartialLiquidation", intKey r "chIndirectPartialLiquidation"])
  let hhTransp :=
    pos (firstPos [intKey h "art20aIncome", intKey h "chArt20aIncome",
                   intKey r "art20aIncome", intKey r "chArt20aIncome"]) +
    pos (firstPos [intKey h "transpositionIncome", intKey h "chTranspositionIncome",
                   intKey r "transpositionIncome", intKey r "chTranspositionIncome"])
  let pct? := firstOpt [intKey? h "art20aParticipationPct", intKey? r "art20aParticipationPct"]
  let pctQual? := pct?.map (fun p => decide (p ≥ 10))
  let art20aQ? := firstOpt [boolKey? h "art20aQualifying", boolKey? r "art20aQualifying"]
  let iplQ? := firstOpt [boolKey? h "iplQualifying", boolKey? r "iplQualifying"]
  let qual? := firstOpt [boolKey? h "qualifying", boolKey? r "qualifying"]
  -- DBG Art. 20a Abs. 1 lit. a (≥20% sole sale => ≥10% qualifying under Art. 20 Abs. 1bis / StG ZH § 20 Abs. 2)
  let iplQual := (firstOpt [iplQ?, art20aQ?, pctQual?, qual?]).getD true
  -- DBG Art. 20a Abs. 1 lit. b (no 10% minimum since 1.1.2020) and generic art20aIncome
  let transpQual := (firstOpt [art20aQ?, pctQual?, qual?]).getD false
  let basePrivInt := pos ((g.household.int? "chPrivateDebtInterest").getD 0)
  let extraPrivInt := pos (firstPos [
    intKey hd "privateInterest", intKey hd "privateDebtInterest",
    intKey h "privateInterest", intKey h "privateDebtInterest",
    intKey rd "privateInterest", intKey rd "privateDebtInterest"])
  let nonArmLength := pos (firstPos [
    intKey h "nonArmLengthShareholderLoanInterest", intKey h "chNonArmLengthLoanInterest",
    intKey hd "nonArmLengthShareholderLoanInterest", intKey hd "chNonArmLengthLoanInterest",
    intKey r "nonArmLengthShareholderLoanInterest", intKey r "chNonArmLengthLoanInterest"])
  { adults, hhIpl, hhTransp, iplQual, transpQual, basePrivInt, extraPrivInt, nonArmLength }

private def isActive (g : CanonGlobal) (e : ExtraInputs) : Bool :=
  g.entity == .household &&
  (e.hhIpl > 0 || e.hhTransp > 0 ||
   (e.basePrivInt == 0 && e.extraPrivInt > 0) ||
   e.nonArmLength > 0 ||
   e.adults.any fun a => a.interest > 0 || a.dividends > 0 || a.rental > 0 || a.ipl > 0 || a.transp > 0)

/-- Return record extended with Art. 20a investment income and federal non-arm's-length loan disallowance. -/
private structure Ret20a where
  ret : ChTax26.Ret
  iplGross : Int := 0
  iplQual : Bool := true
  transpGross : Int := 0
  transpQual : Bool := false
  nonArmLength : Int := 0
  deriving Repr, Inhabited

/-- Taxable Art. 20a investment income in Rappen for a given tax layer (DBG: 70% if qualifying; StG ZH: 50% if qualifying). -/
def art20aTaxableRp (L : ChTax26.Layer) (iplGross : Int) (iplQual : Bool) (transpGross : Int) (transpQual : Bool) : Int :=
  let iplRp := if iplQual then iplGross * L.qualDivBp / 100 else 100 * iplGross
  let trRp := if transpQual then transpGross * L.qualDivBp / 100 else 100 * transpGross
  iplRp + trRp

/-- Private debt interest deduction in Rappen (DBG Art. 33 Abs. 1 lit. a / StG ZH § 31 Abs. 1 lit. a):
`min(eligible private debt interest, CHF 50,000 + taxable Arts. 20, 20a and 21 investment returns)`. -/
def privateInterestCapRp (L : ChTax26.Layer) (isFed : Bool) (r : Ret20a) : Int :=
  let base := r.ret
  let divRp := if base.qualifying then base.dividends * L.qualDivBp / 100 else 100 * base.dividends
  let a20aRp := art20aTaxableRp L r.iplGross r.iplQual r.transpGross r.transpQual
  let returnsRp := 100 * (base.interest + base.rental) + divRp + a20aRp
  let eligible := pos (base.privateInterest - (if isFed then r.nonArmLength else 0))
  min (100 * eligible) (pos returnsRp + 5000000)

private def netBeforeGiftsRp20a (cv : ChTax26.Conv) (L : ChTax26.Layer) (isFed : Bool) (r : Ret20a) : Int :=
  let base := r.ret
  ChTax26.incomeRp L base + art20aTaxableRp L r.iplGross r.iplQual r.transpGross r.transpQual
    - sumInts (base.persons.map (ChTax26.berufRp cv))
    - sumInts (base.persons.map ChTax26.contribRp)
    - ChTax26.insRp cv L base
    - ChTax26.twoEarnerRp cv L base
    - privateInterestCapRp L isFed r

private def taxable20a (cv : ChTax26.Conv) (L : ChTax26.Layer) (isFed : Bool) (r : Ret20a) : Int :=
  let nbg := netBeforeGiftsRp20a cv L isFed r
  let gifts := if r.ret.charitable < 100 then 0 else min (100 * r.ret.charitable) (pos nbg / 5)
  let t := pos (nbg - gifts - ChTax26.socialDedRp L r.ret) / 100
  t / 100 * 100

private def assess20a (o : ChTax26.Opts) (cv : ChTax26.Conv) (church : Option String) (r : Ret20a) : ChTax26.Result :=
  let F := ChTax26.fedFor r.ret.yr
  let fti := taxable20a cv (ChTax26.fedLayerY F) true r
  let before := ChTax26.fedBeforeCreditRp o.bandsum r.ret fti
  let fed := ChTax26.fedFinalRp before r.ret.kidCredits F.childCreditRp
  let zti := taxable20a cv (ChTax26.zhLayerY F) false r
  let simple := ChTax26.zhSimpleRp r.ret zti
  let canton := ChTax26.multRp F.zhCanton simple
  let city := if o.cantonOnly then 0 else ChTax26.multRp (if r.ret.yr == 2026 then ChTax26.zhCity2026 else ChTax26.zhCityMult) simple
  let ch := match ChTax26.churchMult church with | some m => ChTax26.multRp m simple | none => 0
  let pers := if o.cantonOnly then 0 else ChTax26.zhPersonalTax * r.ret.persons.length
  { fedRp := fed, fedBeforeRp := before, fedTaxable := fti, zhTaxable := zti, zhSimpleRp := simple,
    cantonRp := canton, cityRp := city, churchRp := ch, personal := pers }

private structure EvalOut where
  fedChf : Int
  localChf : Int
  fedTaxable : Int
  zhTaxable : Int
  deriving Repr, Inhabited

private def evalUpdated (o : ChTax26.Opts) (c0 : HouseholdLine) (e : ExtraInputs) : EvalOut :=
  let c : HouseholdLine := { c0 with year := 2026 }
  let cv : ChTax26.Conv := { berufBeforeBvg := o.oecd, insLiteral := o.insLiteral }
  let ps0 := (c.adults.zipIdx).map fun (a, i) => ChTax26.personOf o c i a
  let ps := ChTax26.allocate3a c ps0
  let n := c.nChildren
  let full := sumInts (c.children.map fun k => ChTax26.famAllowance o.oecd k.age c.year)
  let qual := (c.bool? "qualifying").getD false
  let church := match o.church with | some s => some s | none => c.str? "church"
  let totalPrivInt := if e.basePrivInt > 0 then e.basePrivInt else e.extraPrivInt
  let sumA (f : AdultInv → Int) := sumInts (e.adults.map f)
  let aInv (i : Nat) : AdultInv := (e.adults[i]?).getD {}
  let retsOf (allowTx : Int) : List Ret20a :=
    match ps with
    | [a, b] =>
      if c.married then
        [{ ret := { persons := [a, b], married := true, kidHalves := 2 * n, kidCredits := n,
                    interest := c.interest + sumA (·.interest),
                    dividends := c.dividends + sumA (·.dividends),
                    qualifying := qual,
                    rental := c.rentalIncome + ChTax26.chEmwNet c + sumA (·.rental),
                    famAllow := allowTx, charitable := c.charitable,
                    privateInterest := totalPrivInt, yr := c.year },
           iplGross := e.hhIpl + sumA (·.ipl), iplQual := e.iplQual,
           transpGross := e.hhTransp + sumA (·.transp), transpQual := e.transpQual,
           nonArmLength := e.nonArmLength }]
      else
        let aFirst := decide (a.wage + a.self + a.pension ≥ b.wage + b.self + b.pension)
        let mk (p : ChTax26.Person) (ai : AdultInv) (main : Bool) (inv : Int → Int) : Ret20a :=
          { ret := { persons := [p], married := false, parent := main && n > 0, kidHalves := n,
                     kidCredits := if main then n else 0,
                     interest := inv c.interest + ai.interest,
                     dividends := inv c.dividends + ai.dividends,
                     qualifying := qual,
                     rental := inv (c.rentalIncome + ChTax26.chEmwNet c) + ai.rental,
                     famAllow := if main then allowTx else 0,
                     charitable := inv c.charitable,
                     privateInterest := inv totalPrivInt, yr := c.year },
            iplGross := inv e.hhIpl + ai.ipl, iplQual := e.iplQual,
            transpGross := inv e.hhTransp + ai.transp, transpQual := e.transpQual,
            nonArmLength := inv e.nonArmLength }
        [mk a (aInv 0) aFirst half1, mk b (aInv 1) (!aFirst) half2]
    | _ =>
      let p := ps.headD {}
      [{ ret := { persons := [p], married := c.married, parent := n > 0, kidHalves := 2 * n, kidCredits := n,
                  interest := c.interest + sumA (·.interest),
                  dividends := c.dividends + sumA (·.dividends),
                  qualifying := qual,
                  rental := c.rentalIncome + ChTax26.chEmwNet c + sumA (·.rental),
                  famAllow := allowTx, charitable := c.charitable,
                  privateInterest := totalPrivInt, yr := c.year },
         iplGross := e.hhIpl + sumA (·.ipl), iplQual := e.iplQual,
         transpGross := e.hhTransp + sumA (·.transp), transpQual := e.transpQual,
         nonArmLength := e.nonArmLength }]
  let fedTi0 := sumInts ((retsOf 0).map fun r => taxable20a cv (ChTax26.fedLayerY (ChTax26.fedFor r.ret.yr)) true r)
  let allow := if ChTax26.famzgEntitled c.year (ps.map fun p => p.wage + p.self) fedTi0 n then full else 0
  let allowTx := if o.allowInIncome then allow else 0
  let rets := retsOf allowTx
  let res := rets.map (assess20a o cv church)
  let s (f : ChTax26.Result → Int) := sumInts (res.map f)
  let cap := (c.int? "capitalWithdrawal").getD 0
  let capParent : Bool := !c.married && decide (n > 0) &&
    (match ps with | [a, b] => decide (a.wage + a.self + a.pension ≥ b.wage + b.self + b.pension) | _ => true)
  let capFedRp := ChTax26.fedCapitalRp (c.married || capParent) cap c.year
  let capSimple := ChTax26.zhCapitalSimpleRp (c.married || capParent) cap c.year
  let capLocalRp := ChTax26.multRp (ChTax26.fedFor c.year).zhCanton capSimple +
    (if o.cantonOnly then 0 else ChTax26.multRp ChTax26.zhCity2026 capSimple) +
    (match ChTax26.churchMult church with | some m => ChTax26.multRp m capSimple | none => 0)
  let fedRp := s (·.fedRp) + capFedRp
  let localRp := s (·.cantonRp) + s (·.cityRp) + s (·.churchRp) + 100 * s (·.personal) + capLocalRp
  { fedChf := ChTax26.rpToChf fedRp, localChf := ChTax26.rpToChf localRp,
    fedTaxable := s (·.fedTaxable), zhTaxable := s (·.zhTaxable) }

def charges (args : List String) (g : CanonGlobal) (_prev : List Charge) : List Charge :=
  let e := parseExtra g
  if !isActive g e then [] else
  let o := ChTax26.parseOpts args {}
  let baseOut := ChTax26.out o { g.household with year := 2026 }
  let upd := evalUpdated o g.household e
  let deltaFed := upd.fedChf - baseOut.incomeTax
  let deltaLocal := upd.localChf - baseOut.localIncomeTax
  let applyLocal := !ChGlobal.Y2026.Cantons.isOther g && !ChGlobal.Y2026.Cantons.regionalRoute args g
  (if deltaFed != 0 then
    [flatCharge .pit "direkte Bundessteuer (DBG Art. 33 Abs. 1 lit. a / Art. 20a)" deltaFed
      (level := .central) (base := upd.fedTaxable)
      (statute := "DBG Art. 20, 20a, 21, 33 Abs. 1 lit. a, 36 (SR 642.11, Stand 1.1.2026): private debt interest cap CHF 50,000 + taxable Arts. 20, 20a, 21 investment income")]
   else []) ++
  (if applyLocal && deltaLocal != 0 then
    [flatCharge .pit "Staats- und Gemeindesteuer ZH (StG ZH § 31 Abs. 1 lit. a / § 20a)" deltaLocal
      (level := .local) (base := upd.zhTaxable)
      (statute := "StG ZH §§ 20, 20a, 21, 31 Abs. 1 lit. a, 35 (LS 631.1, Nachtrag 132, Stand 1.4.2026); StHG Art. 7a, 9 Abs. 2 lit. a")]
   else [])

def family : Family :=
  { name := "1100 private debt interest cap including Art. 20a investment income (DBG Art. 33(1)(a) & 20a; StG ZH § 31(1)(a) & § 20a)",
    covers := [],
    run := charges }

def unsupported (g : CanonGlobal) : List String :=
  let e := parseExtra g
  if !isActive g e then [] else
  (if ChGlobal.Y2026.Cantons.isOther g then
    ["Art. 20a / private debt interest cap (StHG Art. 7a, 9 Abs. 2 lit. a): federal DBG Art. 33 Abs. 1 lit. a adjustment applied; non-Zürich cantonal adjustment not modelled"]
   else []) ++
  (if e.nonArmLength > 0 && !ChGlobal.Y2026.Cantons.isOther g then
    ["nonArmLengthShareholderLoanInterest: applied on the federal layer (DBG Art. 33 Abs. 1 lit. a sentence 2); StG ZH § 31 Abs. 1 lit. a has no matching statutory second sentence"]
   else [])

/-! ## Guards -/
private def mkTestG (hh : Json) : CanonGlobal :=
  let root := Json.mkObj [("schema", "global/2.0"), ("id", "t"), ("country", "CH"),
                          ("year", (2026 : Nat)), ("entity", "household"), ("household", hh)]
  match parseGlobal root with
  | .ok g => g
  | .error _ => default

-- 1. Ordinary household without new keys: zero charges (zero regression)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (charges [] (mkTestG (Json.mkObj [("id", "h0"), ("adults", Json.arr #[Json.mkObj [("age", (45 : Nat)), ("wages", (150000 : Nat))]])])) []).isEmpty

-- 2. Prompt example CH_int33: wages 150k, adult interest 10k, adult dividends 100k, deductions.privateInterest 80k
-- Cap = 50,000 + 110,000 = 160,000 >= 80,000 => full 80,000 deductible (net +30,000 taxable income vs wages-only)
private def exChInt33 : CanonGlobal :=
  mkTestG (Json.mkObj [
    ("id", "CH_int33"), ("country", "CH"), ("year", (2026 : Nat)),
    ("adults", Json.arr #[Json.mkObj [("age", (45 : Nat)), ("wages", (150000 : Nat)),
                                      ("interest", (10000 : Nat)), ("dividends", (100000 : Nat))]]),
    ("deductions", Json.mkObj [("privateInterest", (80000 : Nat))])])

-- Matches household-level interest 10k + dividends 100k + chPrivateDebtInterest 80k identically
private def exChInt33Canon : HouseholdLine :=
  match parseCanon (Json.mkObj [
    ("id", "CH_int33_c"), ("year", (2026 : Nat)),
    ("adults", Json.arr #[Json.mkObj [("age", (45 : Nat)), ("wages", (150000 : Nat))]]),
    ("interest", (10000 : Nat)), ("dividends", (100000 : Nat)), ("chPrivateDebtInterest", (80000 : Nat))]) with
  | .ok c => c
  | .error _ => default

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard
  let cs := charges [] exChInt33 []
  let base := ChTax26.out {} { exChInt33.household with year := 2026 }
  let want := ChTax26.out {} exChInt33Canon
  let totFed := base.incomeTax + sumInts ((cs.filter (·.level == .central)).map (·.due))
  let totLoc := base.localIncomeTax + sumInts ((cs.filter (·.level == .local)).map (·.due))
  totFed == want.incomeTax && totLoc == want.localIncomeTax

-- 3. Art. 20a non-qualifying (100% taxable): art20aIncome 100k, interest 10k, privateInterest 150k
-- Cap = 50,000 + 10,000 + 100,000 = 160,000 >= 150,000 => full 150,000 deductible (net -40,000 vs wages-only)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard
  let Lf := ChTax26.fedLayerY (ChTax26.fedFor 2026)
  let Lz := ChTax26.zhLayerY (ChTax26.fedFor 2026)
  let r : Ret20a := { ret := { persons := [], interest := 10000, privateInterest := 150000, yr := 2026 },
                      transpGross := 100000, transpQual := false }
  privateInterestCapRp Lf true r == 15000000 && privateInterestCapRp Lz false r == 15000000

-- 4. Art. 20a qualifying (indirect partial liquidation ≥20% => 70% federal / 50% ZH):
-- iplGross 100k, interest 10k, privateInterest 150k => fed cap 50k+10k+70k = 130k, ZH cap 50k+10k+50k = 110k
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard
  let Lf := ChTax26.fedLayerY (ChTax26.fedFor 2026)
  let Lz := ChTax26.zhLayerY (ChTax26.fedFor 2026)
  let r : Ret20a := { ret := { persons := [], interest := 10000, privateInterest := 150000, yr := 2026 },
                      iplGross := 100000, iplQual := true }
  privateInterestCapRp Lf true r == 13000000 && privateInterestCapRp Lz false r == 11000000

-- 5. DBG Art. 33 Abs. 1 lit. a sentence 2: non-arm's-length shareholder loan interest disallowed federally, not in ZH
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard
  let Lf := ChTax26.fedLayerY (ChTax26.fedFor 2026)
  let Lz := ChTax26.zhLayerY (ChTax26.fedFor 2026)
  let r : Ret20a := { ret := { persons := [], interest := 10000, privateInterest := 80000, yr := 2026 },
                      nonArmLength := 30000 }
  privateInterestCapRp Lf true r == 5000000 && privateInterestCapRp Lz false r == 6000000

end ChGlobal.Y2026.Req44PrivateInterestCap
