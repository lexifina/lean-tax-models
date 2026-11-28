import ZmTax.Legacy
import ZmGlobal.Consumption
import ZmGlobal.Corporate
import ZmGlobal.Other
import ZmGlobal.Social
import ZmGlobal.Property
import ZmGlobal.Capital
import ZmGlobal.Absent
import ZmGlobal.Customs

/-! # ZM: kernel-2.0 model (generated; families one file each, DESIGN.md §6) -/

namespace ZmGlobal
open TaxKernel TaxKernel.Global

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  consumptionNotes g ++ corporateNotes g ++ otherNotes g ++ socialNotes g ++ propertyNotes g ++ capitalNotes g

/-- Route household `incomes[]` records to the corresponding adult on the household return (2025 & 2026):
* `.wages` (`!x.foreign`): ITA Cap. 323 ss. 14 (1) (a) & 17 (b) (sha256 `ee9fc06f...`;
  unchanged 2025 & 2026): emoluments from a Zambian source are charged to progressive PIT (Charging Schedule para 2 (1) (c)-(f))
  and employee NAPSA/NHIMA; foreign employment (`x.foreign = true`) is outside the territorial source charge (ss. 14 (1) (a), 18 (1) (b)).
* `.selfEmployment` & `.services` (`!x.foreign`): ITA Cap. 323 ss. 14 (1) (a), 17 (a) & 82A (1) (e) (corroborated verbatim by
  ZRA WHT Leaflet 2023,: local management/consultancy WHT 15 % is not a final tax;
  consultants file annual returns and are assessed under progressive PIT; no employee NAPSA/NHIMA).
* `.royalty` (`!x.foreign`): ITA Cap. 323 ss. 14 (1) (a), 17 (f), 63 (1) proviso (iv) & 82A (1) (d) (corroborated verbatim by
  ZRA WHT Leaflet 2023: resident royalties 15 % WHT is not final; included in annual PIT assessment; no employee NAPSA/NHIMA).
* `.dividend` & `.interest` (`x.foreign = true`): ITA Cap. 323 s. 14 (1) (b) (`"by every person ordinarily resident within the Republic
  by way of interest and dividends from a source outside the Republic"`) & s. 63 (1) proviso (i) (excludes only s. 81 domestic WHT
  dividends; Charging Schedule para 7 (i) 0 % bank-interest exemption applies only to Zambian BFSA-registered institutions under s. 82A
  per Act 43/2021 s. 13 (g) (i); corroborated by ZRA `Income-Tax-Return-for-Individuals.pdf` Part 4 (b), (d)): chargeable to progressive
  PIT without employee NAPSA/NHIMA; foreign tax paid (`withheld`) is credited via `foreignTaxCredit` under ITA ss. 75 (2) & 76 (1).
* `.pension`: Constitution of Zambia (Amendment) Act No. 2 of 2016 Arts. 188 (2) & 266 and ITA Second Schedule Part IV para 7 (b) & (q)
  (exempt, 0 % PIT; routed to `adult.pension` so statutory exemption note applies).
* Domestic `.dividend`, `.interest`, `.rent` (`!x.foreign`) remain handled by `divWht` (`Capital.lean`) and `ZmGlobal.MF`;
  foreign `.rent`, `.wages`, `.selfEmployment`, `.services`, `.royalty` are excluded under territorial s. 14 (1) (a). -/
def addAdultIncome (c : Canon) (person : Nat) (kind : IncomeKind) (amt : Int) : Canon :=
  if amt ≤ 0 || c.adults.isEmpty then c else
  let idx := if person < c.adults.length then person else 0
  let updAdult (a : Adult) : Adult :=
    match kind with
    | .wages => { a with wages := a.wages + amt }
    | .selfEmployment | .services | .royalty | .dividend | .interest => { a with selfEmployment := a.selfEmployment + amt }
    | .pension => { a with pension := a.pension + amt }
    | _ => a
  let rawKey : Option String :=
    match kind with
    | .wages => some "wages"
    | .selfEmployment | .services | .royalty | .dividend | .interest => some "selfEmployment"
    | .pension => some "pension"
    | _ => none
  match rawKey with
  | none => c
  | some rk =>
    let adults' := c.adults.zipIdx.map fun (a, k) => if k == idx then updAdult a else a
    let raw' :=
      let as := arrField c.raw "adults"
      if idx < as.size then
        c.raw.setObjVal! "adults" (Lean.Json.arr (as.modify idx fun a => a.setObjVal! rk (Lean.toJson (intField a rk + amt))))
      else c.raw
    { c with adults := adults', raw := raw' }

def routeIncomes (g : CanonGlobal) : Canon :=
  match g.incomes with
  | [] => g.household
  | xs =>
    if g.entity == .company then g.household
    else
      let nAdults := g.household.adults.length
      (xs.zipIdx).foldl (fun c (x, i) =>
        if recIsForeign g i x then
          -- ITA Cap. 323 s. 14 (1) (b) & s. 63 (1) proviso (i): foreign-source dividends & interest chargeable ONLY on persons ordinarily resident in Zambia (taxResident = true)
          let idx := if x.person < nAdults then x.person else 0
          if !adultIsResident g idx then c else
          match x.kind with
          | .dividend | .interest => addAdultIncome c x.person x.kind x.amount
          | _ => c
        else
          let idx := if x.person < nAdults then x.person else 0
          match x.kind with
          | .wages | .selfEmployment | .pension => addAdultIncome c x.person x.kind x.amount
          | .services | .royalty =>
            -- ITA Cap. 323 ss. 63 (1) proviso (iv), 81A, 82A (1) (a), (b), (e) & Charging Schedule para 6 (1) (b) (ii), para 7 (iv)-(v):
            -- residents: 15 % WHT is non-final, included in progressive PIT; non-residents (taxResident = false): 20 % final WHT in `nonResIncomeWht`
            if adultIsResident g idx then addAdultIncome c x.person x.kind x.amount else c
          | _ => c) g.household

/-- Route 1.x household aggregate `dividends` / `interest` with `incomePayers.<k>.payerResident = false` (kernel 2.17.0)
to progressive PIT (split equally across spouses for a couple), per ITA Cap. 323 s. 14 (1) (b), s. 63 (1) (i) & s. 81 (1).
Non-resident adults (`taxResident = false`) are excluded under s. 14 (1) (b).
Called in `ZmGlobal.MF.withMF` (preserving `theorem model_pit` by `rfl` on `ZmGlobal.model`). -/
def routeForeignAggs (g : CanonGlobal) (c : Canon) : Canon :=
  if g.entity == .company then c else
  let addAgg (acc : Canon) (k : String) (ik : IncomeKind) (amt : Int) : Canon :=
    if amt ≤ 0 || !aggIsForeign g k then acc else
    if 2 ≤ acc.adults.length then
      let a1 := if adultIsResident g 0 then addAdultIncome acc 0 ik (half1 amt) else acc
      if adultIsResident g 1 then addAdultIncome a1 1 ik (half2 amt) else a1
    else if adultIsResident g 0 then addAdultIncome acc 0 ik amt else acc
  let c1 := addAgg c "dividends" .dividend (pos g.household.dividends)
  addAgg c1 "interest" .interest (pos g.household.interest)

/-- Foreign tax credit for resident individuals on foreign-source dividends and interest (2025 & 2026):
Income Tax Act Cap. 323 ss. 75 (2) (DTA relief) & 76 (1) (unilateral relief) (
sha256 `ee9fc06fdd8bf7f88c345fbb26cb6cf7439731ae65114fe8af18d71aa0d950c2`; unchanged across held 2018-2025 Acts):
`"the Zambian tax for that charge year in respect of the foreign income is reduced by the amount of foreign tax,
but that reduction shall not exceed the amount of the foreign income included in the income liable to tax under this Act,
multiplied by the Zambian tax before the reduction, divided by the sum of the income assessable under this Act and the
income which the Commissioner-General is prohibited from including in an assessment under the provisos to subsection (1)
of section sixty-three."`
* Applies only to foreign `.dividend` & `.interest` (`x.foreign = true`) included in Zambian taxable income under s. 14 (1) (b)
  when `x.withheld > 0`; foreign wages/self-employment/services/royalty/rent are outside s. 14 (1) (a) so receive 0 credit.
* Computed per adult (individual assessment), capped at the adult's assessed progressive PIT (`ZmTax.personTax ti`) and
  at the average-rate statutory limit `floor(foreignInc * zmTaxTotal / (assessableInc + s63Divs))` (s. 76 (3): never refunds
  s. 81 final domestic dividend WHT; excess foreign tax is non-refundable). Zero-key clean when no foreign `withheld > 0`. -/
def foreignTaxCreditCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  let nAdults0 := g.household.adults.length
  let isQual (x : Income) (i : Nat) : Bool :=
    let idx := if x.person < nAdults0 then x.person else 0
    recIsForeign g i x && adultIsResident g idx && (x.kind == .dividend || x.kind == .interest) && x.amount > 0 && x.withheld > 0
  let hasQual := g.incomes.zipIdx.any fun (x, i) => isQual x i
  if !hasQual then [] else
  let c := routeForeignAggs g (routeIncomes g)
  let nAdults := c.adults.length
  if nAdults == 0 then [] else
  let rawIncs := c.adults.map ZmTax.adultAssessableIncome -- ITA s. 30 (1), 2025/2026: same-source loss restriction
  let (tis, _) := ZmTax.applyCharitable (pos c.charitable) rawIncs
  let idxOf (p : Nat) : Nat := if p < nAdults then p else 0
  let domDivOf (idx : Nat) : Int :=
    let hDiv := if aggIsForeign g "dividends" then 0 else pos g.household.dividends
    let hShare :=
      if nAdults ≥ 2 then
        if idx == 0 then (hDiv + 1) / 2 else if idx == 1 then hDiv / 2 else 0
      else if idx == 0 then hDiv else 0
    let rDiv := isum ((g.incomes.zipIdx.filter fun (r, i) => !recIsForeign g i r && r.kind == .dividend && idxOf r.person == idx).map (fun (r, _) => pos r.amount))
    hShare + rDiv
  let pitOf (idx : Nat) : Int :=
    let rawPit := ZmTax.personTax ((tis[idx]?).getD 0)
    rawPit - ZmTax.adultDisabilityCredit c idx rawPit
  let assessOf (idx : Nat) : Int := (rawIncs[idx]?).getD 0
  let initRem : List Int := (List.range nAdults).map pitOf
  let (_, csRev) :=
    (g.incomes.zipIdx).foldl (fun (acc : List Int × List Charge) (pair : Income × Nat) =>
      let (rems, out) := acc
      let (x, i) := pair
      if !isQual x i then
        (rems, out)
      else
        let idx := idxOf x.person
        let remTax := (rems[idx]?).getD 0
        let assess := assessOf idx
        let domDiv := domDivOf idx
        let denom := assess + domDiv
        if remTax ≤ 0 || denom ≤ 0 then (rems, out) else
        let zmPit := pitOf idx
        let domDivWht := divR .down (1500 * domDiv) 10000
        let zmTaxTotal := zmPit + domDivWht
        -- ITA Cap. 323 ss. 75 (2) & 76 (1): ordinary credit capped at foreign income * Zambian tax / (assessable + s. 63 (1) (i) dividends)
        let statCap := divR .down (pos x.amount * zmTaxTotal) denom
        let cr := min (pos x.withheld) (min statCap remTax)
        if cr ≤ 0 then (rems, out) else
        let rems' := rems.zipIdx.map fun (r, k) => if k == idx then r - cr else r
        let ch := charge .pit "Foreign tax credit (ITA Cap. 323 ss. 75-76)" (pos x.amount) id (fun _ => 0)
          (credit := cr) (refundable := true) (event := s!"income {i + 1} ({x.kind.name})")
          (bearer := .entity)
          (statute := "Income Tax Act Cap. 323 ss. 75 (2) & 76 (1) (unchanged 2025 & 2026): credit for foreign tax paid on foreign-source dividends/interest included under s. 14 (1) (b), capped at foreign income * Zambian tax / (assessable income + s. 63 (1) (i) dividends)")
        (rems', ch :: out)
    ) (initRem, [])
  csRev.reverse

def foreignTaxCredit : Family :=
  { name := "1100 Foreign tax credit on foreign dividends and interest (ITA Cap. 323 ss. 75-76)",
    covers := [],
    run := fun _ g _ => foreignTaxCreditCharges g }

def model : GlobalModel :=
  ({ (GlobalModel.ofCountry ZmTax.country) with
    route := routeIncomes,
    families := [vat, insuranceLevy, insuranceDocLevy, tourismLevy, excise, telecomFlows, mobileMoneyLevy25, corporate, roadTax, carbon, vehicleExcise, usedVehicleSurtax, exportDuty, mineralRoyalty, psvPresumptive, napsa, sdl, nhima, ptt, pttShares, pttPropTransfer, pttGratuitous, divWht, nonResIncomeWht, foreignTaxCredit, gamblingWht25, gamblingOperator, bettingExcise25], unsupported, absent := absentList,
    notes := ["Zambia 2025 (R4): ZRA tax information pages (official secondary: live 2026-11-21 and copy of 2025-05-16); Income Tax (Amendment) Acts 2023-2025 held"] } : GlobalModel).withCustoms [tariff]

-- Guard checks: domestic wages/selfEmployment/services/royalty routed to adult; foreign excluded per ITA s. 14 (1) (a)
#guard (routeIncomes { id := "r1", household := { id := "r1", adults := [{ age := 40 }] }, incomes := [{ kind := .royalty, amount := 100000 }] }).adults.head!.selfEmployment == 100000
#guard (routeIncomes { id := "r2", household := { id := "r2", adults := [{ age := 40 }] }, incomes := [{ kind := .services, amount := 80000 }] }).adults.head!.selfEmployment == 80000
#guard (routeIncomes { id := "r3", household := { id := "r3", adults := [{ age := 40 }] }, incomes := [{ kind := .wages, amount := 90000 }] }).adults.head!.wages == 90000
#guard (routeIncomes { id := "r4", household := { id := "r4", adults := [{ age := 40 }] }, incomes := [{ kind := .royalty, amount := 100000, foreign := true }] }).adults.head!.selfEmployment == 0
#guard (routeIncomes { id := "r5", household := { id := "r5", adults := [{ age := 40 }, { age := 38 }] }, incomes := [{ kind := .services, amount := 70000, person := 1 }] }).adults[1]!.selfEmployment == 70000
#guard (routeIncomes { id := "r6", household := { id := "r6", adults := [{ age := 40 }] }, incomes := [{ kind := .dividend, amount := 120000, foreign := true }] }).adults.head!.selfEmployment == 120000
#guard (routeIncomes { id := "r7", household := { id := "r7", adults := [{ age := 40 }] }, incomes := [{ kind := .interest, amount := 95000, foreign := true }] }).adults.head!.selfEmployment == 95000
#guard (routeIncomes { id := "r8", household := { id := "r8", adults := [{ age := 40 }] }, incomes := [{ kind := .dividend, amount := 120000, foreign := false }] }).adults.head!.selfEmployment == 0
#guard (routeIncomes { id := "r9", household := { id := "r9", adults := [{ age := 40 }] }, incomes := [{ kind := .rent, amount := 200000, foreign := true }] }).adults.head!.selfEmployment == 0
#guard (routeIncomes { id := "r10", household := { id := "r10", adults := [{ age := 40 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("age", Lean.Json.num 40), ("taxResident", Lean.Json.bool false)]])] }, incomes := [{ kind := .royalty, amount := 100000 }, { kind := .services, amount := 80000 }] }).adults.head!.selfEmployment == 0

-- Guard checks: ITA Cap. 323 ss. 75 (2) & 76 (1) foreign tax credit on foreign dividends & interest
#guard ((foreignTaxCredit.run [] { id := "ftc1", household := { id := "ftc1", adults := [{ age := 40 }] }, incomes := [{ kind := .dividend, amount := 200000, foreign := true, withheld := 30000 }] } []).map (·.due)) == [-30000]
#guard ((foreignTaxCredit.run [] { id := "ftc2", household := { id := "ftc2", adults := [{ age := 40 }] }, incomes := [{ kind := .dividend, amount := 200000, foreign := true, withheld := 60000 }] } []).map (·.due)) == [-45512]
#guard ((foreignTaxCredit.run [] { id := "ftc3", household := { id := "ftc3", adults := [{ age := 40, wages := 100000 }] }, incomes := [{ kind := .dividend, amount := 100000, foreign := true, withheld := 35000 }] } []).map (·.due)) == [-22756]
#guard ((foreignTaxCredit.run [] { id := "ftc4", household := { id := "ftc4", adults := [{ age := 40, wages := 100000 }] }, incomes := [{ kind := .wages, amount := 100000, foreign := true, withheld := 20000 }] } []).map (·.due)) == []
#guard ((foreignTaxCredit.run [] { id := "ftc5", household := { id := "ftc5", adults := [{ age := 40, wages := 100000 }] }, incomes := [{ kind := .dividend, amount := 100000, foreign := false, withheld := 15000 }] } []).map (·.due)) == []
#guard ((foreignTaxCredit.run [] { id := "ftc6", household := { id := "ftc6", adults := [{ age := 40 }] }, incomes := [{ kind := .dividend, amount := 50000, foreign := true, withheld := 10000 }] } []).map (·.due)) == []
#guard ((foreignTaxCredit.run [] { id := "ftc7", household := { id := "ftc7", adults := [{ age := 40, wages := 200000 }, { age := 38 }] }, incomes := [{ kind := .interest, amount := 100000, person := 1, foreign := true, withheld := 15000 }] } []).map (·.due)) == [-9240]
#guard ((foreignTaxCredit.run [] { id := "ftc8", household := { id := "ftc8", adults := [{ age := 40, wages := 100000 }], dividends := 100000 }, incomes := [{ kind := .dividend, amount := 100000, foreign := true, withheld := 30000 }] } []).map (·.due)) == [-20170]
#guard ((foreignTaxCredit.run [] { id := "ftc9", household := { id := "ftc9", adults := [{ age := 40 }] }, raw := Lean.Json.mkObj [("incomes", Lean.Json.arr #[Lean.Json.mkObj [("kind", Lean.Json.str "dividend"), ("amount", Lean.Json.num 200000), ("payerResident", Lean.Json.bool false), ("withheld", Lean.Json.num 30000)]])], incomes := [{ kind := .dividend, amount := 200000, withheld := 30000 }] } []).map (·.due)) == [-30000]
#guard (routeForeignAggs { id := "fa1", household := { id := "fa1", adults := [{ age := 40 }], dividends := 150000 }, raw := Lean.Json.mkObj [("incomePayers", Lean.Json.mkObj [("dividends", Lean.Json.mkObj [("payer", Lean.Json.str "company"), ("payerResident", Lean.Json.bool false)])])] } { id := "fa1", adults := [{ age := 40 }], dividends := 150000 }).adults.head!.selfEmployment == 150000
#guard (routeForeignAggs { id := "fa2", household := { id := "fa2", adults := [{ age := 40 }, { age := 38 }], interest := 100001 }, raw := Lean.Json.mkObj [("incomePayers", Lean.Json.mkObj [("interest", Lean.Json.mkObj [("payer", Lean.Json.str "bank"), ("payerResident", Lean.Json.bool false)])])] } { id := "fa2", adults := [{ age := 40 }, { age := 38 }], interest := 100001 }).adults.map (·.selfEmployment) == [50001, 50000]

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (ZmTax.country.computeWith args c).toJson :=
  conservative_pit model ZmTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end ZmGlobal
