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
  PIT without employee NAPSA/NHIMA (foreign tax credit under ss. 75-76 for `withheld` not modelled inside the PIT line).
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
    else xs.foldl (fun c x =>
      if x.foreign then
        -- ITA Cap. 323 s. 14 (1) (b) & s. 63 (1) proviso (i): resident foreign-source dividends & interest -> progressive PIT
        match x.kind with
        | .dividend | .interest => addAdultIncome c x.person x.kind x.amount
        | _ => c
      else match x.kind with
        | .wages | .selfEmployment | .services | .royalty | .pension => addAdultIncome c x.person x.kind x.amount
        | _ => c) g.household

def model : GlobalModel :=
  ({ (GlobalModel.ofCountry ZmTax.country) with
    route := routeIncomes,
    families := [vat, insuranceLevy, insuranceDocLevy, tourismLevy, excise, telecomFlows, corporate, roadTax, carbon, napsa, sdl, nhima, ptt, pttShares, pttPropTransfer, pttGratuitous, divWht, gamblingWht25, gamblingOperator, bettingExcise25], unsupported, absent := absentList,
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

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (ZmTax.country.computeWith args c).toJson :=
  conservative_pit model ZmTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end ZmGlobal
