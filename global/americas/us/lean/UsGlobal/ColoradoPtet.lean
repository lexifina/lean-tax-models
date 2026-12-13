import UsGlobal.Pit
import UsGlobal.StateParams26
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Colorado SALT Parity Act elective entity-level tax, tax year 2026 (C.R.S. §§ 39-22-340 to 39-22-346) 
4 Dec 2026)

Official text read: Colorado Department of Revenue, "Income Tax Topics: SALT Parity Act" (tax.colorado.gov/income-tax-
topics-salt-parity-act, read 4 Dec 2026 in the laptop browser):
- "The SALT Parity Act applies to tax years commencing on or after January 1, 2018. It permits partnerships and S
  corporations to make an election to be subject to Colorado income tax at the entity level for the tax period."
- "The tax imposed on the electing pass-through entity is determined by multiplying the entity's Colorado taxable income
  by the applicable tax rate for the tax year. The entity's Colorado taxable income is the aggregate of the relevant
  income amounts for each partner or shareholder": each resident member's share of the entity's entire income
  (Colorado K-1 column A) and each nonresident member's share attributable to Colorado (column B), "except that any
  guaranteed payments are excluded" and a member whose net income from the entity is negative is left out; a C
  corporation partner unitary with the partnership is excluded.
- "Each electing pass-through entity owner is allowed a credit against their Colorado income tax liability equal to the
  share of the tax imposed upon and paid by the entity ... If the credit ... exceeds the Colorado income tax they
  otherwise owe, the excess will be refunded to them."
The applicable rate is the individual rate of § 39-22-104 for the year, read from the parameter engine
(`StateParams26.pCO`, 4.40 % for 2026).

Inputs: company `usState` "CO" with `coSaltParityElection` (or `ptetElection`) true: `residentMemberIncome`,
`nonresidentMemberColoradoIncome` (both net of guaranteed payments, members with a loss left out), or `income` as the
total. Household `usState` "CO": `coSaltParityCredit` (the owner's share of the entity tax paid), refundable.
-/
namespace UsGlobal.ColoradoPtet
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

def entityCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.year != 2026 then [] else
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  if TaxKernel.K.«usState».str c != "CO" then [] else
  if !(TaxKernel.K.«coSaltParityElection».bool c false || TaxKernel.K.«ptetElection».bool c false) then [] else
  let base := if TaxKernel.K.«residentMemberIncome».has c || TaxKernel.K.«nonresidentMemberColoradoIncome».has c then
      pos (TaxKernel.K.«residentMemberIncome».int c) + pos (TaxKernel.K.«nonresidentMemberColoradoIncome».int c)
    else pos (TaxKernel.K.«income».int c)
  if base == 0 then [] else
  let tax := divR .halfUp (StateEngine26.taxBp StateParams26.pCO UsGlobal.StateEngine26.StFiling.single base) 10000
  [charge .cit "Colorado SALT Parity Act entity-level income tax" base id (fun _ => tax) (level := .state)
    (statute := s!"C.R.S. §§ 39-22-340 to 39-22-346; CDOR Income Tax Topics: SALT Parity Act (elections from 2018, no end year): Colorado taxable income {base} x the § 39-22-104 rate for 2026 = {tax}")]

def ownerCharges (g : CanonGlobal) : List Charge :=
  let h := g.household.raw
  if g.entity == .company || g.year != 2026 || TaxKernel.K.«usState».str h != "CO" || !TaxKernel.K.«coSaltParityCredit».has h then [] else
  let cr := pos (TaxKernel.K.«coSaltParityCredit».int h)
  if cr == 0 then [] else
  [flatCharge .pit "Colorado income tax: SALT Parity Act owner credit" (0 - cr) (level := .state) (base := cr)
    (statute := s!"C.R.S. § 39-22-343; CDOR Income Tax Topics: SALT Parity Act: owner's share {cr} of the entity tax paid, credited and the excess refunded; 2026")]

def family : Family :=
  { name := "1337 Colorado SALT Parity Act entity tax and owner credit",
    covers := [],
    run := fun _ g _ => entityCharges g ++ ownerCharges g }

def families : List Family := [family]

end UsGlobal.ColoradoPtet
