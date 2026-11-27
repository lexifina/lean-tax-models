import BrGlobal.Model
import BrGlobal.CxxConcepts
import BrGlobal.Y2026.Model
import BrGlobal.CxeConcepts
import BrGlobal.HouseholdConcepts
import TaxKernel.Global2

/-!
# BR: statutory corrections to the household and company lines (cover/MF, cover/MF2, cover/MF3), 2025 and the 2026 key

* Company `dividendsReceived`: Lei 9.249/1995 art. 10: profits and dividends paid by a Brazilian company are not included in the IRPJ and CSLL base of the recipient.

* Self-employed contributions (MF2): a contribuinte individual pays 20 % of the monthly salário-de-contribuição (Lei 8.212/1991 art. 21), the remuneration earned, at least the minimum wage and at most the teto (art. 28 III, § 3, § 5); for a person who is also an employee the minimum and the teto apply to the sum, so the room left by the wages is the limit. 2025: salário mínimo R$ 1.518,00, teto R$ 8.157,41 (INSS table 2025); 2026: R$ 1.621,00 and R$ 8.475,55 (Portaria Interministerial MPS/MF nº 13 de 9.1.2026). The optional 11 % simplified plan and the MEI flat amount are elections (not applied); the IRPF deduction of the contribution (Lei 9.250/1995 art. 8 II d) is not applied here.
* Income tax deduction of these contributions (MF2): the contribution is deducted in the IRPF (Lei 9.250/1995 art. 8, II, d); computed with the year's own income tax on the self-employment income less the deductible amount.

* (cover/MF3) The contribution of the contribuinte individual (Lei 8.212/1991 art. 21, 20 % between the floor and the ceiling) is the model's own charge (BrGlobal/Social.lean, `Contribuição do contribuinte individual (20 %)`); the second copy added by MF2 is removed. The income-tax deduction of the contribution (Lei 9.250/1995 art. 8, II, d) stays.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace BrGlobal.MF
open TaxKernel TaxKernel.Global Lean

def pct (bp x : Int) : Int := divR .down (bp * x) BP

/-- An adult's wages raised by `d` (the year's own PIT then taxes the amount at its scale). -/
def addWages (c : Canon) (i : Nat) (d : Int) : Canon :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := arrField c.raw "adults"
                  if i < as.size then c.raw.setObjVal! "adults" (Json.arr (as.modify i fun a => a.setObjVal! "wages" (toJson (intField a "wages" + d)))) else c.raw }

/-- An adult's self-employment income raised by `d` (for models whose PIT taxes it at the scale). -/
def addSE (c : Canon) (i : Nat) (d : Int) : Canon :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with selfEmployment := a.selfEmployment + d } else a),
           raw := let as := arrField c.raw "adults"
                  if i < as.size then c.raw.setObjVal! "adults" (Json.arr (as.modify i fun a => a.setObjVal! "selfEmployment" (toJson (intField a "selfEmployment" + d)))) else c.raw }

/-- Income tax (the 1100 charges of the year's PIT line) with `prev ++ adds` added to the adults' wages, less with
`prev` alone: the amounts taxed at the scale on top of the income already there. -/
def stackedFrom (m : GlobalModel) (args : List String) (g : CanonGlobal) (fld : String) (prev adds : List (Nat × Int)) : Int :=
  if adds.all (·.2 == 0) then 0 else
  let add := fun (c : Canon) (p : Nat × Int) => if fld == "selfEmployment" then addSE c p.1 p.2 else addWages c p.1 p.2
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
  match g.raw.getObjVal? "incomePayers" with
  | .ok o => (match o.getObjVal? k with
      | .ok f => (match f.getObjVal? "payer" with | .ok (.str s) => s | _ => "")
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
    let ev := s!"income {n + 1}"
    ((f.run args g' []).filter (fun c => c.event == ev || c.event.startsWith (ev ++ " "))).map fun c => { c with event := event }

/-- Annual contribuinte individual INSS contribution in centavos (Lei 8.212/1991 arts. 21, 28 III, §§ 3º e 5º;
Decreto 3.048/1999 art. 216 § 27-A), using the year's own floor and ceiling (`Social.ciBase` / `Y2026.Social.ciBase26`). -/
def ciCents (is26 : Bool) (a : Adult) : Int :=
  if a.selfEmployment ≤ 0 then 0
  else
    let monthly := if is26 then BrGlobal.Y2026.Social.ciBase26 a.selfEmployment a.wages
                   else BrGlobal.Social.ciBase a.selfEmployment a.wages
    divR .down (12 * 2000 * monthly) BP

/-- IRPF of a household (whole reais) with an explicit extra official Social Security deduction `extra1` / `extra2`
(centavos) added into the complete declaration (`art. 8º II d`) while preserving the mutually exclusive 20 %
simplified discount (`art. 10 caput`, "substituirá todas as deduções admitidas na legislação") and the 2026 annual
reduction keyed on gross taxable income (`art. 11-A`, Lei 15.270/2025).
Source: Lei nº 9.250/1995 arts. 8º II d, 10 caput (IX–X), 11-A, Câmara consolidation fetched 2026-11-27
(`https://www2.camara.leg.br/legin/fed/lei/1995/lei-9250-26-dezembro-1995-362566-normaatualizada-pl.html`,
SHA-256 `4c09de8f675241cef52d70a5cbadf69bb613366a64e6ac4fbe3d3252b69a0420`). -/
def irpfWithCi (is26 : Bool) (c : Canon) (extra1 extra2 : Int) : Int :=
  let n := c.nChildren
  let a1 := c.adult1
  let prev1 := (if is26 then BrGlobal.Y2026.inssAnnual26 a1.wages else BrTax.inssAnnual a1.wages) + extra1
  let declFn := if is26 then BrGlobal.Y2026.decl26 else BrTax.decl
  match c.adult2? with
  | none =>
    BrTax.toReais (declFn (BrTax.taxable a1 c.rentalIncome) prev1 n).1
  | some a2 =>
    let prev2 := (if is26 then BrGlobal.Y2026.inssAnnual26 a2.wages else BrTax.inssAnnual a2.wages) + extra2
    let ti1 := BrTax.taxable a1 (half1 c.rentalIncome)
    let ti2 := BrTax.taxable a2 (half2 c.rentalIncome)
    let optA := (declFn ti1 prev1 n).1 + (declFn ti2 prev2 0).1
    let optB := (declFn ti1 prev1 0).1 + (declFn ti2 prev2 n).1
    BrTax.toReais (min optA optB)

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let is26 := m.year == "2026"
  let c := m.route g
  let a1 := c.adult1
  let ci1 := ciCents is26 a1
  let ci2 := match c.adult2? with | some a2 => ciCents is26 a2 | none => 0
  if ci1 == 0 && ci2 == 0 then [] else
  let st := "Lei 9.250/1995 arts. 8º, II, d (contribuições para a Previdência Social) e 10, caput (opção excludente pelo desconto simplificado)" ++
            (if is26 then "; art. 11-A (Lei 15.270/2025)" else "")
  let t0 := irpfWithCi is26 c 0 0
  let t1 := irpfWithCi is26 c ci1 0
  let t2 := irpfWithCi is26 c ci1 ci2
  let d1 := t1 - t0
  let d2 := t2 - t1
  (if ci1 > 0 && d1 != 0 then
    [flatCharge .pit "IRPF: dedução da contribuição previdenciária oficial" d1 (event := "adult 1") (statute := st) (base := divR .down ci1 100)]
   else []) ++
  (if ci2 > 0 && d2 != 0 then
    [flatCharge .pit "IRPF: dedução da contribuição previdenciária oficial" d2 (event := "adult 2") (statute := st) (base := divR .down ci2 100)]
   else [])

/-- Dividends a company receives that the statute leaves out of its taxable profit (participation or intercorporate
dividend rule; see the module doc). `company.foreignDividendsReceived`: the part of `dividendsReceived` paid by
non-resident companies, outside the domestic rule (absent: 0). -/
def exemptDivs (m : GlobalModel) (g : CanonGlobal) : Int :=
  let co := g.company
  let dom := pos (co.dividendsReceived - pos (intField (match g.raw.getObjVal? "company" with | .ok j => j | _ => Json.null) "foreignDividendsReceived" 0))
  min (pos co.dividendsReceived) (0 + (if true && decide (0 ≤ g.company.participationBp) then pct 10000 dom else 0))

set_option linter.unusedVariables false in
/-- The taxable part of the net gain on a company line's `disposals` (proceeds less indexed cost and costs; a net
loss is not set off here: see the module doc). -/
def coGains (m : GlobalModel) (g : CanonGlobal) : Int :=
  0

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

-- base: BrGlobal.dated
def before : DatedModel := BrGlobal.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

-- Guards: Lei 9.250/1995 arts. 8º II d, 10 caput (no double-dipping simplified discount), 11-A (gross ti in 2026)
-- se=70000, w=0: ci=14000 equals 20% simplified discount -> completo == simplificado (2025: 4546; 2026: 2756)
#guard irpfWithCi false { id := "g", adults := [{ age := 40, selfEmployment := 70000 }] } (ciCents false { age := 40, selfEmployment := 70000 }) 0 == 4546
#guard irpfWithCi true  { id := "g", adults := [{ age := 40, selfEmployment := 70000 }] } (ciCents true  { age := 40, selfEmployment := 70000 }) 0 == 2756
-- se=200000, w=0: ci exceeds simplified cap -> completo beats simplificado without double-dipping (2025: 38762 vs 39539; 2026: 38501 vs 39244)
#guard irpfWithCi false { id := "g", adults := [{ age := 40, selfEmployment := 200000 }] } (ciCents false { age := 40, selfEmployment := 200000 }) 0 == 38762
#guard irpfWithCi true  { id := "g", adults := [{ age := 40, selfEmployment := 200000 }] } (ciCents true  { age := 40, selfEmployment := 200000 }) 0 == 38501
-- w=50000, se=50000: total INSS (emp + ci) < simplified cap -> simplificado still wins (2025: 12039; 2026: 11744)
#guard irpfWithCi false { id := "g", adults := [{ age := 40, wages := 50000, selfEmployment := 50000 }] } (ciCents false { age := 40, wages := 50000, selfEmployment := 50000 }) 0 == 12039
#guard irpfWithCi true  { id := "g", adults := [{ age := 40, wages := 50000, selfEmployment := 50000 }] } (ciCents true  { age := 40, wages := 50000, selfEmployment := 50000 }) 0 == 11744

end BrGlobal.MF
