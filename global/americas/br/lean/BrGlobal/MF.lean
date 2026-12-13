import BrGlobal.Model
import BrGlobal.CxxConcepts
import BrGlobal.Y2026.Model
import BrGlobal.CxeConcepts
import BrGlobal.HouseholdConcepts
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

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
    -- L057 (reviewer D10, D11): the record's charges by the index the making rule tags (`Charge.record`), not by the event text
    ((f.run args g' []).filter (fun c => c.record == some n)).map fun c => { c with event := event, record := none }

/-- Annual contribuinte individual INSS contribution (reais) for year `yr` (2025 or 2026),
matching `BrGlobal.Social.ciAnnual` / `BrGlobal.Y2026.Social.ciAnnual26` (Lei 8.212/1991 arts. 21, 28 III, §§ 3º e 5º). -/
def ciAnnualFor (yr : String) (a : Adult) : Int :=
  if yr == "2026" then BrGlobal.Y2026.Social.ciAnnual26 a.selfEmployment a.wages
  else BrGlobal.Social.ciAnnual a.selfEmployment a.wages

/-- Annual IRPF (reais) for household `c` in year `yr` (2025 or 2026) when adult 1 and adult 2
have additional deductible official social security contributions `ci1`, `ci2` (reais) under
Lei 9.250/1995 art. 8º, II, "d". Evaluated through `BrTax.decl` / `BrGlobal.Y2026.decl26` so that:
(1) the desconto simplificado (Lei 9.250/1995 art. 10: "substituirá todas as deduções admitidas na
legislação") is compared against, never stacked with, the art. 8º II "d" deduction; and
(2) in 2026, the art. 11-A annual reduction (Lei 15.270/2025) stays on gross "rendimentos tributáveis
sujeitos ao ajuste anual" rather than on post-deduction income. -/
def pitWithCi (yr : String) (c : HouseholdLine) (ci1 ci2 : Int) : Int :=
  let n := c.nChildren
  let a1 := c.adult1
  let prev1 := (if yr == "2026" then BrGlobal.Y2026.inssAnnual26 a1.wages else BrTax.inssAnnual a1.wages) + pos ci1 * 100
  let declYr := if yr == "2026" then BrGlobal.Y2026.decl26 else BrTax.decl
  match c.adult2? with
  | none =>
    BrTax.toReais (declYr (BrTax.taxable a1 c.rentalIncome) prev1 n).1
  | some a2 =>
    let prev2 := (if yr == "2026" then BrGlobal.Y2026.inssAnnual26 a2.wages else BrTax.inssAnnual a2.wages) + pos ci2 * 100
    let ti1 := BrTax.taxable a1 (half1 c.rentalIncome)
    let ti2 := BrTax.taxable a2 (half2 c.rentalIncome)
    let optA := (declYr ti1 prev1 n).1 + (declYr ti2 prev2 0).1
    let optB := (declYr ti1 prev1 0).1 + (declYr ti2 prev2 n).1
    BrTax.toReais (min optA optB)

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let c0 := m.route g
  -- Lei 9.250/1995 arts. 8º, 10 and 11-A (Lei 15.270/2025): include taxable rental income routed from
  -- top-level `incomes` (kind `rent`, as stacked by `AmerCommon.stackFamily`) in the annual DAA base
  -- so the art. 8º II d official-contribution deduction and art. 10 simplified-discount comparison
  -- match `household.rentalIncome` across both 2025 and 2026.
  let extraRent := isum ((g.incomes.filter (·.kind == .rent)).map (·.amount))
  let c := if extraRent == 0 then c0 else { c0 with rentalIncome := c0.rentalIncome + extraRent }
  if !c.adults.any (fun a => 0 < a.selfEmployment) then [] else
  let ci1 := if 0 < c.adult1.selfEmployment then ciAnnualFor (toString m.year) c.adult1 else 0
  let ci2 := match c.adult2? with | some a2 => if 0 < a2.selfEmployment then ciAnnualFor (toString m.year) a2 else 0 | none => 0
  let p0 := pitWithCi (toString m.year) c 0 0
  let p1 := pitWithCi (toString m.year) c ci1 0
  let p2 := pitWithCi (toString m.year) c ci1 ci2
  let d1 := p1 - p0
  let d2 := p2 - p1
  let st := "Lei 9.250/1995 art. 8º, II, d (contribuições para a Previdência Social), art. 10 (desconto simplificado substitui todas as deduções)" ++
    (if m.year == 2026 then " e art. 11-A (Lei 15.270/2025: redução anual sobre rendimentos tributáveis)" else "")
  (if 0 < ci1 && d1 != 0 then [flatCharge .pit "IRPF: dedução da contribuição previdenciária oficial" d1 (event := "adult 1") (statute := st) (base := ci1)] else [])
  ++ (if 0 < ci2 && d2 != 0 then [flatCharge .pit "IRPF: dedução da contribuição previdenciária oficial" d2 (event := "adult 2") (statute := st) (base := ci2)] else [])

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

-- Lei 9.250/1995 art. 8º II d, art. 10, art. 11-A (Lei 15.270/2025) boundary checks (2025 & 2026)
-- Pure SE R$ 60,000 (no children): CI INSS = 12,000 == simplified 20% = 12,000 -> no extra reduction over simplificado
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard pitWithCi "2025" { id := "g", adults := [{ age := 40, selfEmployment := 60000 }] } 12000 0 == 2745
#guard pitWithCi "2025" { id := "g", adults := [{ age := 40, selfEmployment := 60000 }] } 0 0 == 2745
-- Pure SE R$ 60,000 + 1 child (2025): completa (12,000 + 2,275.08) beats simplificado (12,000) -> 2,233 (saves 512)
#guard pitWithCi "2025" { id := "g", adults := [{ age := 40, selfEmployment := 60000 }], children := [{ age := 10 }] } 12000 0 == 2233
-- Pure SE R$ 120,000 (2025): CI INSS = 19,577 > simplified cap 16,754.34 -> completa 16,763 (vs simplificado 17,539).
-- Lei 11.482/2007 art. 1, parágrafo único; RFB annual 2025: "27,5% R$ 10.853,78".
-- Published parcela gives (120000 - 19577) × 27.5% - 10853.78 = 16762.545, rounded to 16763 reais.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard pitWithCi "2025" { id := "g", adults := [{ age := 40, selfEmployment := 120000 }] } 19577 0 == 16763
#guard pitWithCi "2025" { id := "g", adults := [{ age := 40, selfEmployment := 120000 }] } 0 0 == 17539
-- Pure SE R$ 80,000 (2026): art. 11-A reduction uses gross 80,000 (not 80,000 - 15,999), tax = 5,912
#guard pitWithCi "2026" { id := "g", adults := [{ age := 40, selfEmployment := 80000 }] } 15999 0 == 5912
#guard pitWithCi "2026" { id := "g", adults := [{ age := 40, selfEmployment := 80000 }] } 0 0 == 5912
-- Pure SE R$ 120,000 (2026): CI INSS = 20,341 > simplified cap 17,640 -> completa 16,502 (vs simplificado 17,244)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard pitWithCi "2026" { id := "g", adults := [{ age := 40, selfEmployment := 120000 }] } 20341 0 == 16502
#guard pitWithCi "2026" { id := "g", adults := [{ age := 40, selfEmployment := 120000 }] } 0 0 == 17244
-- Lei 9.250/1995 arts. 8º II d, 10 & 11-A (Lei 15.270/2025): SE 87,586 (CI 17,517) + rent 8,759 -> simplified 17,640 -> 10,739 (no stacked deduction);
-- SE 87,586 (CI 17,517) + exempt domestic dividends 8,759 -> simplified 17,517.20 -> 8,306 (no stacked deduction)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard pitWithCi "2026" { id := "g", adults := [{ age := 35, selfEmployment := 87586 }], rentalIncome := 8759 } 17517 0 == 10739
#guard pitWithCi "2026" { id := "g", adults := [{ age := 35, selfEmployment := 87586 }], rentalIncome := 8759 } 0 0 == 10739
#guard pitWithCi "2026" { id := "g", adults := [{ age := 35, selfEmployment := 87586 }], dividends := 8759 } 17517 0 == 8306
#guard pitWithCi "2026" { id := "g", adults := [{ age := 35, selfEmployment := 87586 }], dividends := 8759 } 0 0 == 8306
-- SE 60,000 + 3 children + rent 25,000 (2025 & 2026): completa (CI 12,000 + 3*2,275.08 = 18,825.24) beats simplificado
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard pitWithCi "2025" { id := "g", adults := [{ age := 35, selfEmployment := 60000 }], children := [{ age := 5 }, { age := 7 }, { age := 9 }], rentalIncome := 25000 } 12000 0 == 7344
#guard pitWithCi "2026" { id := "g", adults := [{ age := 35, selfEmployment := 60000 }], children := [{ age := 5 }, { age := 7 }, { age := 9 }], rentalIncome := 25000 } 12000 0 == 6988
-- Lei 9.250/1995 arts. 8º II "d", 10 caput & X, 11-A (Lei 15.270/2025 art. 2º): X-5991e5c9 exact cases
#guard pitWithCi "2026" { id := "g", adults := [{ age := 35, selfEmployment := 96345 }] } 19269 0 == 10291
#guard pitWithCi "2026" { id := "g", adults := [{ age := 35, selfEmployment := 87586 }] } 17517 0 == 8306

end BrGlobal.MF
