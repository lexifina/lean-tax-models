import PyGlobal.Pit

/-!
# Paraguay 2025: IRE and withholding on non-residents (1200)

Source: Ley 6380/19 (DNIT text of the act as enacted).
* **art. 21**: "La tasa del IRE será del 10% (diez por ciento), sobre la renta neta".
* Dividends (IDU, art. 43): "15% (quince por ciento) cuando el perceptor … sea … no residente".
* **art. 76** (INR): "La tasa del INR será del 15% (quince por ciento)" on the net income the act presumes for each
  kind of payment. Arts.75(1)(a),76 were read in the held official DNIT text: qualifying unrelated foreign-entity credit has a30% presumed net share; the other category branches remain uncomputed.
-/

namespace PyGlobal.Corporate
open TaxKernel TaxKernel.Global AmerCommon PyGlobal

def regime : CorpRegime :=
  { name := "Impuesto a la Renta Empresarial (IRE)", sched := Schedule.flat 1000 }

def citStatute : String := "Ley 6380/19 art. 21 (10 %)"

def wht : Wht :=
  { name := "Withholding tax (non-residents)", rules := [{ kind := .dividend, rateBp := 1500, statute := "Ley 6380/19 art. 43 2 (IDU 15 %, non-resident)" }, { kind := .interest, rateBp := 1500, statute := "Ley 6380/19 art. 76 (INR 15 %; presumed base not applied)" }, { kind := .royalty, rateBp := 1500, statute := "Ley 6380/19 art. 76 (INR 15 %; presumed base not applied)" }, { kind := .services, rateBp := 1500, statute := "Ley 6380/19 art. 76 (INR 15 %; presumed base not applied)" }] }

/-- Ley6380/19 arts.75(1)(a),76: 30% presumed net income times15% INR.
The flag asserts that every company-credit payment is to a qualifying foreign entity
and is not a transaction between related companies or entities. -/
def whtFor (co : Company) : Wht :=
  if co.flags.contains "qualifiedExternalCredit" then
    { wht with rules := wht.rules.flatMap (fun r =>
      if r.kind == .interest then
        [{ r with toCompany := some true, rateBp := 450, statute := "Ley6380/19 arts.75(1)(a),76 (qualified foreign-entity credit: 30% presumed net income times15% INR = 4.5% gross)" },
         { r with toCompany := some false }]
      else [r]) }
  else wht

def citF : Family :=
  let standard := corpFamily "1200 Impuesto a la Renta Empresarial (IRE)" (fun _ => regime) (fun _ => citStatute) wht (fun _ => [])
  { standard with run := fun _ g _ =>
      if g.entity == .company then
        [regime.citCharge g.company citStatute] ++ (whtFor g.company).charges g.company
      else [] }

def families : List Family := [citF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.entity == .company) "losses brought forward, interest limitation and participation exemptions not modelled: taxable profit = profit + add-backs − exempt income"
  ++ when (g.entity == .company) "IRE SIMPLE / RESIMPLE regimes not modelled; INR30% presumed net share for eligible unrelated foreign-entity credit requires qualifiedExternalCredit. The flag asserts all such company-credit payments satisfy art.75(1)(a); linked-party payments and other presumed net shares are not inferred."
  ++ when (g.entity == .company && g.company.paymentsAbroad.any (fun p => p.kind == .interest || p.kind == .royalty || p.kind == .services || p.kind == .dividend)) "payments abroad of a kind without a rule read get no withholding"

#guard regime.citTax { profit := 1000000 } == 100000
#guard wht.amount { kind := .dividend, amount := 1000000 } == 150000
#guard wht.amount { kind := .interest, amount := 1000000 } == 150000
#guard wht.amount { kind := .royalty, amount := 1000000 } == 150000
#guard wht.amount { kind := .services, amount := 1000000 } == 150000

end PyGlobal.Corporate
