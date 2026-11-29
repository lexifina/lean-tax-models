import RoGlobal.Pit
import TaxKernel.Global2

/-!
# RO 2025: Impozit pe profit (1200) and withholding on payments abroad

Source: Codul fiscal art. 17 as in force on 2025-03-01, the copy kept by the 1.x model (a Global law record read before the MCP stop, pointing to legislatie.just.ro DetaliiDocument/171282).
* art. 17: "Cota de impozit pe profit care se aplică asupra profitului impozabil este de 16%"


## 1200 Impozit pe veniturile nerezidenților: dividend, interest, royalty, services
Source: PwC Worldwide Tax Summaries, Romania, Corporate - Withholding taxes, accessed 2025-06-24 (archived copy).
* 16 % on interest, royalties, services rendered in Romania and management/consultancy services wherever rendered; dividends to non-residents 10 %; 50 % to states without exchange of information (not applied)


## 1200 Impozit pe veniturile obținute din România de nerezidenți: dividend, interest, royalty, services
Source: Codul fiscal (Legea nr. 227/2015), consolidated text via copy of 2025-05-02.
* art. 224 (1): the tax due by non-residents on income obtained from Romania "se calculează, se reține, se declară și se plătește la bugetul de stat de către plătitorii de venituri"
* art. 224 (4): "b) 10% pentru veniturile din dividende"; "d) 16% în cazul oricăror altor venituri impozabile obținute din România"; c) 50% for payments to accounts in states without an information-exchange instrument (artificial transactions); c^1) 10% for individuals resident in the EU or a treaty state
* art. 223 (1): Romanian-source income includes dividends, interest and royalties from a resident, management or consultancy services from a resident (i) and services performed in Romania except international transport (k)


## 1200 withholding by the recipient's state (kernel 2.4.0 StateWht: p9wht -> p10roSw)
Source: Codul fiscal (Legea 227/2015), text via copy of 2025-05-02.
* art. 224 alin. (4) lit. c^1): "10% în cazul veniturilor impozabile enumerate la art. 223 alin. (1) lit. b)-i) și k)-p) obținute din România de persoane fizice rezidente într-un stat membru al Uniunii Europene sau într-un stat cu care România are încheiată o convenție de evitare a dublei impuneri"
* either fact suffices (two rules: euEea true, treaty true); the euEea flag also covers the EEA states outside the EU, all of which are read as treaty states
* lit. c): 50 % on payments to a state without an information-exchange instrument applies only to transactions qualified as artificial (art. 11 alin. (3)): not in the input, not modelled
* an absent recipient fact books the general rate and lists the payment as unsupported (ifUnknown := .general); never a silent conditional rate
-/

namespace RoGlobal.Corporate
open TaxKernel TaxKernel.Global

/-- OWN3 2026-11-29. Codul fiscal art. 31 (legislatie.just.ro 171282, captured 2025-05-02; as amended by OUG 115/2023 from
01-01-2024): (1) «Pierderile fiscale anuale ... începând cu anul 2024 ... se recuperează din profiturile impozabile realizate, în
limita a 70% inclusiv, în următorii 5 ani consecutivi»; (7) losses of the years before 2024 «se recuperează din profiturile
impozabile realizate începând cu anul 2024, în limita a 70% din profiturile impozabile respective»; (8) «pentru aplicarea limitei
de 70%, aceste pierderi se cumulează». So `lossesForward` offsets at most 70 % of the taxable profit, whatever the loss year.
The 5- and 7-year windows need the loss years, which the line does not carry. The 2026 key uses this family; its 2026 text
was not read (carried from the 2025 text). -/
def cit : CorpRegime :=
  { name := "Impozit pe profit",   sched := Schedule.flat 1600, lossFull := 0, lossExcessBp := 7000 }

def citStatute : String := "Codul fiscal (Legea nr. 227/2015) art. 17 (16 %)"

/-- Codul fiscal art. 223-224 -/
def p8wht : Wht :=
  { name := "Impozit pe veniturile nerezidenților", rules := [
    { kind := .dividend, toCompany := none, minStakeBp := 0, rateBp := 1000, statute := "Codul fiscal art. 224 (4): dividends 10 % (2025)" },   { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 1600, statute := "Codul fiscal art. 223, 224 (4): interest 16 %" },   { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 1600, statute := "Codul fiscal art. 223, 224 (4): royalties 16 %" },   { kind := .services, toCompany := none, minStakeBp := 0, rateBp := 1600, statute := "Codul fiscal art. 223 (2): services rendered in Romania and management/consultancy services 16 %" }] }

/-- Legea 227/2015 privind Codul fiscal art. 223 (1), art. 224 (1), (4) -/
def p9wht : Wht :=
  { name := "Impozit pe veniturile obținute din România de nerezidenți", rules := [
    { kind := .dividend, toCompany := none, minStakeBp := 0, rateBp := 1000, statute := "Codul fiscal art. 223 (1) a), art. 224 (4) b): 10% on dividends (OUG 156/2024, dividends distributed after 1.1.2025)" },   { kind := .interest, toCompany := none, minStakeBp := 0, rateBp := 1600, statute := "Codul fiscal art. 223 (1) b), art. 224 (4) d): 16% on interest from a resident" },   { kind := .royalty, toCompany := none, minStakeBp := 0, rateBp := 1600, statute := "Codul fiscal art. 223 (1) d), art. 224 (4) d): 16% on royalties from a resident" },   { kind := .services, toCompany := none, minStakeBp := 0, rateBp := 1600, statute := "Codul fiscal art. 223 (1) i), k), art. 224 (4) d): 16% on management or consultancy services from a resident and on services performed in Romania" }] }

/-- p9wht with the recipient-state rules (kernel 2.4.0 StateWht; an absent fact books the general rate) -/
def p10roSw : StateWht :=
  { name := p9wht.name, rules := [
     { rule := { kind := .interest, toCompany := some false, minStakeBp := 0, rateBp := 1000, statute := "Codul fiscal art. 224 alin. (4) lit. c^1): 10 % on income of art. 223 alin. (1) lit. b)-i), k)-p) of individuals resident in an EU member state or a state with a double-tax convention with Romania" }, tests := [.euEea true], ifUnknown := .general },    { rule := { kind := .interest, toCompany := some false, minStakeBp := 0, rateBp := 1000, statute := "Codul fiscal art. 224 alin. (4) lit. c^1): 10 % on income of art. 223 alin. (1) lit. b)-i), k)-p) of individuals resident in an EU member state or a state with a double-tax convention with Romania" }, tests := [.treaty true], ifUnknown := .general },    { rule := { kind := .royalty, toCompany := some false, minStakeBp := 0, rateBp := 1000, statute := "Codul fiscal art. 224 alin. (4) lit. c^1): 10 % on income of art. 223 alin. (1) lit. b)-i), k)-p) of individuals resident in an EU member state or a state with a double-tax convention with Romania" }, tests := [.euEea true], ifUnknown := .general },    { rule := { kind := .royalty, toCompany := some false, minStakeBp := 0, rateBp := 1000, statute := "Codul fiscal art. 224 alin. (4) lit. c^1): 10 % on income of art. 223 alin. (1) lit. b)-i), k)-p) of individuals resident in an EU member state or a state with a double-tax convention with Romania" }, tests := [.treaty true], ifUnknown := .general },    { rule := { kind := .services, toCompany := some false, minStakeBp := 0, rateBp := 1000, statute := "Codul fiscal art. 224 alin. (4) lit. c^1): 10 % on income of art. 223 alin. (1) lit. b)-i), k)-p) of individuals resident in an EU member state or a state with a double-tax convention with Romania" }, tests := [.euEea true], ifUnknown := .general },    { rule := { kind := .services, toCompany := some false, minStakeBp := 0, rateBp := 1000, statute := "Codul fiscal art. 224 alin. (4) lit. c^1): 10 % on income of art. 223 alin. (1) lit. b)-i), k)-p) of individuals resident in an EU member state or a state with a double-tax convention with Romania" }, tests := [.treaty true], ifUnknown := .general }] ++ p9wht.rules.map StateRule.plain, round := p9wht.round }

/-- Art. 223(1)(i),(k): management and consulting are Romanian-source when paid by a resident even if performed abroad. -/
private def ordinaryForeignService (facts : Lean.Json) : Bool :=
  let nature := (facts.getObjVal? "roServiceNature").toOption
  let category := (facts.getObjVal? "serviceCategory").toOption
  let teaching := category == some (.str "teachingOnly")
  let sourceConsistent := match (facts.getObjVal? "sourceCountry").toOption with
    | none => true
    | some value => value.getStr?.toOption.any fun code => code.length == 2 && code.toUpper != "RO"
  strField facts "roPerformancePlace" == "whollyAbroad" && sourceConsistent && (category.isNone || teaching) &&
    (nature == some (.str "ordinary") || (nature.isNone && teaching))

/-- Art. 223(1)(k): `ordinary` excludes management, consultancy, commissions, royalties and separately classified income. -/
def sourceWhtCharges (regime : StateWht) (g : CanonGlobal) : List Charge :=
  let company := (g.raw.getObjVal? "company").toOption.getD .null
  let payments := arrField company "paymentsAbroad"
  g.company.paymentsAbroad.zipIdx.map fun (payment, index) =>
    let facts := payments[index]?.getD .null
    if payment.toCompany && payment.kind == .services && strField facts "kind" == "services" &&
        ordinaryForeignService facts then
      charge .cit regime.name 0 id (fun _ => 0) (event := s!"payment {index + 1} ({payment.kind.name})")
        (bearer := .withheld) (statute := "Codul fiscal art. 223 alin. (1) lit. i), k): ordinary corporate services wholly performed outside Romania; no Romanian-source service income")
    else regime.chargeOf payment (paymentXOf g index) index

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1200 Impozit pe profit", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then [cit.citCharge g.company citStatute] else []) },
   { name := "1200 Impozit pe veniturile obținute din România de nerezidenți (9)", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then sourceWhtCharges p10roSw g else []) }]

def absent : List Absent :=
  []

def notes : List String := ["RO 1200: art. 17 as in force 2025-03-01 (unchanged since 2016)", "RO 1200 withholding (dividend, interest, royalty, services; all recipients): copy of 2025-05-02 of the consolidated Code", "RO 1200 withholding by recipient state (p9wht -> p10roSw): copy of 2025-05-02"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .company && g.company.interestExpense > 0 then ["interest limitation (ATAD art. 4 transposition) not modelled"] else [])
  ++ (if g.entity == .company then ["group regimes, CFC, transfer pricing and treaties out of scope"] else [])
  ++ (if g.entity == .company && g.company.paymentsAbroad.any (·.kind == .services) then ["1200 withholding: wholly foreign performance (roPerformancePlace=whollyAbroad) of an ordinary corporate service (roServiceNature=ordinary or serviceCategory=teachingOnly) is outside art. 223 (1) i), k). Conflicting service or source facts do not establish that treatment; management/consultancy remains Romanian-source. Mixed locations, international transport and individual service exceptions are not distinguished."] else [])
  ++ (if g.entity == .company && g.company.paymentsAbroad.any (fun p => !p.toCompany) then ["1200 withholding: the 10% rate for individuals resident in the EU or a treaty state (art. 224 (4) c^1)) is not applied: the input does not give the recipient's state"] else [])
  ++ (if g.entity == .company && !g.company.paymentsAbroad.isEmpty then ["1200 withholding: the 50% rate (art. 224 (4) c)) and the EU directive exemptions are not applied"] else [])
  ++ (if !(p10roSw.notes g).isEmpty then ["1200 withholding: the 10 % of Codul fiscal art. 224 alin. (4) lit. c^1) (individual resident in the EU or a treaty state) was not tested because euEea and treaty are not given: 16 % is booked"] else [])

#guard cit.citTax { profit := 100000, turnover := 10000000 } == 16000
#guard cit.citTax { profit := 1000000, turnover := 10000000 } == 160000
#guard p8wht.amount { kind := .dividend, amount := 100000, toCompany := true, stakeBp := 0 } == 10000
#guard p8wht.amount { kind := .dividend, amount := 100000, toCompany := false, stakeBp := 0 } == 10000
#guard p8wht.amount { kind := .interest, amount := 100000, toCompany := true, stakeBp := 0 } == 16000
#guard p8wht.amount { kind := .interest, amount := 100000, toCompany := false, stakeBp := 0 } == 16000
#guard p8wht.amount { kind := .royalty, amount := 100000, toCompany := true, stakeBp := 0 } == 16000
#guard p8wht.amount { kind := .royalty, amount := 100000, toCompany := false, stakeBp := 0 } == 16000
#guard p8wht.amount { kind := .services, amount := 100000, toCompany := true, stakeBp := 0 } == 16000
#guard p8wht.amount { kind := .services, amount := 100000, toCompany := false, stakeBp := 0 } == 16000
#guard p9wht.amount { kind := .dividend, amount := 100000, toCompany := true, stakeBp := 0 } == 10000
#guard p9wht.amount { kind := .dividend, amount := 100000, toCompany := false, stakeBp := 0 } == 10000
#guard p9wht.amount { kind := .interest, amount := 100000, toCompany := true, stakeBp := 0 } == 16000
#guard p9wht.amount { kind := .interest, amount := 100000, toCompany := false, stakeBp := 0 } == 16000
#guard p9wht.amount { kind := .royalty, amount := 100000, toCompany := true, stakeBp := 0 } == 16000
#guard p9wht.amount { kind := .royalty, amount := 100000, toCompany := false, stakeBp := 0 } == 16000
#guard p9wht.amount { kind := .services, amount := 100000, toCompany := true, stakeBp := 0 } == 16000
#guard p9wht.amount { kind := .services, amount := 100000, toCompany := false, stakeBp := 0 } == 16000
#guard (p10roSw.chargeOf { kind := .interest, amount := 100000, toCompany := false, stakeBp := 6000 } { euEea := some true } 0).due == 10000
#guard (p10roSw.chargeOf { kind := .interest, amount := 100000, toCompany := false, stakeBp := 6000 } { euEea := some false, treaty := some true } 0).due == 10000
#guard (p10roSw.chargeOf { kind := .interest, amount := 100000, toCompany := false, stakeBp := 6000 } {  } 0).due == 16000
#guard (p10roSw.chargeOf { kind := .services, amount := 100000, toCompany := true, stakeBp := 6000 } { euEea := some true } 0).due == 16000

end RoGlobal.Corporate
