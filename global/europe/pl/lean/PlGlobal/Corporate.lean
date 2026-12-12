import PlGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# PL 2025: Podatek dochodowy od osób prawnych (1200) and withholding on payments abroad

Source: ustawa z 15 lutego 1992 r. o podatku dochodowym od osób prawnych, tekst jednolity Dz.U. 2025 poz. 278 (Sejm ELI API, `pl/law/cit_tj2025.pdf`); sha256 in `law/SHA256SUMS`.
* art. 19 ust. 1: "1) 19 % podstawy opodatkowania; 2) 9 % podstawy opodatkowania ... – w przypadku podatników, u których przychody ... nie przekroczyły ... równowartości 2 000 000 euro"
* art. 22 ust. 1: dividends "ustala się w wysokości 19 % uzyskanego przychodu (dochodu)"


## 1200 Zryczałtowany podatek (odsetki, należności licencyjne, usługi): interest, royalty, services (pass 8, grade A)
Source: Ustawa o podatku dochodowym od osób prawnych (t.j. 2025, `pl/law/cit_tj2025.txt`) and od osób fizycznych (t.j. 2025, `pl/law/pit_tj2025.txt`).
* CIT art. 21 ust. 1: interest, royalties (pkt 1) and the listed intangible services (pkt 2a) "ustala się w wysokości 20 % przychodów"
* PIT art. 29 ust. 1 pkt 1 and 5: "20 % przychodu"; art. 30a ust. 1: "19 % zryczałtowany podatek dochodowy" on loan interest (pkt 1) and securities interest (pkt 2)
-/

namespace PlGlobal.Corporate
open TaxKernel TaxKernel.Global

/- CIT art. 7 ust. 5 pkt 2 (Dz.U. 2025 poz. 278; Dz.U. 2026 poz. 554):
"obniżyć jednorazowo ... o kwotę nieprzekraczającą 5 000 000 zł".
The represented loss is assumed to be a qualifying same-source loss within five tax years
with the one-off deduction elected; the annual 50% method needs loss-vintage facts. -/
def cit : CorpRegime :=
  { name := "Podatek dochodowy od osób prawnych", sched := Schedule.flat 1900,
    lossFull := 5000000, lossExcessBp := 0 }

-- provenance: property (well-formedness of the parameter record)
theorem cit_valid : TaxKernel.Global.CorpRegime.wf cit = true := by decide

def wht : Wht :=
  { name := "Zryczałtowany podatek dochodowy (dywidendy)", rules := [
    { kind := .dividend, toCompany := none, minStakeBp := 0, rateBp := 1900, statute := "ustawa o CIT art. 22 ust. 1: 19 %" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

def citStatute : String := "ustawa o CIT art. 19 ust. 1 pkt 1 (19 %)"

/- G-gfmt-PL (30 Nov 2026). ustawa o CIT art. 19 ust. 1 pkt 2 (t.j. Dz.U. 2025 poz. 278; same words in t.j. Dz.U. 2026
poz. 554, in force for tax years 2025 and 2026): "9 % podstawy opodatkowania od przychodów (dochodów) innych niż z zysków
kapitałowych – w przypadku podatników, u których przychody osiągnięte w roku podatkowym nie przekroczyły wyrażonej
w złotych kwoty odpowiadającej równowartości 2 000 000 euro przeliczonej według średniego kursu euro ogłaszanego przez
Narodowy Bank Polski na pierwszy dzień roboczy roku podatkowego, w zaokrągleniu do 1000 zł".
Art. 19 ust. 1d: "stosują stawkę podatku, o której mowa w tym przepisie, jeżeli posiadają status małego podatnika";
art. 4a pkt 10: "małym podatniku – oznacza to podatnika, u którego wartość przychodu ze sprzedaży (wraz z kwotą należnego
podatku od towarów i usług) nie przekroczyła w poprzednim roku podatkowym wyrażonej w złotych kwoty odpowiadającej
równowartości 2 000 000 euro; przeliczenia kwot wyrażonych w euro dokonuje się według średniego kursu euro ogłaszanego
przez Narodowy Bank Polski na pierwszy dzień roboczy października poprzedniego roku podatkowego, w zaokrągleniu do 1000 zł".
NBP table A EUR mid rates (api.nbp.pl): 1 Oct 2024 4,2846; 2 Jan 2025 4,2668; 1 Oct 2025 4,2586; 2 Jan 2026 4,2156.
Turnover is read as the year's revenue (przychody) and `company.priorYearRevenue` (else this year's turnover) as the
previous year's sales with VAT. Years other than 2025 and 2026: no limit set (19 %). -/

/-- art. 19 ust. 1 pkt 2: 2 000 000 euro at the first working day of the tax year, to 1000 zł. -/
def revenueCap9 (y : Nat) : Int :=
  if y == 2025 then 8534000 else if y == 2026 then 8431000 else -1

/-- art. 4a pkt 10: 2 000 000 euro at the first working day of October of the previous year, to 1000 zł. -/
def smallTaxpayerCap (y : Nat) : Int :=
  if y == 2025 then 8569000 else if y == 2026 then 8517000 else -1

/-- The previous year's sales with VAT (art. 4a pkt 10): `company.priorYearRevenue` when stated, else this year's turnover. -/
def priorSales (g : CanonGlobal) : Int :=
  TaxKernel.K.«priorYearRevenue».int (g.raw.getObjValD TaxKernel.K.«company».name) g.company.turnover

/-- ustawa o CIT art. 19 ust. 1a (t.j. Dz.U. 2026 poz. 554): a taxpayer formed by transformation, merger or division
(other than of a company into another company), by transformation of a sole trader or partnership, or to which a
business or its assets above 10 000 euro were contributed "nie stosuje przepisu ust. 1 pkt 2 w roku podatkowym, w
którym rozpoczął działalność, oraz w roku podatkowym bezpośrednio po nim następującym"; ust. 1c: the same for the
divided company and the contributing taxpayer "w roku podatkowym, w którym dokonano podziału albo wniesiono wkład,
oraz w roku podatkowym bezpośrednio po nim następującym"; ust. 1b: "nie stosuje się do podatkowych grup kapitałowych
oraz fundacji rodzinnych". Inputs: `company.restructuredThisOrPreviousYear` (one of the cases of ust. 1a or 1c falls
in this or the preceding tax year), flags `taxCapitalGroup`, `familyFoundation`. -/
def rate9Barred (g : CanonGlobal) : Bool :=
  TaxKernel.K.«restructuredThisOrPreviousYear».bool (g.raw.getObjValD TaxKernel.K.«company».name) ||
    g.company.flags.contains "taxCapitalGroup" || g.company.flags.contains "familyFoundation"

/-- The 9 % rate applies (art. 19 ust. 1 pkt 2 with ust. 1d): a stated turnover within the year's limit and a small
taxpayer by the previous year's sales. -/
def rate9 (g : CanonGlobal) : Bool :=
  decide (0 ≤ revenueCap9 g.year) && decide (0 < g.company.turnover) && decide (g.company.turnover ≤ revenueCap9 g.year)
    && decide (priorSales g ≤ smallTaxpayerCap g.year) && !rate9Barred g

/-- The CIT regime for this company: 9 % under art. 19 ust. 1 pkt 2, else 19 %. -/
def citFor (g : CanonGlobal) : CorpRegime :=
  if rate9 g then { cit with sched := Schedule.flat 900 } else cit

def citStatuteFor (g : CanonGlobal) : String :=
  if rate9 g then "ustawa o CIT art. 19 ust. 1 pkt 2, ust. 1d, art. 4a pkt 10 (9 %: revenue within 2 000 000 euro, small taxpayer)"
  else citStatute

def rate9Note : String :=
  "CIT art. 19 ust. 1 pkt 2 (9 %): turnover is taken as the year's revenue and priorYearRevenue (else this year's turnover) as the previous year's sales with VAT; capital-gains revenue (19 %), the exclusions of art. 19 ust. 1a-1c (restructured or split taxpayers, tax capital groups, family foundations), a tax year other than 12 months (2026 pkt 2 lit. b) and a first year of business (ust. 1e) are not distinguished"

/-- ustawa o CIT art. 21 ust. 1 pkt 1, 2a; ustawa o PIT art. 29 ust. 1 pkt 1, 5, art. 30a ust. 1 pkt 1-2 -/
def p8wht2 : Wht :=
  { name := "Zryczałtowany podatek (odsetki, należności licencyjne, usługi)", rules := [
    { kind := .interest, toCompany := some true, minStakeBp := 0, rateBp := 2000, statute := "ustawa o CIT art. 21 ust. 1 pkt 1: 20 % on interest" },   { kind := .royalty, toCompany := some true, minStakeBp := 0, rateBp := 2000, statute := "ustawa o CIT art. 21 ust. 1 pkt 1: 20 % on royalties and know-how" },   { kind := .services, toCompany := some true, minStakeBp := 0, rateBp := 2000, statute := "ustawa o CIT art. 21 ust. 1 pkt 2a: 20 % on advisory, accounting, market research, legal, advertising, management and control, data processing, recruitment and guarantee services" },   { kind := .interest, toCompany := some false, minStakeBp := 0, rateBp := 1900, statute := "ustawa o PIT art. 30a ust. 1 pkt 1-2: 19 % on loan and securities interest" },   { kind := .royalty, toCompany := some false, minStakeBp := 0, rateBp := 2000, statute := "ustawa o PIT art. 29 ust. 1 pkt 1: 20 % on royalties" },   { kind := .services, toCompany := some false, minStakeBp := 0, rateBp := 2000, statute := "ustawa o PIT art. 29 ust. 1 pkt 5: 20 % on advisory, accounting, market research, legal, advertising, management services" }] }

-- provenance: property (well-formedness of the parameter record)
theorem p8wht2_valid : TaxKernel.Global.Wht.wf p8wht2 = true := by decide

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1200 Podatek dochodowy od osób prawnych", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then [(citFor g).citCharge g.company (citStatuteFor g)] else [])
       ++ (if g.entity == .company then wht.charges g.company else []) },
   { name := "1200 Zryczałtowany podatek (odsetki, należności licencyjne, usługi) (pass 8)", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then p8wht2.charges g.company else []) }]

def absent : List Absent :=
  []

def notes : List String := ["PL 1200: t.j. Dz.U. 2025 poz. 278", "PL 1200 withholding pass 8 (interest, royalty, services): teksty jednolite 2025 (`pl/law/cit_tj2025.txt`, `pl/law/pit_tj2025.txt`) (grade A)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .company && g.company.interestExpense > 0 then ["interest limitation (ATAD art. 4 transposition) not modelled"] else [])
  ++ (if g.entity == .company && g.company.lossesForward > 0 then
        ["CIT art. 7 ust. 5: lossesForward assumes one eligible same-source loss within five tax years and a one-off election; original-loss 50% annual method, prior use and multiple vintages need separate facts"] else [])
  ++ (if g.entity == .company then ["group regimes, CFC, transfer pricing and treaties out of scope"] else [])
  ++ (if g.entity == .company && rate9 g then [rate9Note] else [])
  ++ (if g.entity == .company && g.company.paymentsAbroad.any (·.kind == .services) then ["1200 withholding: services are taken as the intangible services listed in CIT art. 21 ust. 1 pkt 2a / PIT art. 29 ust. 1 pkt 5; other services bear none"] else [])
  ++ (if g.entity == .company && g.company.paymentsAbroad.any (fun p => p.kind == .interest || p.kind == .royalty) then ["1200 withholding: the art. 21 ust. 3 exemption for EU associated companies and the 2 000 000 zł pay-and-refund threshold (art. 26 ust. 2e) not applied"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cit.citTax { profit := 100000, turnover := 10000000 } == 19000
#guard cit.citTax { profit := 1000000, turnover := 10000000 } == 190000
#guard ({ cit with sched := Schedule.flat 900 } : CorpRegime).citTax { profit := 100000, turnover := 1000000 } == 9000
#guard revenueCap9 2026 == 8431000 && smallTaxpayerCap 2026 == 8517000 && revenueCap9 2025 == 8534000 && smallTaxpayerCap 2025 == 8569000
#guard wht.amount { kind := .dividend, amount := 100000, toCompany := true, stakeBp := 0 } == 19000
#guard p8wht2.amount { kind := .interest, amount := 100000, toCompany := true, stakeBp := 0 } == 20000
#guard p8wht2.amount { kind := .royalty, amount := 100000, toCompany := true, stakeBp := 0 } == 20000
#guard p8wht2.amount { kind := .services, amount := 100000, toCompany := true, stakeBp := 0 } == 20000
#guard p8wht2.amount { kind := .interest, amount := 100000, toCompany := false, stakeBp := 0 } == 19000
#guard p8wht2.amount { kind := .royalty, amount := 100000, toCompany := false, stakeBp := 0 } == 20000
#guard p8wht2.amount { kind := .services, amount := 100000, toCompany := false, stakeBp := 0 } == 20000

end PlGlobal.Corporate
