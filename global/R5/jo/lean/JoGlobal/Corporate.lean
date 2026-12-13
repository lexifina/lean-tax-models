import TaxKernel.Global
import R5Common
import TaxKernel.Keys
import TaxKernel.WellFormed

/-!
# Jordan 2025: income tax on juristic persons and the national contribution (1200)

Source: Income Tax Law No. 34 of 2014 as amended by Law No. 38 of 2018, ISTD consolidated text (`law/itl_p2.txt`):
* art. 11(b): "(20%) … لجميع الأشخاص الاعتباريين" except (2) "(24%)" basic telecom, electricity distribution and
  generation, mining of basic materials, insurance and reinsurance, financial intermediation, financial companies and
  leasing; (3) "(35%) … للبنوك".
* art. 11(و): national contribution on taxable income: 3 % banks and electricity; 7 % basic mining; 4 % financial
  intermediation and leasing; 2 % basic telecom and insurance; "1% … لباقي الأشخاص الاعتباريين".
Sector flags on the company: `bank`, `telecomEnergy`, `mining`, `financial`, `insurance`.
The precise flags `electricityGeneration` and `electricityDistribution` identify companies described by
"شركات توزيع وتوليد الكهرباء": art. 11(b)(2) "(24%) أربعة وعشرون بالمائة" and art. 11(و)(1)(أ)
"3% من الدخل الخاضع للضريبة للبنوك وشركات توزيع وتوليد الكهرباء". These continuing rates apply in
2025 and 2026 (the 2026 corporate family uses this module). Held official consolidation captured 2026-11-20:
https://istd.gov.jo/AR/List/قانون_ضريبة_الدخل ; original page 2 SHA256
eb3dbb380f23c32b7f399ce8c66971fc2f1230363b058df90a8f2a6010799d3c.
The legacy `telecomEnergy` flag alone retains the basic-telecommunications rate; electricity requires a precise flag.
-/

namespace JoGlobal
open TaxKernel TaxKernel.Global R5Common

def has (co : Company) (f : String) : Bool := co.flags.contains f

/-- Art. 11(b)(2), 11(و)(1)(أ): electricity generation or distribution as a company activity fact. -/
def electricitySector (co : Company) : Bool :=
  has co TaxKernel.K.«electricityGeneration».name || has co TaxKernel.K.«electricityDistribution».name

def citRate (co : Company) : Int :=
  if has co TaxKernel.K.«bank».name then 3500
  else if electricitySector co || has co TaxKernel.K.«telecomEnergy».name || has co TaxKernel.K.«mining».name || has co TaxKernel.K.«financial».name || has co TaxKernel.K.«insurance».name then 2400 else 2000

def ncRate (co : Company) : Int :=
  if has co TaxKernel.K.«bank».name || electricitySector co then 300 else if has co TaxKernel.K.«mining».name then 700 else if has co TaxKernel.K.«financial».name then 400
  else if has co TaxKernel.K.«telecomEnergy».name || has co TaxKernel.K.«insurance».name then 200 else 100

def it (co : Company) : CorpRegime := { name := "ضريبة الدخل", sched := Schedule.flat (citRate co) }

/-- art. 12(B)(1): "Any person who owed or paid a taxable income to a non-resident person … shall withhold … (10%)"
(Arabic text of art. 12 in `law/itl_p2.txt`); taxable Jordanian-source income includes interest (art. 3(A)(2)),
royalties (3(A)(3)) and services used in the Kingdom (3(A)(12)); dividends of resident companies are exempt
(art. 4(A)(8); ISTD unofficial English consolidation, an archived copy 2023-10-10, `law/jo_itl_34_2014_en_consol2018.pdf`). -/
def joWht : Wht :=
  { name := "اقتطاع الضريبة (غير المقيم)",
    rules := [{ kind := .interest, rateBp := 1000, statute := "ITL 34/2014 art. 12(B)(1), 3(A)(2) (10 %)" },
              { kind := .royalty, rateBp := 1000, statute := "ITL 34/2014 art. 12(B)(1), 3(A)(3) (10 %)" },
              { kind := .services, rateBp := 1000, statute := "ITL 34/2014 art. 12(B)(1), 3(A)(12) (10 %)" },
              WhtRule.zero .dividend "ITL 34/2014 art. 4(A)(8): dividends of resident companies exempt"] }

-- provenance: property (well-formedness of the parameter record)
theorem joWht_valid : TaxKernel.Global.Wht.wf joWht = true := by decide

/-- Official ISTD Instructions No. 2 of 2019, 13(c)(1), 14 and 16:
separate national-contribution collection on taxable payments to non-resident legal persons.
The ordinary other-company rate is 1%; special recipient sectors require additional facts. -/
def joNationalWht : Wht :=
  { name := "اقتطاع المساهمة الوطنية (غير المقيم)",
    rules := [{ kind := .interest, toCompany := some true, rateBp := 100,
                statute := "ITL 34/2014 art. 11(F)(1)(e); ISTD Instructions2/2019 art.13(c)(1),14,16 (1 % ordinary non-resident legal person)" },
              { kind := .royalty, toCompany := some true, rateBp := 100,
                statute := "ITL 34/2014 art. 11(F)(1)(e); ISTD Instructions2/2019 art.13(c)(1),14,16 (1 % ordinary non-resident legal person)" },
              { kind := .services, toCompany := some true, rateBp := 100,
                statute := "ITL 34/2014 art. 11(F)(1)(e); ISTD Instructions2/2019 art.13(c)(1),14,16 (1 % ordinary non-resident legal person)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem joNationalWht_valid : TaxKernel.Global.Wht.wf joNationalWht = true := by decide

def corporate : Family :=
  { name := "1200 ضريبة الدخل والمساهمة الوطنية", covers := [.cit],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      let co := g.company
      [(it co).citCharge co s!"ITL 34/2014 art. 11(b) ({citRate co / 100} %)",
       charge .cit "المساهمة الوطنية" ((it co).taxableProfit co) id (fun t => divR .down (ncRate co * pos t) BP)
         (statute := s!"ITL 34/2014 art. 11(و) ({ncRate co} bp)")] ++ joWht.charges co ++ joNationalWht.charges co }

def corporateUnsupported (g : CanonGlobal) : List String :=
  corpInputsUnread g true true false true
  ++ (if g.entity == .company && !g.company.paymentsAbroad.isEmpty then ["National-contribution withholding uses the ordinary 1 % non-resident legal-person rate. Special recipient sectors in ITL11(F)(1) require recipient activity facts; their higher rates are not separated. Non-resident individuals: the 1 % levy above JOD200000 under Instructions2/2019 art.13(c)(2) requires recipient annual-payment aggregation and is not computed."] else [])
  ++ (if g.entity == .company && g.company.paymentsAbroad.any (fun p => p.kind == .interest) then ["withholding on interest: 10 % income tax plus 1 % national contribution for ordinary non-resident legal persons (Instructions2/2019 art.13); bank-deposit interest (5 % / 7 %, art. 12(A)(2)) not distinguished"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (it {}).citTax { profit := 1000000 } == 200000
#guard joWht.amount { kind := .royalty, amount := 100000 } == 10000
#guard (it { flags := ["bank"] }).citTax { profit := 1000000 } == 350000

/- Art. 11(b): 20 % other legal persons, 24 % telecom/energy, 35 % banks on 123,457: 24,691.4 -> 24,691;
   43,209.95 -> 43,209; 29,629.68 -> 29,629. Art. 11(و)(1): 3 % banks, 7 % mining, 4 % financial, 2 % telecom/
   insurance, 1 % others. Art. 12(B)(1) 10 %: 12,345.7 -> 12,345; Instructions 2/2019 1 %: 1,234.57 -> 1,234. -/
-- provenance: statute (ITL 34/2014 art. 11(b), 11(و)(1), 12(B)(1); jo_itl_34_2014_en_consol2018.pdf lines 670-731)
#guard (it {}).citTax { profit := 123457 } == 24691
#guard (it { flags := ["bank"] }).citTax { profit := 123457 } == 43209
#guard (it { flags := [TaxKernel.K.«telecomEnergy».name] }).citTax { profit := 123457 } == 29629
#guard ncRate { flags := ["bank"] } == 300 ∧ ncRate { flags := [TaxKernel.K.«mining».name] } == 700
#guard ncRate { flags := [TaxKernel.K.«financial».name] } == 400 ∧ ncRate { flags := [TaxKernel.K.«telecomEnergy».name] } == 200
#guard ncRate { flags := [TaxKernel.K.«insurance».name] } == 200 ∧ ncRate {} == 100
#guard ncRate { flags := [TaxKernel.K.«electricityGeneration».name] } == 300
#guard joWht.amount { kind := .interest, amount := 123457 } == 12345 ∧ joWht.amount { kind := .services, amount := 123457 } == 12345

end JoGlobal
