import TaxKernel.Global2
import R5Common
import TaxKernel.WellFormed

/-!
# Saudi Arabia 2025: income tax on companies (1200) and withholding on payments to non-residents

Source: Income Tax Law (Royal Decree M/1, 15/1/1425H), laws.boe.gov.sa as archived on 2025-05-07 (`law/itl_2025.html`):
* art. 7(a): "سعر الضريبة على الوعاء الضريبي هو عشرون بالمائة (20%)" for resident capital companies (on the
  non-Saudi/non-GCC share: the Saudi share pays zakat instead, P7), non-Saudi resident individuals in business, and
  non-residents through a permanent establishment; art. 7(b) natural gas 30 %; 7(c) oil and hydrocarbons 85 % (flags).
  The share of the company's profit owned by Saudi/GCC holders is the input field `zakatShareBp` (bp, default 0:
  the whole profit is taxed).
* art. 21(a): net operating losses carried forward until recovered; Implementing Regulations art. 11(1)
  (ZATCA Arabic consolidation archived 2025-11-18, `law/zatca/Regulations_of_Income_Tax.pdf`):
  "على أن يكون الحد الأقصى المسموح بحسمه في كل سنة ضريبية لا يتجاوز (25%) من الربح السنوي طبقاً لإقرار المكلف"
  (annual deduction capped at 25 % of the year's profit; conditions in art. 11(2)-(4) on pre-1421H/exempt losses,
  audited accounts and >= 50 % ownership/control change are not modelled).
* art. 68(a): withholding on payments from a Saudi source to non-residents: rent 5 %, royalties ("إتاوة أو ريع") 15 %,
  management fees 20 %, air tickets and freight 5 %, international telecom 5 %; other payments as the Regulations set
  (dividends and interest: in the Regulations).
* Implementing Regulations (Ministerial Resolution 1535, 1425H, as amended to Resolution 2568, 1440H; ZATCA Arabic
  consolidation archived 2025-11-18, `law/zatca/Regulations_of_Income_Tax.pdf`) art. 63(1): management fees 20 %;
  royalties and technical services to the head office or a related company 15 %; other technical or consulting
  services, rent, air tickets and freight, dividends, loan returns, insurance premiums 5 %; any other payments 15 %.
-/

namespace SaGlobal
open TaxKernel TaxKernel.Global R5Common

def citRate (co : Company) : Int :=
  if co.flags.contains "hydrocarbons" then 8500 else if co.flags.contains "naturalGas" then 2000 /- 2 Dec 2026: ITL art. 7(b) as amended (held itl_2025.html): "سعر الضريبة على الوعاء الضريبي للمكلف الذي يعمل في مجال استثمار الغاز الطبيعي هو عشرون بالمائة (20%)" (was 30 %) -/ else 2000

/-- The Saudi/GCC share, bp: the complement of the kernel 2.1 taxable share. -/
def zakatShareBp (g : CanonGlobal) : Int :=
  BP - ({ regime := { name := "", sched := Schedule.flat 0 }, shareKey := some TaxKernel.Global.zakatShareBpKey, shareComplement := true } : CorpRule).shareOf g

-- 2 Dec 2026: Implementing Regulations art. 11(1) (ZATCA Regulations_of_Income_Tax.pdf, read 2 Dec 2026):
-- "على أن يكون الحد الأقصى المسموح بحسمه في كل سنة ضريبية لا يتجاوز (25%) من الربح السنوي طبقا لإقرار المكلف": losses carried
-- forward reduce at most 25 % of the year profit.
def incomeTax (co : Company) : CorpRegime := { name := "ضريبة الدخل", sched := Schedule.flat (citRate co), lossFull := 0, lossExcessBp := 2500 }

def whtNonResident : Wht :=
  { name := "ضريبة الاستقطاع",
    rules := [{ kind := .rent, rateBp := 500, statute := "ITL art. 68(a)(1) (5 %)" },
              { kind := .royalty, rateBp := 1500, statute := "ITL art. 68(a)(2) (15 %)" },
              { kind := .services, rateBp := 500, statute := "Implementing Regulations art. 63(1) technical or consulting services (5 %)" },
              { kind := .dividend, rateBp := 500, statute := "Implementing Regulations art. 63(1) dividends (5 %)" },
              { kind := .interest, rateBp := 500, statute := "Implementing Regulations art. 63(1) loan returns (5 %)" },
              -- 2 Dec 2026: ITL art. 68(a)(6) "أي دفعات أخرى تحددها اللائحة على ألا يتجاوز سعر الضريبة 15%"; Implementing Regulations art. 63(1): any other payments 15 % (technical and consulting services keep their own 5 % line above)
              { kind := .other, rateBp := 1500, statute := "ITL art. 68(a)(6); Implementing Regulations art. 63(1): any other payments (15 %)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem whtNonResident_valid : TaxKernel.Global.Wht.wf whtNonResident = true := by decide

/-- Kernel 2.1 `CorpRule`: CIT on the non-Saudi/non-GCC share (`zakatShareBp` read as the complement). -/
def saRule (co : Company) : CorpRule := { regime := incomeTax co, shareKey := some TaxKernel.Global.zakatShareBpKey, shareComplement := true }

def corporate : Family :=
  { name := "1200 ضريبة الدخل", covers := [.cit, .incomeOther],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      let co := g.company
      [(saRule co).citCharge g s!"ITL art. 7 ({citRate co / 100} %) on the non-Saudi share ({(saRule co).shareOf g} bp), art. 21 / Regs art. 11(1) (25 % loss cap)"]
      ++ whtNonResident.charges co }

def corporateUnsupported (g : CanonGlobal) : List String :=
  corpInputsUnread g false true false true

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (incomeTax {}).citTax { profit := 1000000 } == 200000
#guard (incomeTax {}).citTax { profit := 1000000, lossesForward := 1000000 } == 150000
#guard (incomeTax {}).citTax { profit := 1000000, lossesForward := 100000 } == 180000
#guard (incomeTax {}).citTax { profit := 0, lossesForward := 1000000 } == 0
#guard whtNonResident.amount { kind := .royalty, amount := 100000 } == 15000
#guard whtNonResident.amount { kind := .dividend, amount := 100000 } == 5000
#guard whtNonResident.amount { kind := .services, amount := 100000 } == 5000

-- provenance: statute (ITL art. 7(c) itl_2025.txt:196 "خمسة وثمانون بالمائة (85%)"; ITL art. 68(a) and Regulations art. 63(1): rent, loan returns 5 %, other payments 15 %)
-- arithmetic: 100000 * 5 % = 5000; 100000 * 15 % = 15000.
#guard citRate { flags := ["hydrocarbons"] } == 8500
#guard whtNonResident.amount { kind := .rent, amount := 100000 } == 5000
#guard whtNonResident.amount { kind := .interest, amount := 100000 } == 5000
#guard whtNonResident.amount { kind := .other, amount := 100000 } == 15000

end SaGlobal
