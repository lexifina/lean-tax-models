import TaxKernel.Global
import R5Common
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Georgia 2025: profit tax (1200), distribution model

Tax Code of Georgia (Law No 3591 of 17 September 2010), official English translation on matsne.gov.ge
(document 1043717, consolidated version of 28/10/2026 fetched 2026-11-21, extract `law/matsne_1043717_en_art97-98.txt`):
* art. 97(1): the object of profit taxation of a resident enterprise is (a) the distributed profit, (b) expenses or
  other payments not related to the economic activity, (c) free supplies and transfers, (d) representation expenses
  above the limit; art. 97(10): "the amount subject to profit taxation shall be calculated by dividing the sum of a
  disbursement made/expense paid ... by 0.85". Art. 97 was last amended by Law No 4364 (website 11.7.2024): the
  wording applies to the whole of 2025.
* art. 98(1): "The profit tax rate shall be 15%", except (2) pre-1998 oil and gas agreements 10 %, (4) banking
  institutions, credit unions, microfinance organisations and loan providers 20 % on taxable profit, (5)-(6) gambling.
  Last amendment Law No 134 of 13 December 2024 (website 29.12.2024): in force for 2025.
* art. 98¹(1): distributed profit is a profit distributed to a partner as a dividend, in money or in kind.

* art. 97(12) & art. 98(4) (official Georgian consolidated Tax Code on matsne.gov.ge 1043717 of 28/10/2026,
  SHA256 bdefcf11...; in force for both 2025 and 2026, unchanged since Law №134 of 13.12.2024):
  - art. 97(12): "საბანკო დაწესებულების, საკრედიტო კავშირის, მიკროსაფინანსო ორგანიზაციის, სესხის გამცემი სუბიექტის
    მოგების გადასახადით დაბეგვრის ობიექტია სხვაობა კალენდარული წლის განმავლობაში მიღებულ ერთობლივ შემოსავალსა და ამ
    კოდექსით გათვალისწინებული გამოქვითვების თანხებს შორის." (taxable base is net taxable profit, not distributed
    profit);
  - art. 98(4): "საბანკო დაწესებულების, საკრედიტო კავშირის, მიკროსაფინანსო ორგანიზაციის, სესხის გამცემი სუბიექტის
    დასაბეგრი მოგება იბეგრება 20 პროცენტით." (20 % on taxable profit; art. 121(4) loss carryforward up to 5 years).

Inputs: for ordinary resident enterprises, `dividendsPaid` (art. 97(1)(a)) and `addBacks` (art. 97(1)(b)-(d)):
Tax = 15 % × (amount / 0.85), each step rounded down. For banking institutions / credit unions / microfinance
organisations / loan providers (`flags` contains `"bank"` or `company.sector == "bank"`), art. 97(12) & art. 98(4):
Tax = 20 % × max(0, profit + addBacks - exemptIncome - lossesForward), rounded down. Gambling and pre-1998 oil/gas
regimes are not computed. **Grade A** (official Georgian and English statute texts read, 2025 and 2026).
-/

namespace GeGlobal
open TaxKernel TaxKernel.Global R5Common

/-- art. 97(10): the amount subject to profit tax, the disbursement divided by 0.85. -/
def grossUp (x : Int) : Int := divR .down (pos x * 100) 85

def profitTax (amount : Int) : Int := divR .down (grossUp amount * 1500) 10000

/-- Withholding at source on a non-resident's Georgian-source income (Tax Code art. 134(1); matsne English
consolidation, an archived copy 2025-12-21, `law/matsne_1043717_en_full_cap20251221.txt`). -/
def geWht : Wht :=
  { name := "გადასახადი გადახდის წყაროსთან (withholding)",
    rules := [{ kind := .dividend, rateBp := 500, statute := "Tax Code art. 134(1)(a), 130(1) (5 %)" },
              { kind := .interest, rateBp := 500, statute := "Tax Code art. 134(1)(b), 131(1) (5 %)" },
              { kind := .royalty, rateBp := 500, statute := "Tax Code art. 134(1)(b1) (5 %)" },
              { kind := .services, rateBp := 1000, statute := "Tax Code art. 134(1)(e) other Georgian-source amounts (10 %)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem geWht_valid : TaxKernel.Global.Wht.wf geWht = true := by decide

/-- Withholding at source for licensed financial institutions / banks: art. 130(8) exempts dividends paid from 2023+
profits and art. 131(5) exempts interest paid by a licensed financial institution (2025 and 2026). -/
def geBankWht : Wht :=
  { name := "გადასახადი გადახდის წყაროსთან (withholding)",
    rules := [{ kind := .dividend, rateBp := 0, statute := "Tax Code art. 130(8): dividends from bank/financial institution 2023+ profits exempt (0 %); 2025 and 2026" },
              { kind := .interest, rateBp := 0, statute := "Tax Code art. 131(5): interest from licensed financial institution exempt (0 %); 2025 and 2026" },
              { kind := .royalty, rateBp := 500, statute := "Tax Code art. 134(1)(b1) (5 %)" },
              { kind := .services, rateBp := 1000, statute := "Tax Code art. 134(1)(e) other Georgian-source amounts (10 %)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem geBankWht_valid : TaxKernel.Global.Wht.wf geBankWht = true := by decide

/-- Withholding at source for Free Industrial Zone (FIZ) enterprises: art. 130(7) exempts FIZ dividends (0 %)
and art. 131(9) exempts FIZ interest (0 %) in 2025 and 2026. -/
def geFizWht : Wht :=
  { name := "გადასახადი გადახდის წყაროსთან (withholding)",
    rules := [{ kind := .dividend, rateBp := 0, statute := "Tax Code art. 130(7): FIZ enterprise dividends exempt (0 %); 2025 and 2026" },
              { kind := .interest, rateBp := 0, statute := "Tax Code art. 131(9): FIZ enterprise interest exempt (0 %); 2025 and 2026" },
              { kind := .royalty, rateBp := 500, statute := "Tax Code art. 134(1)(b1) (5 %)" },
              { kind := .services, rateBp := 1000, statute := "Tax Code art. 134(1)(e) other Georgian-source amounts (10 %)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem geFizWht_valid : TaxKernel.Global.Wht.wf geFizWht = true := by decide

/-- Withholding at source for slot-machine / systemic-electronic gambling operators taxed under art. 98(6):
art. 130(9) exempts dividends paid from 2025+ profits (0 %). -/
def geGamblingOpWht : Wht :=
  { name := "გადასახადი გადახდის წყაროსთან (withholding)",
    rules := [{ kind := .dividend, rateBp := 0, statute := "Tax Code art. 130(9): slot-machine/systemic-electronic gambling operator dividends from 2025+ profits exempt (0 %); 2025 and 2026" },
              { kind := .interest, rateBp := 500, statute := "Tax Code art. 134(1)(b), 131(1) (5 %)" },
              { kind := .royalty, rateBp := 500, statute := "Tax Code art. 134(1)(b1) (5 %)" },
              { kind := .services, rateBp := 1000, statute := "Tax Code art. 134(1)(e) other Georgian-source amounts (10 %)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem geGamblingOpWht_valid : TaxKernel.Global.Wht.wf geGamblingOpWht = true := by decide

def isBank (g : CanonGlobal) : Bool :=
  g.company.flags.contains "bank" || g.company.flags.contains "creditUnion" ||
  g.company.flags.contains "mfi" || g.company.flags.contains "loanProvider" ||
  TaxKernel.K.«sector».str (g.raw.getObjValD TaxKernel.K.«company».name) == "bank"

def isFiz (g : CanonGlobal) : Bool :=
  g.company.flags.contains "fiz"

def isGamblingOp (g : CanonGlobal) : Bool :=
  g.company.flags.contains "gambling" ||
  (TaxKernel.K.«gambling».arr g.raw).toList.any (fun j =>
    TaxKernel.K.«role».str j == "operator" && (TaxKernel.K.«kind».str j == "gamingMachine" || TaxKernel.K.«kind».str j == "online"))

/-- art. 97(12), art. 121(4), art. 130(2): taxable profit base of a banking institution / credit union / microfinance /
loan provider; qualifying intercompany dividends (`dividendsReceived`, included in `profit`) excluded per art. 130(2). -/
def bankTaxableBase (c : Company) : Int :=
  pos (c.profit + c.addBacks - c.exemptIncome - pos c.dividendsReceived - c.lossesForward)

/-- art. 98(4): 20 % profit tax on taxable profit of financial institutions (no ÷ 0.85 gross-up). -/
def bankProfitTax (c : Company) : Int :=
  divR .down (bankTaxableBase c * 2000) 10000

/-- Tax Code arts. 97(9¹),(9³), 98(5)-(6) (verified identical in 2025 and 2026): corporate slot-machine / systemic-electronic
gambling operator GGR (`pos (stakes - winnings)`): 5 % on online foreign-citizen players (`foreign: true`, art. 98(5));
20 % otherwise (art. 98(6)). -/
def gamblingCitCharges (g : CanonGlobal) : List Charge :=
  (TaxKernel.K.«gambling».arr g.raw).toList.zipIdx.flatMap fun (j, idx) =>
    let kind := TaxKernel.K.«kind».str j
    let role := TaxKernel.K.«role».str j
    if role == "operator" && (kind == "gamingMachine" || kind == "online") then
      let ggr := pos (pos (TaxKernel.K.«stakes».int j) - pos (TaxKernel.K.«winnings».int j))
      if ggr == 0 then [] else
      if kind == "online" && TaxKernel.K.«foreign».bool j false then
        [charge .cit "მოგების გადასახადი (online gambling operator GGR, foreign-citizen players, 5 %)" ggr id (fun b => divR .down (b * 500) 10000)
          (event := s!"gambling {idx + 1} ({kind})")
          (statute := "Tax Code art. 97(9¹),(9³), 98(5): systemic-electronic gambling operator GGR from foreign citizens 5 %; 2025 and 2026")]
      else
        [charge .cit s!"მოგების გადასახადი ({kind} gambling operator GGR, 20 %)" ggr id (fun b => divR .down (b * 2000) 10000)
          (event := s!"gambling {idx + 1} ({kind})")
          (statute := "Tax Code art. 97(9¹), 98(6): slot-machine/systemic-electronic gambling operator GGR 20 %; 2025 and 2026")]
    else []

/-- Tax Code arts. 130(1),(7)-(9), 131(1),(5),(8)-(9), 134(1): company payments abroad WHT, honoring
per-payment `listedDebt` exemption (art. 131(8), 0 % on qualifying listed debt securities). -/
def geWhtCharges (g : CanonGlobal) : List Charge :=
  let w := if isBank g then geBankWht else if isFiz g then geFizWht else if isGamblingOp g then geGamblingOpWht else geWht
  let rawPs := (TaxKernel.K.«paymentsAbroad».arr (g.raw.getObjValD TaxKernel.K.«company».name)).toList
  g.company.paymentsAbroad.zipIdx.map fun (p, i) =>
    let pJ := rawPs.getD i Lean.Json.null
    if p.kind == .interest && TaxKernel.K.«listedDebt».bool pJ false then
      charge (if p.toCompany then .cit else .pit) w.name p.amount id (fun _ => 0)
        (event := s!"payment {i + 1} ({p.kind.name})") (bearer := .withheld)
        (statute := "Tax Code art. 131(8): interest on qualifying listed debt securities exempt (0 %); 2025 and 2026")
    else
      w.chargeOf p i

def corporate : Family :=
  { name := "1200 მოგების გადასახადი", covers := [.cit],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      (if isBank g then
        [charge .cit "მოგების გადასახადი (financial institution profit tax, 20 %)" (bankTaxableBase g.company) id (fun x => divR .down (x * 2000) 10000)
          (statute := "Tax Code art. 97(12), 98(4) (20 % on taxable profit), 121(4) (loss carryforward), 130(2) (intercompany dividends excluded); 2025 and 2026")]
      else
        [charge .cit "მოგების გადასახადი (profit tax)" (g.company.dividendsPaid + g.company.addBacks) grossUp (fun x => divR .down (x * 1500) 10000)
          (statute := "Tax Code art. 97(1), 97(10) (÷ 0.85), 98(1) (15 %), 98¹")])
      ++ gamblingCitCharges g
      ++ geWhtCharges g }

def corporateUnsupported (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  (if isBank g then
    ["profit tax (art. 97(12), 98(4)): 20 % applied to taxable profit; bank-specific reserve deductions are not separately adjusted; dividendsReceived excluded per art. 130(2) assuming qualifying resident enterprise payer; art. 130(8) 0 % dividend WHT assumes distribution from 2023+ profits"] else [])
  ++ (let gs := (TaxKernel.K.«gambling».arr g.raw).toList
      (if gs.any (fun j => TaxKernel.K.«role».str j == "operator" && TaxKernel.K.«kind».str j == "online" && !TaxKernel.K.«foreign».bool j false) then
        ["gambling operator CIT (art. 97(9¹), 98(6)): 20 % on GGR applied (set foreign: true on online operator record for 5 % foreign-citizen rate, art. 98(5))"] else [])
      ++ (if gs.any (fun j => TaxKernel.K.«role».str j == "operator" && !(TaxKernel.K.«kind».str j == "gamingMachine" || TaxKernel.K.«kind».str j == "online")) then
        ["gambling operator CIT: non-slot/non-online gambling kinds (casino/betting/lottery) not separately computed"] else []))
  ++ (if g.company.paymentsAbroad.isEmpty then [] else
    ["withholding: art. 134(1¹) 15 % to persons registered in preferential-tax countries not separately applied"])

-- a dividend of 850 000: 850 000 / 0.85 = 1 000 000, tax 150 000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard profitTax 850000 == 150000
#guard grossUp 85 == 100
#guard profitTax 0 == 0
#guard bankProfitTax { profit := 1000000 } == 200000
#guard bankProfitTax { profit := 1000000, addBacks := 50000, exemptIncome := 100000, lossesForward := 150000 } == 160000
#guard bankProfitTax { profit := 500000, dividendsReceived := 100000 } == 80000
#guard bankProfitTax { profit := -50000 } == 0
#guard geWht.amount { kind := .services, amount := 100000 } == 10000
#guard geWht.amount { kind := .dividend, amount := 100000 } == 5000
#guard geBankWht.amount { kind := .dividend, amount := 100000 } == 0
#guard geBankWht.amount { kind := .interest, amount := 100000 } == 0
#guard geBankWht.amount { kind := .royalty, amount := 100000 } == 5000
#guard geBankWht.amount { kind := .services, amount := 100000 } == 10000

/-! O2B probe pins (Tax Code arts. 97-98; law/matsne_1043717_en_art97-98.txt). -/
private def o2bT (s : String) : CanonGlobal := match Lean.Json.parse s with | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default) | .error _ => default
-- provenance: statute (art. 97(10), 98(1): 15 % of distributed profit / 0.85; floor(12345700/85)=145243, floor(145243*1500/10000)=21786)
#guard profitTax 123457 == 21786
#guard (corporate.run [] { id := "t", year := 2026, entity := .company, household := { id := "t", year := 2026 }, company := { dividendsPaid := 123457 } } []).map (·.due) == [21786]
-- provenance: statute (art. 98(4): 20 % on taxable profit of a financial institution; floor(123457*2000/10000)=24691)
#guard bankProfitTax { profit := 123457 } == 24691
#guard (corporate.run [] { id := "t", year := 2026, entity := .company, household := { id := "t", year := 2026 }, company := { profit := 123457, flags := ["bank"] } } []).map (·.due) == [24691]
-- provenance: statute (art. 98(6): slot-machine operator GGR 20 %; ggr 223457-100000=123457, floor(24691.4)=24691)
#guard (gamblingCitCharges (o2bT "{\"id\":\"t\",\"year\":2026,\"entity\":\"company\",\"company\":{},\"gambling\":[{\"role\":\"operator\",\"kind\":\"gamingMachine\",\"stakes\":223457,\"winnings\":100000}]}")).map (·.due) == [24691]
-- provenance: statute (art. 98(5): online operator GGR from foreign-citizen players 5 %; floor(6172.85)=6172)
#guard (gamblingCitCharges (o2bT "{\"id\":\"t\",\"year\":2026,\"entity\":\"company\",\"company\":{},\"gambling\":[{\"role\":\"operator\",\"kind\":\"online\",\"foreign\":true,\"stakes\":223457,\"winnings\":100000}]}")).map (·.due) == [6172]

end GeGlobal
