import KrGlobal.Pit

/-!
# Korea 2025: corporate income tax, local income tax on corporations, withholding on foreign corporations (1200)

Source: 법인세법 from law.go.kr (current text), dated by the article notes.
* **art. 55 (1)** (<개정 2024. 12. 31., 2025. 12. 23.>): the 2025 table (2024.12.31 wording; the 2025.12.23 amendment
  raises the rates by one point for years beginning 2026-01-01): ≤ 2억 9 %; ≤ 200억 19 %; ≤ 3,000억 21 %; above 24 %.
  The table itself is an image in the current text.
* **지방세법 art. 103-20**: local income tax on corporations, one tenth of those rates (0.9/1.9/2.1/2.4 %), modelled as a
  separate charge on the same base.
* **art. 98 (1)** (<개정 … 2019. 12. 31.>): interest 20 % (bonds 14 %), dividends 20 %, personal services 20 %,
  royalties 20 % of the amount paid to a foreign corporation.

**Session 10: the 2025 texts.** 법인세법 as in force on 2025-07-01 (law.go.kr lsiSeq 267551, Law No. 20613 of 2024-12-31,
): art. 55 (1) 1 table ≤ 2억 9 %, to 200억 19 %, to 3,000억 21 %, above 24 %
(1,800만 + 19 % over 2억; 37억 8천만 + 21 % over 200억; 625억 8천만 + 24 % over 3,000억). 지방세법 as in force on
2025-01-01 (lsiSeq 268065, Law No. 20630): art. 103-20 (1) 1 the same brackets at 9 / 19 / 21 / 24 per 1,000. The later
2025 versions (2025-10-01, Law 21065, Government Organization Act) do not amend these articles.
-/

namespace KrGlobal.Corporate
open TaxKernel TaxKernel.Global

def cit : CorpRegime :=
  { name := "법인세 (corporate income tax)",
    sched := Schedule.ofList [(0, 900), (200000000, 1900), (20000000000, 2100), (300000000000, 2400)] }

def citStatute : String := "법인세법 제55조 ① 1. (2025 version, Law 20613)"

def wht : Wht :=
  { name := "Withholding tax on payments to non-residents", rules := [
      { kind := .dividend, rateBp := 2000, statute := "법인세법 98 (1) 2" },
      { kind := .royalty, rateBp := 2000, statute := "법인세법 98 (1) 6" },
      { kind := .services, rateBp := 2000, statute := "법인세법 98 (1) 4" },
      { kind := .interest, rateBp := 2000, statute := "법인세법 98 (1) 1 나 (bonds 14 %: 가)" }] }

/-- 지방세법 art. 103-20: local income tax on corporations, one tenth of the 법인세법 art. 55 rates, same base. -/
def localIncome (co : Company) : Charge :=
  let b := cit.taxableProfit co
  charge .cit "법인지방소득세 (local income tax)" b id (fun x => (Schedule.ofList [(0, 90), (200000000, 190), (20000000000, 210), (300000000000, 240)]).tax {} x) (level := .local) (statute := "지방세법 art. 103-20 (2025 rates)")

/-- 법인세법 제98조 제1항 제1호 가목 (2025 lsiSeq 267551 & 2026 lsiSeq 280349):
    "국가ㆍ지방자치단체 및 내국법인이 발행하는 채권에서 발생하는 이자소득: 지급금액의 100분의 14".
    Applies 14 % WHT when a foreign-interest payment carries `assetKind = "bond"` / `"governmentSecurity"` or `bond = true`;
    all other non-resident interest stays at 20 % (제98조 제1항 제1호 나목). -/
def isBondPayment (pj : Lean.Json) : Bool :=
  let ak := match pj.getObjVal? "assetKind" with | .ok (.str s) => s | _ => ""
  let bf := match pj.getObjVal? "bond" with | .ok (.bool b) => b | _ => false
  bf || ak == "bond" || ak == "governmentSecurity"

def rawPayments (g : CanonGlobal) : Array Lean.Json :=
  let coRaw := match g.raw.getObjVal? "company" with | .ok j => j | _ => Lean.Json.null
  match coRaw.getObjVal? "paymentsAbroad" with
  | .ok (.arr a) => a
  | _ => match g.raw.getObjVal? "paymentsAbroad" with | .ok (.arr a) => a | _ => #[]

def whtCharges (g : CanonGlobal) : List Charge :=
  let raws := rawPayments g
  g.company.paymentsAbroad.zipIdx.map fun (p, i) =>
    if p.kind == .interest && isBondPayment (raws.getD i Lean.Json.null) then
      charge (if p.toCompany then .cit else .pit) wht.name p.amount id
        (fun _ => wht.round.ofTicks (1400 * pos p.amount))
        (event := s!"payment {i + 1} ({p.kind.name})") (bearer := .withheld)
        (statute := "법인세법 제98조 제1항 제1호 가목 (채권 이자소득 14 %)")
    else
      wht.chargeOf p i

def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       [cit.citCharge g.company citStatute]
       ++ whtCharges g
       ++ [localIncome g.company] }]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  (if true then ["minimum tax (조특법 132), the land-gain surtax (art. 55-2) and the 투자ㆍ상생 surtax (조특법 100-32) not modelled"] else [])
  ++ (if !g.company.paymentsAbroad.isEmpty then ["the 10 % local income tax withheld on top of non-resident WHT (지방세법 103-52) not modelled"] else [])

#guard cit.citTax { profit := 1000000000 } == 170000000
#guard cit.citTax { profit := 1000000000 } == 170000000
#guard (localIncome { profit := 1000000000 }).due == 17000000
#guard wht.amount { kind := .dividend, amount := 1000 } == 200
#guard wht.amount { kind := .royalty, amount := 1000 } == 200
#guard wht.amount { kind := .services, amount := 1000 } == 200
#guard wht.amount { kind := .interest, amount := 1000 } == 200
#guard isBondPayment (Lean.Json.mkObj [("assetKind", Lean.Json.str "bond")]) == true
#guard isBondPayment (Lean.Json.mkObj [("assetKind", Lean.Json.str "governmentSecurity")]) == true
#guard isBondPayment (Lean.Json.mkObj []) == false

end KrGlobal.Corporate
