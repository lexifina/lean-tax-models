import UsGlobal.Pit

/-!
# Florida corporate income tax and reemployment assistance contributions on stated amounts (usb3, 30 Nov 2026)

Official text: Fla. Stat. §§ 220.11, 220.14 (flsenate.gov/Laws/Statutes/2025/220.11, /2026/220.11, /2025/220.14,
/2026/220.14, identical in both years); §§ 443.1217(2)(a)2., 443.131(2)(a) (flsenate.gov/Laws/Statutes/2026/...);
Fla. Const. art. VII, § 5(b) (corporate rate and exemption limits). Years 2025 and 2026.

Optional and absent by default: a company line without `flCit` or `flReemployment` gets no charge.

| Key (company record) | Provision |
|---|---|
| `flCit.netIncome`: Florida net income (s. 220.12, after additions, subtractions and apportionment) | § 220.11(1), (2)(a): 5 1/2 percent |
| `flCit.amtNetIncome`: net income determined under s. 220.13(2)(k), when IRC s. 55 applies to the taxpayer | § 220.11(3)-(4): 3.3 percent; the greater of the two |
| `flCit.taxableYearDays` (short year), `flCit.exemptionMembers` (Florida members of a controlled group sharing the exemption equally) | § 220.14(1)-(4): $50,000 exemption, prorated by days to 365, one exemption a group |
| `flReemployment.wages`: [wages of each employee in the calendar year], `rateBp` (experience rate, when the record is chargeable for 8 quarters or more) | § 443.1217(2)(a)2.: first $7,000 per employee; § 443.131(2)(a): initial rate 2.7 percent |
-/
namespace UsGlobal.FloridaTaxes
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []

/-- § 220.14(1)-(2), (4): $50,000, prorated for a short year by days to 365, divided equally among the Florida members
of a controlled group (no apportionment plan stated). -/
def exemption (o : Json) : Int :=
  let days := intField o "taxableYearDays" 365
  let base : Int := if days ≥ 365 || days ≤ 0 then 50000 else divR .halfUp (50000 * days) 365
  let n := intField o "exemptionMembers" 1
  if n ≤ 1 then base else divR .halfUp base n

/-- § 220.11(2)(a): 5 1/2 percent of net income (rate adjustments of s. 220.1105 not stated for 2025-2026 reports). -/
def regularTax (ni ex : Int) : Int := divR .halfUp (pos (ni - ex) * 550) BP

/-- § 220.11(3): 3.3 percent of net income determined under s. 220.13(2)(k). -/
def amtTax (amti ex : Int) : Int := divR .halfUp (pos (amti - ex) * 330) BP

def citCharges (g : CanonGlobal) : List Charge :=
  let c := g.raw.getObjValD "company"
  if g.entity != .company || !has c "flCit" || !(g.year == 2025 || g.year == 2026) then [] else
  let o := c.getObjValD "flCit"
  let ni := intField o "netIncome"
  let ex := exemption o
  let reg := regularTax ni ex
  let alt := if has o "amtNetIncome" then amtTax (intField o "amtNetIncome") ex else 0
  -- § 220.11(4): where s. 55 IRC applies, the greater of the (2) tax and the (3) tax.
  [charge .cit "Florida corporate income tax" ni (fun b => pos (b - ex)) (fun _ => max reg alt) (level := .state)
    (statute := s!"Fla. Stat. §§ 220.11(1), (2)(a) (5 1/2 %), (3) (3.3 % on s. 220.13(2)(k) net income), (4) (greater of the two), 220.14 ($50,000 exemption{if ex != 50000 then s!", here {ex}" else ""}); {g.year}")]

def uiCharges (g : CanonGlobal) : List Charge :=
  let c := g.raw.getObjValD "company"
  if g.entity != .company || !has c "flReemployment" || !(g.year == 2025 || g.year == 2026) then [] else
  let o := c.getObjValD "flReemployment"
  let ws := (arr (o.getObjValD "wages")).map (fun w => match w with | .num n => numToInt n | _ => 0)
  -- § 443.1217(2)(a)2.: remuneration above the first $7,000 paid to an individual in a calendar year is exempt.
  let base := ws.foldl (fun s w => s + min 7000 (pos w)) 0
  -- § 443.131(2)(a): initial rate 2.7 percent while chargeable for fewer than 8 calendar quarters; else the stated rate.
  let r := if has o "rateBp" then intField o "rateBp" else 270
  [charge .sscEmployer "Florida reemployment assistance tax (employer)" (ws.foldl (fun s w => s + pos w) 0)
    (fun _ => base) (fun b => divR .halfUp (b * r) BP) (level := .state) (bearer := .employer)
    (statute := s!"Fla. Stat. §§ 443.1217(2)(a)2. (first $7,000 per employee), 443.131(2)(a) (initial rate 2.7 %), (3) (experience rate stated: {r} bp); {g.year}")]

def family : Family :=
  { name := "1200 Florida corporate income tax and 2200 reemployment assistance tax (stated amounts)",
    covers := [.cit, .sscEmployer],
    run := fun _ g _ => citCharges g ++ uiCharges g }

def families : List Family := [family]

#guard regularTax 200000 50000 == 8250
#guard amtTax 500000 50000 == 14850
#guard regularTax 40000 50000 == 0
#guard exemption (Json.mkObj [("taxableYearDays", toJson (73 : Int))]) == 10000

end UsGlobal.FloridaTaxes
