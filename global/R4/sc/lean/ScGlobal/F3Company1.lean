import TaxKernel.Global2

/-!
# SC 1: Tourism Marketing Tax (6000), generated (2026-11-23)

Kind `flat_on_base`, input `company`.
2025: The tax this residual entry holds is the Tourism Marketing Tax (Tourism Marketing Tax Act, in force January 2013): Seychelles Revenue Commission official Tax System page, identical, archived copy near 1.8.2025 and in the page as modified 6.1.2026: 0.5 % of turnover for businesses with annual turnover of SCR 1 million and above in the listed activities (hotels and other accommodation, cafes and restaurants, air and ferry transport, yacht charter, car hire, dive and water sports, travel and tour operators and guides, equestrian, banks, insurers other than brokers, telecommunication providers, class 1 building contractors, casinos), filed monthly on the BAS. The corporate social responsibility tax named in the 2025 entry title was repealed on 20.4.2021 (same page): nil in both years (errata). (official guide).
2026: The tax this residual entry holds is the Tourism Marketing Tax (Tourism Marketing Tax Act, in force January 2013): Seychelles Revenue Commission official Tax System page, identical, archived copy near 1.8.2025 and in the page as modified 6.1.2026: 0.5 % of turnover for businesses with annual turnover of SCR 1 million and above in the listed activities (hotels and other accommodation, cafes and restaurants, air and ferry transport, yacht charter, car hire, dive and water sports, travel and tour operators and guides, equestrian, banks, insurers other than brokers, telecommunication providers, class 1 building contractors, casinos), filed monthly on the BAS. The corporate social responsibility tax named in the 2025 entry title was repealed on 20.4.2021 (same page): nil in both years (errata). (official guide).
Parameters:
* tourism marketing tax rate (on turnover of listed businesses): 0.5 (2025) -> 0.5 (2026); Tourism Marketing Tax Act (Seychelles), as applied by SRC

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace ScGlobal.F3Company1
open TaxKernel TaxKernel.Global

def name : String := "6000 Tourism Marketing Tax (F3)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

structure CLevy where
  name : String
  oecd : Oecd
  base : Nat
  rate : PropRate
  flags : List String := []
  notFlags : List String := []
  minTurnover : Int := -1
  sectors : List String := []
  statute : String := ""

def baseOf (l : CLevy) (co : Company) : Int :=
  if l.base == 0 then pos (co.profit + co.addBacks - co.exemptIncome) else if l.base == 1 then co.turnover else co.payroll

/-- `some true`: the levy applies; `some false`: not; `none`: the sector decides and `company.sector` is not given. -/
def holds (l : CLevy) (g : CanonGlobal) : Option Bool :=
  if !(l.flags.all g.company.flags.contains) || l.notFlags.any g.company.flags.contains || (0 ≤ l.minTurnover && g.company.turnover < l.minTurnover) then some false
  else if l.sectors.isEmpty then some true
  else match companySectors g with
    | none => none
    | some ss => some (ss.any l.sectors.contains)

def levies25 : List CLevy :=
  [{ name := "Tourism Marketing Tax (0.5 % of turnover)", oecd := .other, base := 1, rate := { bands := [{ rateNum := 1 }], rateDen := 200 }, sectors := ["tourism", "restaurant", "airTransport", "shipping", "yachtCharter", "carHire", "diving", "travelAgent", "equestrian", "bank", "insurer", "telecom", "construction", "casino"], minTurnover := 1000000, statute := "Tourism Marketing Tax Act (Seychelles), as applied by SRC: 0.5 % of turnover of listed businesses with annual turnover of SCR 1 million and above" }]

def levies26 : List CLevy :=
  [{ name := "Tourism Marketing Tax (0.5 % of turnover)", oecd := .other, base := 1, rate := { bands := [{ rateNum := 1 }], rateDen := 200 }, sectors := ["tourism", "restaurant", "airTransport", "shipping", "yachtCharter", "carHire", "diving", "travelAgent", "equestrian", "bank", "insurer", "telecom", "construction", "casino"], minTurnover := 1000000, statute := "Tourism Marketing Tax Act (Seychelles), as applied by SRC: 0.5 % of turnover of listed businesses with annual turnover of SCR 1 million and above" }]

def wht25 : Wht := { name := "", rules := [] }
def wht26 : Wht := { name := "", rules := [] }

def leviesOf (ls : List CLevy) (g : CanonGlobal) : List Charge :=
  if g.entity != .company then [] else
  ls.filterMap fun l =>
    if holds l g == some true && 0 < baseOf l g.company then
      some (charge l.oecd l.name (baseOf l g.company) (fun _ => baseOf l g.company) (fun v => l.rate.due v) (event := "year") (statute := l.statute))
    else none

/-- Withholding only for the payments a rule takes; the others are left to the kernel's unread-payment listing (incomplete). -/
def whtOf (w : Wht) (g : CanonGlobal) : List Charge :=
  if g.entity != .company then [] else
  (g.company.paymentsAbroad.zipIdx.filter fun (p, _) => (w.ruleFor p).isSome).map fun (p, i) => w.chargeOf p i

def charges (ls : List CLevy) (w : Wht) (g : CanonGlobal) : List Charge := leviesOf ls g ++ whtOf w g

/-- A sector test that cannot be decided, and a turnover test without turnover, are listed, never charged 0. -/
def notesOf (ls : List CLevy) (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  ls.flatMap fun l =>
    (if holds l g == none then [l.oecd.code ++ " " ++ l.name ++ ": the sector decides the levy and \"company.sector\" is not given (not computed, incomplete)"] else [])
    ++ (if 0 ≤ l.minTurnover && g.company.turnover == 0 && 0 < baseOf l g.company then [l.oecd.code ++ " " ++ l.name ++ ": a turnover test applies and turnover is not given (not charged, incomplete)"] else [])
    ++ (if l.base == 0 && 0 < g.company.lossesForward then [l.oecd.code ++ " " ++ l.name ++ ": losses brought forward are not applied to the base (not modelled)"] else [])

def family25 : Family := { name := name, covers := [.other], run := fun _ g _ => charges levies25 wht25 g }
def family26 : Family := { name := name, covers := [.other], run := fun _ g _ => charges levies26 wht26 g }
def notes25 (g : CanonGlobal) : List String := notesOf levies25 g
def notes26 (g : CanonGlobal) : List String := notesOf levies26 g

#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"profit\":1000000,\"turnover\":5000000,\"payroll\":400000,\"sector\":\"tourism\"}}") == [25000]
#guard (notes25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{\"profit\":1000000,\"turnover\":5000000,\"flags\":[]}}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{}}") == []
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":1000000,\"turnover\":5000000,\"payroll\":400000,\"sector\":\"tourism\"}}") == [25000]
#guard (notes26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":1000000,\"turnover\":5000000,\"flags\":[]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{}}") == []
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":100000}]}}") == []

end ScGlobal.F3Company1
