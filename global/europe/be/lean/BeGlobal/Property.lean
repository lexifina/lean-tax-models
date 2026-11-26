import BeGlobal.Pit

/-!
# BE 2025: Property family not reached (incomplete)

* 4400 Real-estate transfer and stamp duties (Code des droits d'enregistrement (Région de Bruxelles-Capitale, 12,5 %)): tried not read; would unlock: the act's 2025 rate articles (and the reference region's rate where regional)
* 4100 Recurrent property tax (précompte immobilier (Bruxelles)): tried not read; would unlock: the act and the reference municipality's 2025 rate (registry choice)


## 4400 Droits d'enregistrement (Région de Bruxelles-Capitale)
Source: PwC Worldwide Tax Summaries, Belgium, Corporate - Other taxes, accessed 2025-05-26 (archived copy).
* droits d'enregistrement: Brussels / Wallonia 12,5 %, Flanders 12 %; base max(price, market value); real estate outside VAT; family home Flanders 2 %, Wallonia 3 % (from 1.1.2025)
-/

namespace BeGlobal.Property
open TaxKernel TaxKernel.Global

/-- Code des droits d'enregistrement (Bruxelles) art. 44 (12,5 %) -/
def p6enr : TransferDuty := { name := "Droits d'enregistrement (Région de Bruxelles-Capitale)", sched := Schedule.flat 1250, kinds := [.home, .realEstate, .land] }

/-- Federal Belgium,2025/2026: CDTD arts120-124,126/1,126/2. Official2025archive062
SHA7af1feecca181613f7953bc8ad10cbd03540b1bd2b5df8d8f40dc858de1eed78;
current Justel consolidation1June2026; SPF circular2026/C/42,18March2026,
SHA64ed43d3ff560b73110cc2391cc06f9c95750b4cc0e2fed77597d79917116800.
Ordinary resident listed-share purchases are the default contract: each entry is
one independently taxable broker operation, EUR price excluding brokerage.
Art126/1: «les opérations dans lesquelles aucun intermédiaire professionnel
n'intervient ou ne contracte ...» are exempt. Explicit exemptions/non-professional
operations are respected; other security classes/subscriptions are outside this
ordinary-share calculation. Missing intermediary/class/grouping/base facts are
assumptions reported in unsupported, not a new confirmation prerequisite. -/
def tobPurchaseApplies (g : CanonGlobal) (p : Purchase) (i : Nat) : Bool :=
  let j := (arrField g.raw "purchases").getD i Lean.Json.null
  let d := strField j "date"
  let k := strField j "beTobSecurityClass" "ordinaryShare"
  p.kind == .listedShares && !p.nonResident && 0 <= p.price &&
    (d == "" || (dateKey? d).isSome && dateYear? d == some g.year) &&
    k == "ordinaryShare" && !boolField j "beTobSubscription" &&
    !boolField j "beTobExemption126_1" && !boolField g.raw "beTobExemption126_1" &&
    !boolField j "beTobWithoutProfessionalIntermediary" &&
    !boolField g.raw "beTobWithoutProfessionalIntermediary"

def tobProfile (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) && g.entity == .household &&
    g.purchases.zipIdx.any (fun (p, i) => tobPurchaseApplies g p i)

/-- CDTD art.121 §1 al.1 2°: «3,50 pour mille ... tout autre titre»;
art.124: «1 600 euros». In force2025/2026; rate from2018-01-08,
cap from2017-01-01; no annual indexation. Whole-EUR display floor,
statutory payment rounding not read. -/
def tobAmount (price : Int) : Int := min 1600 (pos price * 35 / 10000)

/-- One buyer side (art.122), base excluding brokerage (art.123 1°). -/
def tobCharges (g : CanonGlobal) : List Charge :=
  if !tobProfile g then [] else
    (g.purchases.zipIdx.filter fun (p, i) => tobPurchaseApplies g p i).map fun (p, i) =>
      charge .transactions "Taxe sur les opérations de bourse" p.price id tobAmount
        (event := s!"purchase {i + 1}") (level := .central)
        (statute := "CDTD arts120,121§1al1(2),122,123(1),124,126/1,126/2;2025/2026;ordinary resident-share buyer35bp cappedEUR1600 per operation;SPF circular2026/C/42(18March2026);https://www.ejustice.just.fgov.be/eli/loi/1927/03/02/1927030201/justel;ordinary broker/classification/grouping/base assumptions declared;art126/1no-professional-intermediary exemption retained")

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4400 Droits d'enregistrement (Région de Bruxelles-Capitale)", covers := [.transactions],
     run := fun args g prev =>
       p6enr.charges g.purchases "Code des droits d'enregistrement (Bruxelles) art. 44 (12,5 %)" ++ tobCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["BE 4400 Droits d'enregistrement (Région de Bruxelles-Capitale): PwC WWTS Corporate - Other taxes, 2025-05-26 (archived copy)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if !g.purchases.isEmpty || g.assets.any (·.kind.isRealEstate) then ["4100 Recurrent property tax: not modelled (incomplete: not read)"] else [])
  ++ (if !g.purchases.isEmpty then ["4400 Brussels taken as the reference region; the abattement for a sole home and Flemish/Walloon rates not modelled; base = higher of price and market value (the price stands in)"] else [])
  ++ (if g.purchases.any (fun p => p.kind == .listedShares || p.kind == .unlistedShares) then
        ["4400 TOB: resident listed-share purchases are treated as ordinary broker transactions, each entry one independently taxable buyer operation, EUR price excluding brokerage; intermediary, security class, grouping and exemptions are assumptions unless supplied; art126/1 explicit exemption/no-professional-intermediary inputs respected; fund/SIR/capitalisation/subscription/unlisted classes not computed; whole-EUR display floor, statutory payment rounding unread"]
      else [])

#guard p6enr.amount { kind := .home, price := 200000 } == 25000
#guard p6enr.amount { kind := .home, price := 2000000 } == 250000
#guard p6enr.amount { kind := .vehicle, price := 100000 } == 0

end BeGlobal.Property
