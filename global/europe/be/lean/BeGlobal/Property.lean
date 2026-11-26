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

/-- Read2026-11-26 by Belgium owner. Federal Belgium, rule years 2025 and 2026: CDTD arts.120-124,126/1.
Official 2025 archive062 (before 2025-07-29), SHA256
7af1feecca181613f7953bc8ad10cbd03540b1bd2b5df8d8f40dc858de1eed78;
https://www.ejustice.just.fgov.be/eli/loi/1927/03/02/1927030201/justel
(current consolidation updated2026-06-01); SPF circular2026/C/42,
18March2026, questions1-12; SHA25664ed43d3ff560b73110cc2391cc06f9c95750b4cc0e2fed77597d79917116800.
The caller flag confirms one separately taxable ordinary-share acquisition,
Belgian habitual residence/territorial nexus, professional intermediary,
no art.126/1 exemption, and EUR consideration excluding brokerage.
Fund/SIR/capitalisation shares and subscriptions are outside this profile.
Missing/false is neutral; listing alone does not establish the qualifications. -/
def tobProfile (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) && g.entity == .household &&
    g.purchases.length == 1 && boolField g.raw "beTobOrdinarySharePurchaseConfirmed" &&
    g.purchases.all (fun p => p.kind == .listedShares && !p.nonResident && 0 <= p.price) &&
    (let d := strField ((arrField g.raw "purchases").getD 0 Lean.Json.null) "date"
     d == "" || (dateKey? d).isSome && dateYear? d == some g.year)

/-- CDTD art.121 §1 al.1 2°: «3,50 pour mille ... tout autre titre»;
art.124: «1 600 euros». In force2025/2026; rate from2018-01-08,
cap from2017-01-01; no annual indexation. Whole-EUR display floor,
statutory payment rounding not read. -/
def tobAmount (price : Int) : Int := min 1600 (pos price * 35 / 10000)

/-- One buyer side (art.122), base excluding brokerage (art.123 1°). -/
def tobCharges (g : CanonGlobal) : List Charge :=
  if !tobProfile g then [] else
    g.purchases.zipIdx.map fun (p, i) =>
      charge .transactions "Taxe sur les opérations de bourse" p.price id tobAmount
        (event := s!"purchase {i + 1}") (level := .central)
        (statute := "CDTD arts120,121§1al1(2),122,123(1),124,126/1,126/2;2025/2026;ordinaryshare buyer35bp cappedEUR1600;residence/intermediary/classification/exemptions/grouping/baseconfirmed;SPF circular2026/C/42(18March2026);https://www.ejustice.just.fgov.be/eli/loi/1927/03/02/1927030201/justel")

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
        if tobProfile g then ["4400 TOB: confirmed ordinary-share buyer profile; whole-EUR display floor retained, payment rounding and settlement not evaluated"]
        else ["4400 Taxe sur les opérations de bourse: not computed (incomplete: ordinary-share acquisition, residence, professional intermediary, no exemptions, per-operation grouping and consideration excluding brokerage require beTobOrdinarySharePurchaseConfirmed; one household listed-share purchase only)"]
      else [])

#guard p6enr.amount { kind := .home, price := 200000 } == 25000
#guard p6enr.amount { kind := .home, price := 2000000 } == 250000
#guard p6enr.amount { kind := .vehicle, price := 100000 } == 0

end BeGlobal.Property
