import BeGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# BE 2025: Property family not reached (grade C)

* 4400 Real-estate transfer and stamp duties (Code des droits d'enregistrement (Région de Bruxelles-Capitale, 12,5 %)): tried not read in the P5 pass; would unlock: the act's 2025 rate articles (and the reference region's rate where regional)
* 4100 Recurrent property tax (précompte immobilier (Bruxelles)): tried not read in the P5 pass; would unlock: the act and the reference municipality's 2025 rate (registry choice)


## 4400 Droits d'enregistrement (Région de Bruxelles-Capitale) (pass 6)
Source: PwC Worldwide Tax Summaries, Belgium, Corporate - Other taxes, accessed 2025-05-26 (an archived copy; `law/pwc_corpother_wb2025.txt`).
* droits d'enregistrement: Brussels / Wallonia 12,5 %, Flanders 12 %; base max(price, market value); real estate outside VAT; family home Flanders 2 %, Wallonia 3 % (from 1.1.2025)
-/

namespace BeGlobal.Property
open TaxKernel TaxKernel.Global

/-- Code des droits d'enregistrement (Bruxelles) art. 44 (12,5 %): other real estate and land -/
def p6enr : TransferDuty := { name := "Droits d'enregistrement (Région de Bruxelles-Capitale)", sched := Schedule.flat 1250, kinds := [.realEstate, .land] }

-- provenance: property (well-formedness of the parameter record)
theorem p6enr_valid : TaxKernel.Global.TransferDuty.wf p6enr = true := by decide

/-- A dwelling: art. 44 (12,5 %) with the art. 46bis abatement: a natural person buying a dwelling for at most EUR 600,000,
owning no other dwelling in full and settling there within 3 years, pays nothing on the first EUR 200,000
(be.brussels, Abattement sur les droits de vente; read on purchases[].firstHome). -/
def p6enrH : TransferDuty := { name := "Droits d'enregistrement (Région de Bruxelles-Capitale)", sched := Schedule.flat 1250, kinds := [.home], firstHomeCap := 600000, firstHomeSched := Schedule.ofList [(0, 0), (200000, 1250)] }

-- provenance: property (well-formedness of the parameter record)
theorem p6enrH_valid : TaxKernel.Global.TransferDuty.wf p6enrH = true := by decide

/-- Précompte immobilier, Région de Bruxelles-Capitale (CIR 92 arts. 251, 255, 518; Bruxelles Fiscalité): the non-indexed
revenu cadastral x the index (2,3 for 2026, 2,2446 for 2025) x 1,25 % x (100 + 989 agglomeration centimes + the
Ville de Bruxelles centimes, 3 457 for 2026 and 2 950 for 2025) / 100, in euros, rounded down. -/
def pri (year : Nat) (rc : Int) : Int :=
  if year ≥ 2026 then divR .down (rc * 23 * 125 * (100 + 989 + 3457)) 10000000
  else divR .down (rc * 22446 * 125 * (100 + 989 + 2950)) 10000000000

/-- Prime Be.Home: EUR 164 for 2026 to the owner domiciled in the dwelling (be.brussels). -/
def beHome (year : Nat) : Int := if year ≥ 2026 then 164 else 0

def precompteF : Family :=
  { name := "4100 Précompte immobilier (Bruxelles)", covers := [.propertyRecurrent],
    run := fun _ g _ => if !(TaxKernel.K.«region».str g.raw == "" || TaxKernel.K.«region».str g.raw == "Brussels") then [] else
      (g.assets.zipIdx.filter fun (a, _) => (a.kind == .home || a.kind == .realEstate) && 0 ≤ a.assessed).map fun (a, i) =>
      charge .propertyRecurrent "Précompte immobilier (Ville de Bruxelles)" a.assessed id
        (fun rc => max 0 (pri g.year rc - (if a.kind == .home then beHome g.year else 0))) (event := s!"asset {i + 1}") (level := .local)
        (statute := "CIR 92 arts. 251, 255, 518; Bruxelles Fiscalité: revenu cadastral x index 2,3 (2026) x 1,25 % x (100 + 989 agglomeration + 3 457 Ville de Bruxelles centimes) / 100, less the prime Be.Home EUR 164 on the domiciled owner's home; revenu cadastral from assets[].assessed") }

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
  let j := (TaxKernel.K.«purchases».arr g.raw).getD i Lean.Json.null
  let d := TaxKernel.K.«date».str j
  let k := TaxKernel.K.«beTobSecurityClass».str j "ordinaryShare"
  p.kind == .listedShares && !p.nonResident && 0 <= p.price &&
    (d == "" || (dateKey? d).isSome && dateYear? d == some g.year) &&
    k == "ordinaryShare" && !TaxKernel.K.«beTobSubscription».bool j &&
    !TaxKernel.K.«beTobExemption126_1».bool j && !TaxKernel.K.«beTobExemption126_1».bool g.raw &&
    !TaxKernel.K.«beTobWithoutProfessionalIntermediary».bool j &&
    !TaxKernel.K.«beTobWithoutProfessionalIntermediary».bool g.raw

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
       p6enrH.charges g.purchases "Code des droits d'enregistrement (Bruxelles) art. 44 (12,5 %); art. 46bis abatement: nothing on the first EUR 200,000 of a first dwelling bought for at most EUR 600,000"
       ++ p6enr.charges g.purchases "Code des droits d'enregistrement (Bruxelles) art. 44 (12,5 %)" ++ tobCharges g },
   precompteF]

def absent : List Absent :=
  []

def notes : List String := ["BE 4400 Droits d'enregistrement (Région de Bruxelles-Capitale): PwC WWTS Corporate - Other taxes, 2025-05-26 (an archived copy) (grade B)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if (TaxKernel.K.«region».str g.raw == "" || TaxKernel.K.«region».str g.raw == "Brussels") && g.assets.any (fun a => (a.kind == .home || a.kind == .realEstate) && a.assessed < 0) then ["4100 précompte immobilier: give the non-indexed revenu cadastral as assets[].assessed (the market value is not the base); Ville de Bruxelles rates; reductions for a modest home, children and disability not applied"] else [])
  ++ (if g.assets.any (·.kind == .land) then ["4100 précompte immobilier on unbuilt land not modelled"] else [])
  ++ (if !g.purchases.isEmpty then ["4400 Brussels taken as the reference region; the art. 46bis abatement on a firstHome dwelling up to EUR 600,000 (the 3-year residence condition taken as met; the energy-renovation increase not modelled); Flemish/Walloon rates not modelled; base = higher of price and market value (the price stands in)"] else [])
  ++ (if g.purchases.any (fun p => p.kind == .listedShares || p.kind == .unlistedShares) then
        ["4400 TOB: resident listed-share purchases are treated as ordinary broker transactions, each entry one independently taxable buyer operation, EUR price excluding brokerage; intermediary, security class, grouping and exemptions are assumptions unless supplied; art126/1 explicit exemption/no-professional-intermediary inputs respected; fund/SIR/capitalisation/subscription/unlisted classes not computed; whole-EUR display floor, statutory payment rounding unread"]
      else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p6enrH.amount { kind := .home, price := 200000 } == 25000
#guard p6enrH.amount { kind := .home, price := 2000000 } == 250000
#guard p6enrH.amount { kind := .home, price := 442500, firstHome := true } == 30312
#guard p6enrH.amount { kind := .home, price := 623480, firstHome := true } == 77935
#guard p6enr.amount { kind := .realEstate, price := 200000 } == 25000
#guard pri 2026 652 == 852
#guard p6enr.amount { kind := .vehicle, price := 100000 } == 0

end BeGlobal.Property
