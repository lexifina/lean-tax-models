import CaGlobal.Model
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Canada 2026: Toronto MLTT (4400) and Toronto property tax (4100), builder B14

* **MLTT** (research ca 20, reviewer H6, B): City of Toronto MLTT rates page (an archived copy 8.11.2026): Council passed graduated
  rates on 17.12.2025 for one or two single-family residences, in force 1.4.2026: over $3 m 4.40 % (2025: 3.5 %),
  over $4 m 5.45 % (4.5), over $5 m 6.50 % (5.5), over $10 m 7.55 % (6.5), over $20 m 8.60 % (7.5). The bands to
  $3 m (0.5/1/1.5/2/2.5 %) and the other-land schedule (§ 760-9.2 B) are unchanged; the ch. 760 by-law text and the
  first-time purchaser rebate ($4,475) were not re-read. A purchase is dated by the line's event date
  (`Family.dated`): before 1.4.2026 the 2025 bands.
* **Property tax** (research ca 21, reviewer H6, B): City of Toronto property tax rate table (an archived copy 12.8.2026): 2026
  residential City 0.605295 % (2025: 0.592653 %), City Building Fund 0.009016 % (0.008434 %), education 0.153000 %
  (unchanged); total 0.767311 % (0.754087 %) of the assessed value.
-/

namespace CaGlobal.Y2026.Transfers
open TaxKernel TaxKernel.Global AmerCommon CaGlobal CaGlobal.Transfers

/-- § 760-9.2 A from 1.4.2026 (one or two single-family residences) -/
def mlttRes26 : TransferDuty :=
  { mlttRes with
    sched := Schedule.ofList [(0, 50), (55000, 100), (250000, 150), (400000, 200), (2000000, 250), (3000000, 440),
      (4000000, 545), (5000000, 650), (10000000, 755), (20000000, 860)] }

-- provenance: property (well-formedness of the parameter record)
theorem mlttRes26_valid : TaxKernel.Global.TransferDuty.wf mlttRes26 = true := by decide

def mltt26 (p : Purchase) : Int :=
  let t := mlttRes26.amount p + mlttOther.amount p
  mlttMinimum (t - (if p.firstHome && !p.nonResident && p.kind == .home then min 4475 t else 0))

def mlttF26 : Family :=
  { name := "4400 Toronto Municipal Land Transfer Tax", id := some CaGlobal.FamilyIds.fam4400TorontoMunicipalLandTransferTax, covers := [.transactions],
    run := fun _ g _ => (g.purchases.zipIdx.filter fun (p, _) => p.kind.isRealEstate && torontoLocation p.region).map fun (p, i) =>
      charge .transactions "Municipal Land Transfer Tax (Toronto)" p.price id (fun _ => mltt26 (firstHomeFacts g i "caTorontoFullFirstHomeRebate" p)) (event := s!"purchase {i + 1}")
        (level := .local) (statute := "Toronto Municipal Code ch. 760 § 760-9.2 A as amended by Council 17.12.2025, from 1.4.2026: single-family residences over $3 m 4.40 %, $4 m 5.45 %, $5 m 6.50 %, $10 m 7.55 %, $20 m 8.60 %; lower bands and § 760-9.2 B unchanged (City MLTT page, an archived copy 8.11.2026; research ca 20, reviewer H6, B; builder B14); first-time purchaser rebate max $4,475 (not re-read)") }

/-- before 1.4.2026: the 2025 family, citing the amendment's start -/
def mlttEarly26 : Family :=
  { mlttF with
    run := fun a g p => (mlttF.run a g p).map fun ch =>
      { ch with statute := ch.statute ++ "; 2026: the bands of § 760-9.2 A as amended 17.12.2025 apply from 1.4.2026 only (research ca 20, reviewer H6, B; builder B14)" } }

def mlttVersions : Dated Family := versions [((TaxKernel.Global.CalDay.ymd 2026 1 1), mlttEarly26), ((TaxKernel.Global.CalDay.ymd 2026 4 1), mlttF26)]

def mlttDated : Family :=
  let base := (Family.dated "4400 Toronto Municipal Land Transfer Tax" [.transactions] mlttVersions).withFamilyId CaGlobal.FamilyIds.fam4400TorontoMunicipalLandTransferTax
  { base with run := fun args g prev =>
      let raw := (TaxKernel.K.«purchases».arr g.raw).toList
      if !(raw.any mlttConveyanceDeclared) then
        base.run args g prev
      else
        (g.purchases.zipIdx.filter fun (p, _) => p.kind.isRealEstate && torontoLocation p.region).flatMap fun (p, i) =>
          match mlttConveyanceDate? g i with
          | none => []
          | some date =>
            match mlttVersions.at date with
            | none => []
            | some f =>
              let j := raw.getD i Lean.Json.null
              let single : CanonGlobal := { g with purchases := [p], raw := (g.raw.setObjVal! TaxKernel.K.«purchases».name (Lean.Json.arr #[j])) }
              (f.run args single prev).map fun ch => { ch with event := s!"purchase {i + 1}" } }

def mlttFamilies : List Family := [mlttDated]

/-- 2026 residential rates, per 100,000,000 of assessed value: City 0.605295 % + City Building Fund 0.009016 % -/
def cityTax26 (v : Int) : Int := divR .down (pos v * 614311) 100000000

def propF26 : Family :=
  { name := "4100 Toronto property tax (residential)", covers := [.propertyRecurrent],
    run := fun _ g _ => (g.assets.zipIdx.filter fun (a, _) => a.kind.isRealEstate && torontoLocation a.region).flatMap fun (a, i) =>
      [charge .propertyRecurrent "Property tax, municipal (Toronto)" a.statutoryValue id cityTax26 (event := s!"asset {i + 1}") (level := .local)
         (statute := "City of Toronto 2026 residential rate 0.605295 % + City Building Fund 0.009016 % (toronto.ca rate table, an archived copy 12.8.2026; research ca 21, reviewer H6, B; builder B14)"),
       charge .propertyRecurrent "Property tax, education (Ontario)" a.statutoryValue id eduTax (event := s!"asset {i + 1}") (level := .state)
         (statute := "Ontario 2026 residential education rate 0.153 %, unchanged (toronto.ca rate table, an archived copy 12.8.2026; research ca 21, reviewer H6, B; builder B14)")] }

def propFamilies : List Family := [propF26]

/-- the 2025 notes of these families, with the property-tax year moved to 2026 -/
def unsupported26 (g : CanonGlobal) : List String :=
  (CaGlobal.Transfers.unsupported [] g).map fun s => s.replace "at the 2025 residential rates" "at the 2026 residential rates"

-- $25 m home: 2026 bands from 1.4.2026 against the 2025 bands
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard mltt26 { kind := .home, price := 25000000 } == 275 + 1950 + 2250 + 32000 + 25000 + 44000 + 54500 + 325000 + 755000 + 430000
#guard mltt { kind := .home, price := 25000000 } == 275 + 1950 + 2250 + 32000 + 25000 + 35000 + 45000 + 275000 + 650000 + 375000
-- at and below $3 m nothing changed (the 2025 guards)
#guard mltt26 { kind := .home, price := 3000000 } == mltt { kind := .home, price := 3000000 }
#guard mltt26 { kind := .home, price := 1000000, firstHome := true } == 275 + 1950 + 2250 + 12000 - 4475
#guard mltt26 { kind := .home, price := 3000100 } == 275 + 1950 + 2250 + 32000 + 25000 + 4
#guard mltt { kind := .home, price := 3000100 } == 275 + 1950 + 2250 + 32000 + 25000 + 3
-- other land: § 760-9.2 B unchanged
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard mltt26 { kind := .realEstate, price := 25000000 } == mltt { kind := .realEstate, price := 25000000 }
-- the version by date
#guard mlttVersions.wellFormed
-- property tax on $1,000,000: 6 143 + 1 530 = 7 673 (2025: 6 010 + 1 530 = 7 540)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cityTax26 1000000 + eduTax 1000000 == 7673
#guard cityTax 1000000 + eduTax 1000000 == 7540
#guard mlttFamilies.length == 1 && propFamilies.length == 1

end CaGlobal.Y2026.Transfers
