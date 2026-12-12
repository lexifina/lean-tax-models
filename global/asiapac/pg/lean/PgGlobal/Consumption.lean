import PgGlobal.Pit
import PgGlobal.EssentialGoods
import TaxKernel.WellFormed

/-!
# Papua New Guinea 2025: goods and services tax (5111); excise not modelled

Source: Goods and Services Tax Act 2003 (No. 38 of 2003), certified text as amended by No. 20 of 2004 and No. 13 of 2005
(PacLII consolidation, an archived copy 20250103080229 of `paclii.org/pg/legis/consol_act/gasta2003226.pdf`;
`pg/law/pg_gst2003.pdf`, sha256 in `SHA256SUMS`).
* **s. 8**: "a tax, to be known as Goods and Services Tax, shall be charged … at the rate of 10% on the supply (but not
  including an exempt supply) in Papua New Guinea of goods and services, by a registered person".
* **s. 25 (1)** financial services exempt; **(4)** "medical and related services by a hospital, a registered medical
  practitioner … is exempt"; **(5)** educational services by an educational institution, including text books;
  **(7) (a)** "public road transport to passengers by a registered Public Motor Vehicle (PMV) or Taxi"; **(7) (b)** the
  retail supply of newspapers.
* **s. 21 (1) (a)** medical supplies supplied by or on behalf of a hospital, doctor, … pharmacist: zero-rated.
* **s. 43 (1) (a)**: liability to register where taxable supplies over 12 months exceed an amount printed "K1000,000.00"
  (sic) "or such larger amounts as may … be prescribed": the figure is ambiguous in the certified text and no threshold
  is applied (flagged for company entities).
* **s. 24 (1)** "financial services" (exempt under s. 25 (1)) include **(i)** life insurance; other insurance is taxable.
  Letting of dwellings is not in s. 24 or s. 25: residential rent is standard-rated.
Section 25(8): the 2025 Budget Act s.2 identifies the goods; the 2026 Budget Act s.2 extends the last day to
31 December 2026. The PG country overlay applies the dated rate only to identified goods.
-/

namespace PgGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Goods and Services Tax", standard := 1000,
    classOf := fun gd => match gd with
      | .financial | .health | .education | .books | .transport | .newspapers => .exempt
      | .medicines => .zero
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

/-- PG-1 (readings.json, a reviewer 2026-12-11): s. 43 (1) (a) prints the registration threshold "K1000,000.00" (sic).
Readings: `unapplied` (the model's default: no threshold, as before), `k100k` (a misplaced digit: K100,000),
`k1m` (a misplaced separator: K1,000,000). No prescribed larger amount or official reading was found in the saved
texts: the reading stays explicit. `vatAt r` is the GST record under reading `r` (`vatAt = vat`). -/
inductive S43Reading where
  | unapplied
  | k100k
  | k1m
  deriving Repr, DecidableEq, Inhabited

def s43Threshold : S43Reading → Option Int
  | .unapplied => none
  | .k100k => some 100000
  | .k1m => some 1000000

def vatAt (r : S43Reading := .unapplied) : Vat :=
  match s43Threshold r with
  | some t => { vat with threshold := t }
  | none => vat

/-- s. 43 (1) (a): liable to register when taxable supplies over 12 months exceed the threshold (always, unapplied). -/
def s43Liable (r : S43Reading) (supplies : Int) : Bool :=
  match s43Threshold r with
  | some t => decide (t < supplies)
  | none => true

-- provenance: property (the default reading is the model's record)
theorem vatAt_default : vatAt = vat := rfl
-- provenance: property (the two printed-figure readings differ exactly on supplies in (K100,000; K1,000,000])
theorem s43_readings (x : Int) : s43Liable .k100k x = s43Liable .k1m x ∨ (100000 < x ∧ x ≤ 1000000) := by
  unfold s43Liable s43Threshold
  rcases Int.lt_or_le 100000 x with h1 | h1 <;> rcases Int.lt_or_le 1000000 x with h2 | h2
  all_goals first | (left; simp only [decide_eq_decide]; omega) | (right; omega)
-- provenance: property (a witness: K500,000 of supplies)
theorem s43_witness : s43Liable .k100k 500000 = true ∧ s43Liable .k1m 500000 = false ∧ (vatAt .k100k).threshold = 100000 := by decide

def vatStatute : String := "Goods and Services Tax Act 2003 s. 8 (10 %), s. 21 (1) (a), s. 25 (1), (4), (5), (7)"

def families : List Family :=
  [{ name := "5111 Goods and Services Tax", covers := [.vat],
     run := fun _ g _ =>
       (if g.consumption.isEmpty then [] else [EssentialGoods.basket vat g vatStatute])
       ++ (if g.entity == .company && !g.company.sales.isEmpty then [EssentialGoods.supplies vat g vatStatute] else []) }]

def absent : List Absent :=
  []

def notes : List String := ["PG 5111: GST Act 2003 s. 8 (10 %), ss. 21, 25 (PacLII certified text as amended to 2005)"]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .insurance) then ["life insurance is exempt (GST Act 2003 s. 24 (1) (i), s. 25 (1)); insurance is modelled as taxable (non-life)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .books || s.good == .newspapers || s.good == .transport || s.good == .health || s.good == .education) then ["exemptions of s. 25 (5) and (7) apply only to supplies by the listed suppliers (educational institutions, PMVs and taxis, newspaper vendors); applied to the whole class"] else [])
  ++ EssentialGoods.notes g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 1100 } == 100
#guard vat.embedded { good := .education, amount := 1100 } == 0
#guard vat.embedded { good := .medicines, amount := 1100 } == 0

end PgGlobal.Consumption
