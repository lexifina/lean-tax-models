import DoGlobal.Capital
import TaxKernel.Global2

/-! # Dominican Republic 2026: capital income and gains of households (1100) (builder B4)

Reviewer R3 rows do pit, 0, 1 and their correction (RESEARCH_ERRATA 2026-11-23; Ley 30-26, promulgated 18.6.2026, copy
`y2026/research/src/do/r3/ley30-26.pdf`, text `l3026.txt`):
* The art. 296 scale is unchanged for fiscal 2026 (DGII "Escala retención asalariados 2026" = 2025 amounts; Ley 30-26
  art. 10 replaces it from fiscal 2027 only), so the 2026 PIT is the 1.x model (`pit := .same`) and the stacked families
  price on it: the 2025 stacked family (interest, dividends, rent, listed-share gains) is the 2026 family.
* Ley 30-26 art. 14 adds art. 296-1: gains of individuals on real estate 10 %, pago único y definitivo (Párrafo II:
  the habitual dwelling exempt when the price is reinvested in a new one within 6 months; reinvestment is not in the
  input: taxed, listed). Art. 16 replaces art. 299 m): gains on the habitual dwelling of individuals over 65 exempt
  (the former m), RD$500,000 of the casa habitación gain, is gone). Read on age 65 or more (mayores de sesenta y cinco
  años, in completed years).
* Ley 30-26 art. 17 replaces art. 309 párrafo a): rent paid by a withholding agent to individuals 15 %, final. The
  payer is not in the input: rent stays on the scale, listed.
* In force (art. 62) on promulgation and publication: 18.6.2026 taken (Gaceta date not read). A line whose event date
  is before it gets the 2025 rules (unchanged scale); from it, real estate leaves the scale for art. 296-1.
-/

namespace DoGlobal.Y2026.Capital
open TaxKernel TaxKernel.Global AmerCommon DoGlobal DoGlobal.Capital

/-- Ley 30-26 art. 62: in force on promulgation (18.6.2026) and publication (Gaceta date not read). -/
def ley3026 : Dated Bool := versions [((TaxKernel.Global.CalDay.ymd 2026 1 1), false), ((TaxKernel.Global.CalDay.ymd 2026 6 18), true)]

def after3026 (g : CanonGlobal) : Bool := (ley3026.at (eventDate g)).getD false

def evScale : String := "2026: art. 296 scale unchanged for fiscal 2026 (DGII escala 2026 = 2025 amounts; Ley 30-26 art. 10 replaces it from fiscal 2027), reviewer R3 do pit, A"

/-- Entry 0: the 2025 stacked family on the 1.x model, which is the 2026 PIT (`pit := .same`). -/
def capF26 : Family :=
  { capF with run := fun a g p => (capF.run a g p).map fun ch => { ch with statute := ch.statute ++ "; " ++ evScale } }

/-- From Ley 30-26: gains other than real estate stay at the art. 296 scale (art. 289 gain, cost indexed). -/
def doCgOther : StackRule :=
  { doCg with
    statute := "Código Tributario (Ley 11-92) Título II art. 283, art. 289 (gain = price less cost adjusted by inflation, art. 327); rates: art. 296 scale (unchanged for fiscal 2026); real estate of individuals: art. 296-1 (Ley 30-26 art. 14), not in this scale",
    gainKinds := [.listedShares, .unlistedShares, .bonds, .business, .vehicle, .other],
    gainRule := { indexCost := true } }

def cgAfter : Family := stackRuleFamily base.pit base.route [doCgOther] cgF.name

def over65 (g : CanonGlobal) (d : Disposal) : Bool := decide (65 ≤ (g.household.adults.getD d.person default).age)

def reStatute : String := "Código Tributario art. 296-1 (Ley 30-26 art. 14): ganancias de capital en la enajenación de bienes inmuebles de personas físicas a tasa de diez por ciento (10%) como pago único y definitivo; gain per art. 289 (cost indexed, indexBp); art. 299 m) (Ley 30-26 art. 16): habitual dwelling of individuals over 65 exempt; from 18.6.2026 (Ley 30-26 art. 62, promulgation; Gaceta date not read)"

/-- Art. 296-1: 10 % of each real-estate gain (a loss: 0), the over-65 habitual dwelling exempt. -/
def reCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.disposals.zipIdx.filter fun (d, _) => d.kind.isRealEstate).map fun (d, i) =>
    charge .pit "ISR: ganancia de capital inmobiliaria (CT art. 296-1, 10 %)" (({ indexCost := true } : GainRule).taxable d.indexBp BP d)
      (fun x => if d.mainHome && over65 g d then 0 else pos x) (fun x => divR .down (1000 * x) BP)
      (event := s!"disposal {i + 1}") (onDisposal := true) (statute := reStatute)

/-- Entry 1: before 18.6.2026 the 2025 family (same scale); from it, art. 296-1 for real estate and the scale for the rest. -/
def cgF26 : Family :=
  { cgF with run := fun a g p =>
      if after3026 g then cgAfter.run a g p ++ reCharges g
      else (cgF.run a g p).map fun ch => { ch with statute := ch.statute ++ "; " ++ evScale ++ "; before Ley 30-26 (18.6.2026): art. 299 m) RD$500,000 as in 2025" } }

/-- The 2026 notes: the 2025 ones before Ley 30-26; from it, the scale's notes for other gains and art. 296-1's. -/
def unsupported26 (args : List String) (g : CanonGlobal) : List String :=
  (if !after3026 g then DoGlobal.Capital.unsupported args g else
   (if g.entity == .company then [] else
    stackUnknown base.pit base.route [doCgOther] [] g
    ++ when (g.disposals.any fun d => d.kind == .home && d.mainHome && !over65 g d) "vivienda habitual: exempt when the whole price is reinvested in a new habitual dwelling within 6 months (CT art. 296-1 Párrafo II, III): reinvestment not in the input, the gain is charged at 10 %"
    ++ when (g.disposals.any fun d => d.kind != .deposits && d.kind != .pensionFund && !d.kind.isRealEstate) "ganancias de capital: losses offset within the year only (art. 289 i carry-forward not modelled); inflation factor only via indexBp"
    ++ when (g.disposals.any fun d => d.kind == .deposits || d.kind == .pensionFund) "deposits and pension-fund rights: not a capital-gain disposal here (grade C)")
   ++ when (g.entity != .company && g.incomes.any fun i => (!i.foreign && (i.kind == .wages || i.kind == .pension)) || (i.foreign && i.kind != .interest && i.kind != .dividend)) "additional income items (wages/pension records, or foreign-source non-investment items; Ley 30-26 art. 12 taxes foreign technical assistance from 18.6.2026, not told apart from other foreign services): not taxed here")
  ++ when (g.entity != .company && (g.household.rentalIncome ≠ 0 || g.incomes.any fun i => i.kind == .rent)) "rent paid by a withholding agent (CT art. 309 párrafo a) as replaced by Ley 30-26 art. 17, from 18.6.2026): 15 % final; the payer is not in the input: rent taxed at the art. 296 scale"

def gx (d : Disposal) (date : String) (age : Nat := 40) : CanonGlobal :=
  { id := "gx", year := 2026, household := { id := "gx", year := 2026, adults := [{ age := age }] }, disposals := [d],
    raw := Lean.Json.mkObj [("date", Lean.Json.str date)] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard capF26.name == capF.name && cgF26.name == cgF.name
#guard [after3026 (gx default "2026-06-17"), after3026 (gx default "2026-06-18"), after3026 (gx default "2025-12-31")] == [false, true, false]
-- real estate, gain 1,000,000: 10 % = 100,000 from 18.6.2026; before it the scale (2025 guard: 112,995)
#guard ((cgF26.run [] (gx { kind := .realEstate, proceeds := 2000000, cost := 1000000 } "2026-07-01") []).map (·.due)) == [100000]
#guard ((cgF26.run [] (gx { kind := .realEstate, proceeds := 2000000, cost := 1000000 } "2026-06-17") []).map (·.due)) == [112995]
#guard ((cgF.run [] (gx { kind := .realEstate, proceeds := 2000000, cost := 1000000 } "2025-07-01") []).map (·.due)) == [112995]
-- cost indexed x 1.5: gain 500,000 -> 50,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((cgF26.run [] (gx { kind := .land, proceeds := 2000000, cost := 1000000, indexBp := 15000 } "2026-07-01") []).map (·.due)) == [50000]
-- habitual dwelling: the RD$500,000 exemption is gone (100,000; before: 12,567); over 65: exempt (age 64 taxed)
#guard ((cgF26.run [] (gx { kind := .home, proceeds := 2000000, cost := 1000000, mainHome := true } "2026-07-01") []).map (·.due)) == [100000]
#guard ((cgF26.run [] (gx { kind := .home, proceeds := 2000000, cost := 1000000, mainHome := true } "2026-06-01") []).map (·.due)) == [12567]
#guard ((cgF26.run [] (gx { kind := .home, proceeds := 2000000, cost := 1000000, mainHome := true } "2026-07-01" 65) []).map (·.due)) == [0]
#guard ((cgF26.run [] (gx { kind := .home, proceeds := 2000000, cost := 1000000, mainHome := true } "2026-07-01" 64) []).map (·.due)) == [100000]
-- a loss: 0; unlisted shares stay at the scale (112,995 as in 2025)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((cgF26.run [] (gx { kind := .realEstate, proceeds := 1000000, cost := 2000000 } "2026-07-01") []).map (·.due)) == [0]
#guard ((cgF26.run [] (gx { kind := .unlistedShares, proceeds := 2000000, cost := 1000000 } "2026-07-01") []).map (·.due)) == [112995]
#guard (capF26.run [] { id := "g", household := { id := "g" } } []).length == 0

end DoGlobal.Y2026.Capital
