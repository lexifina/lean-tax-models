import NpGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Nepal FY 2082/83: final withholding on investment income and gains (1100)
Source: ITA 2058 (as amended through FA 2082), held copy ird_ita2058_fa2082.pdf
SHA256 8a1ca760b1a0bd02de293edeb31c2ab111c9c1f151841e27164cf55081d4a7b0, read 2026-11-27.
Provision in force for FY 2081/82 (year key 2025) and FY 2082/83 (year key 2026 base):
  s. 88: dividends 5 %, interest (individuals) 6 %, rent 10 % (final);
  s. 95A(2)(ka): listed-share gains, resident natural person:
    held > 365 days → 5 %; held ≤ 365 days → 7.5 %.
  s. 95A(2)(kha): unlisted-entity interest gains, resident natural person → 10 %.
    Operative text: "नेपाल धितोपत्र बोर्डमा सूचीकरण नभएको निकायको वहितको निःसर्गबाट
    प्राप्त लाभको हकमा...बासिन्दा प्राकृतिक व्यक्तिको हकमा लाभ रकमको दश प्रतिशत"
  s. 95A(5)(ka): natural person non-business taxable property (land/building),
    held ≥ 5 years → 5 %.
    Operative text: "गैरव्यावसायिक करयोग्य सम्पत्ति (जग्गा तथा भवन) को स्वामित्व
    पाँच वर्ष वा सोभन्दा बढी भएको छ भने पाँच प्रतिशतका दरले"
  s. 95A(5)(kha): held < 5 years → 7.5 %.
    Operative text: "स्वामित्व पाँच वर्षभन्दा कम रहेको छ भने सात दशमलव पाँच प्रतिशतका दरले"
Conditions modelled: entity = household (not company); listed/unlisted shares; realEstate/land/home;
  heldMonths ≥ 60 → 5 %, else 7.5 % for non-business property.
Not modelled: compulsory acquisition (s. 95A(5) proviso), government gift, non-resident rates.
Year 2025 (FY 2081/82): these provisions unchanged from FA 2082; both keys use same families.
-/

namespace NpGlobal.Capital
open TaxKernel TaxKernel.Global

def fam0 : Family :=
  { name := "1100 capital income (final/schedular)", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      ((g.incomes.zipIdx.filter fun (i, _) => i.kind == .dividend && !i.foreign).map fun (i, k) =>
        charge .pit "TDS on dividends (5 %)" i.amount pos (fun b => divR .down (500 * b) BP)
          (event := s!"income {k + 1}") (level := .central) (statute := "ITA 2058 s. 88"))
      ++ ((g.incomes.zipIdx.filter fun (i, _) => i.kind == .interest && !i.foreign).map fun (i, k) =>
        charge .pit "TDS on interest (6 %)" i.amount pos (fun b => divR .down (600 * b) BP)
          (event := s!"income {k + 1}") (level := .central) (statute := "ITA 2058 s. 88"))
      ++ ((g.incomes.zipIdx.filter fun (i, _) => i.kind == .rent && !i.foreign).map fun (i, k) =>
        charge .pit "TDS on rent (10 %)" i.amount pos (fun b => divR .down (1000 * b) BP)
          (event := s!"income {k + 1}") (level := .central) (statute := "ITA 2058 s. 88")) }

/-- s. 95A(2)(ka): the 5 % rate is for shares "held > 365 days". A disposal record that states `heldDays` is classed on
the days (exactly 365 days is not more than 365: 7.5 %); without it the months stand in (12 or more). -/
def longListed (g : CanonGlobal) (d : Disposal) (k : Nat) : Bool :=
  let j := (TaxKernel.K.«disposals».arr g.raw).toList.getD k Lean.Json.null
  let ord? := fun (s : String) => (do
    let key <- dateKey? s
    let y := key / 10000
    let day <- dayOfYear? y s
    let prev := y - 1
    pure (365 * prev + prev / 4 - prev / 100 + prev / 400 + day) : Option Nat)
  if TaxKernel.K.«heldDays».int j (-1) >= 0 then decide (TaxKernel.K.«heldDays».int j > 365) else
  -- a record with both dates and no day count: the days between them
  match ord? (TaxKernel.K.«acquired».str j), ord? (TaxKernel.K.«date».str j) with
  | some a, some b => decide (b > a + 365)
  | _, _ => decide ((d.heldMonths : Int) ≥ 12)

/-- A household `capitalGains` total given without disposal records: a gain on non-business taxable assets of the year.
Its class is not stated; 5 % is the lowest rate of s. 95A for a resident natural person in FY 2081/82 and FY 2082/83
(listed shares held over 365 days, s. 95A(2)(ka); land and buildings held five years or more, s. 95A(5)(ka)), so at
least that is due; the higher rates (7.5 % short holdings, 10 % unlisted) need the disposal record. -/
def aggregateGains (g : CanonGlobal) : List Charge :=
  if g.entity == .company || !g.disposals.isEmpty || g.household.capitalGains ≤ 0 then [] else
  [charge .pit "Advance tax on gains of non-business taxable assets (household total; lowest rate 5 %)" g.household.capitalGains pos
    (fun b => divR .down (500 * b) BP) (event := "household capitalGains") (level := .central)
    (statute := "ITA 2058 s. 95A(2)(ka), (5)(ka): 5 % is the lowest rate; asset class and holding period not stated")]

def fam1 : Family :=
  { name := "1100 capital gains", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      -- s. 95A(2)(ka): listed shares, resident natural person
      ((g.disposals.zipIdx.filter fun (d, k) => d.kind == .listedShares && !longListed g d k).map fun (d, k) =>
        charge .pit "Advance tax on listed-share gains (7.5 %)" d.gain pos
          (fun b => divR .down (750 * b) BP)
          (event := s!"disposal {k + 1}") (onDisposal := true) (level := .central) (statute := "ITA 2058 s. 95A(2)(ka)"))
      ++ ((g.disposals.zipIdx.filter fun (d, k) => d.kind == .listedShares && longListed g d k).map fun (d, k) =>
        charge .pit "Advance tax on listed-share gains (5 %)" d.gain pos
          (fun b => divR .down (500 * b) BP)
          (event := s!"disposal {k + 1}") (onDisposal := true) (level := .central) (statute := "ITA 2058 s. 95A(2)(ka)"))
      -- s. 95A(2)(kha): unlisted entity interest, resident natural person → 10 %
      ++ ((g.disposals.zipIdx.filter fun (d, _) => d.kind == .unlistedShares).map fun (d, k) =>
        charge .pit "Advance tax on unlisted-share gains (10 %)" d.gain pos
          (fun b => divR .down (1000 * b) BP)
          (event := s!"disposal {k + 1}") (onDisposal := true) (level := .central) (statute := "ITA 2058 s. 95A(2)(kha)"))
      -- s. 95A(5): natural person non-business land/building; heldMonths ≥ 60 → 5 %, else 7.5 %
      ++ ((g.disposals.zipIdx.filter fun (d, _) => d.kind.isRealEstate && decide ((d.heldMonths : Int) ≥ 60)).map fun (d, k) =>
        charge .pit "Advance tax on property gains held ≥ 5 yr (5 %)" d.gain pos
          (fun b => divR .down (500 * b) BP)
          (event := s!"disposal {k + 1}") (onDisposal := true) (level := .central) (statute := "ITA 2058 s. 95A(5)(ka)"))
      ++ ((g.disposals.zipIdx.filter fun (d, _) => d.kind.isRealEstate && decide ((d.heldMonths : Int) < 60)).map fun (d, k) =>
        charge .pit "Advance tax on property gains held < 5 yr (7.5 %)" d.gain pos
          (fun b => divR .down (750 * b) BP)
          (event := s!"disposal {k + 1}") (onDisposal := true) (level := .central) (statute := "ITA 2058 s. 95A(5)(kha)"))
      ++ aggregateGains g }

def families : List Family := [fam0, fam1]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] { id := "t", household := { id := "t" }, incomes := [{ kind := .interest, amount := 100000 }] } []).map (·.due) == [6000]
#guard (fam1.run [] { id := "t", household := { id := "t" }, disposals := [{ kind := .listedShares, proceeds := 200000, cost := 100000 }] } []).map (·.due) == [7500]
#guard (fam1.run [] { id := "t", household := { id := "t" }, disposals := [{ kind := .unlistedShares, proceeds := 200000, cost := 100000 }] } []).map (·.due) == [10000]
#guard (fam1.run [] { id := "t", household := { id := "t" }, disposals := [{ kind := .realEstate, proceeds := 200000, cost := 100000, heldMonths := 72 }] } []).map (·.due) == [5000]
#guard (fam1.run [] { id := "t", household := { id := "t" }, disposals := [{ kind := .realEstate, proceeds := 200000, cost := 100000, heldMonths := 3 }] } []).map (·.due) == [7500]

end NpGlobal.Capital
