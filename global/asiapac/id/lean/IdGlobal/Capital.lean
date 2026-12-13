import IdGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import IdGlobal.FamilyIds
import IdGlobal.ChargeIds

/-!
# Indonesia 2025: final taxes on interest, dividends, share and property sales (1100)
(B: the PPs were not read this session.) UU PPh Pasal 4 (2) final taxes: deposit interest 20 % (PP 131/2000); Pasal 17 (2c):
dividends to residents 10 % final (exempt if reinvested, Pasal 4 (3) f); PP 41/1994 jo. PP 14/1997: 0.1 % of the gross value
of listed-share sales (`saleF`, booked 1100: it is a final income tax); PP 34/2016: 2.5 % of the gross value of land and
building transfers (`propF`).
-/

namespace IdGlobal.Capital
open TaxKernel TaxKernel.Global

def fam0 : Family :=
  { name := "1100 capital income (final/schedular)", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      ((g.incomes.zipIdx.filter fun (i, _) => i.kind == .interest && !i.foreign).map fun (i, k) =>
        charge .pit "PPh final bunga deposito (20 %)" i.amount pos (fun b => divR .down (2000 * b) BP) (event := s!"income {k + 1}") (record := some k) (level := .central) (statute := "UU PPh Pasal 4 (2) a; PP 131/2000"))
      ++ ((g.incomes.zipIdx.filter fun (i, _) => i.kind == .dividend && !i.foreign).map fun (i, k) =>
        charge .pit "PPh final dividen (10 %)" i.amount pos (fun b => divR .down (1000 * b) BP) (event := s!"income {k + 1}") (record := some k) (level := .central) (statute := "UU PPh Pasal 17 (2c)")) }

def saleF : Family :=
  { name := "1100 PPh final penjualan saham di bursa (0.1 %)", id := some IdGlobal.FamilyIds.fam1100PphFinalPenjualanSahamDiBursa01, covers := [.pit],
    -- PP 41/1994 Pasal 1(1): "orang pribadi atau badan ... transaksi penjualan saham di bursa efek".
    -- PP 14/1997 Pasal I(1), replacing Pasal 1(2): "0,1% ... dari jumlah bruto nilai transaksi penjualan".
    run := fun _ g _ =>
      (g.disposals.zipIdx.filter fun (d, _) => [.listedShares].contains d.kind).map fun (d, i) =>
        charge .pit "PPh final penjualan saham di bursa (0.1 %)" (chargeId := some IdGlobal.ChargeIds.PPhFinalPenjualanSahamDiBursa01) d.proceeds pos (fun b => divR .down (10 * b) BP) (event := s!"disposal {i + 1}") (disposal := some i) (statute := "PP 41/1994 Pasal 1(1); PP 14/1997 Pasal I(1)") }
/-- PP 91/2021 Pasal 2 (1)-(3): income in the form of bond interest received by a resident taxpayer bears a final
income tax of 10 % of the base; for the discount the base is «selisih lebih harga jual atau nilai nominal di atas
harga perolehan Obligasi» (the excess of the sale price or nominal value over the acquisition price, accrued interest
left out). A `disposals[]` record of kind bonds is charged 10 % on that excess; a loss gives no charge (the set-off
of Pasal 2 (4) against running interest is not applied). -/
def bondF : Family :=
  { name := "1100 PPh final diskonto obligasi (10 %)", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      (g.disposals.zipIdx.filter fun (d, _) => d.kind == .bonds && d.proceeds > d.cost).map fun (d, i) =>
        charge .pit "PPh final diskonto obligasi (10 %)" (d.proceeds - d.cost) pos (fun b => divR .down (1000 * b) BP) (event := s!"disposal {i + 1}") (disposal := some i) (statute := "PP 91/2021 Pasal 2 (1)-(3)") }
def propF : Family :=
  { name := "1100 PPh final pengalihan tanah dan bangunan (2.5 %)", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      (g.disposals.zipIdx.filter fun (d, _) => [.home, .realEstate, .land].contains d.kind).map fun (d, i) =>
        charge .pit "PPh final pengalihan tanah dan bangunan (2.5 %)" d.proceeds pos (fun b => divR .down (250 * b) BP) (event := s!"disposal {i + 1}") (disposal := some i) (statute := "PP 34/2016 Pasal 2") }

/-- UU PPh Pasal 4(1)(a),(d) and Pasal 17(1)(a),(4), as amended by UU 7/2021:
"imbalan ... termasuk natura dan/atau kenikmatan" and "keuntungan karena penjualan
atau karena pengalihan harta" enter the same annual ordinary income base. Match
IdGlobal.Cover's taxable noncash-benefit adjustment (PMK 168/2023 Pasal 10(2))
before measuring the marginal charge on a reported net gain. -/
private def baseWithTaxableBenefits (g : CanonGlobal) : HouseholdLine :=
  let date := TaxKernel.K.«lawAsOf».str g.raw (TaxKernel.K.«lawAsOf».str g.household.raw (TaxKernel.K.«lawAsOf».str (g.raw.getObjValD TaxKernel.K.«company».name) (TaxKernel.K.«lawDate».str g.raw "9999-12-31")))
  if date < "2023-01-01" || g.companyOnly then g.household else
    let adults := TaxKernel.K.«adults».arr g.household.raw
    let adjusted := adults.map fun a =>
      let v := pos (TaxKernel.K.«benefitsInKind».int a - TaxKernel.K.«benefitsInKindExempt».int a)
      a.setObjVal! TaxKernel.K.«idCoverBenefitsInKind».name (Lean.toJson (TaxKernel.K.«idCoverBenefitsInKind».int a + v))
    { g.household with raw := g.household.raw.setObjVal! TaxKernel.K.«adults».name (Lean.Json.arr adjusted) }

/-- UU PPh Pasal 4(1)(d), as amended by UU 7/2021: "keuntungan karena penjualan
atau karena pengalihan harta" is income. Typed disposals have their own tax rules;
an aggregate net gain without a typed disposal enters the ordinary Pasal 17 scale. -/
def ordinaryNetGain : Family :=
  { name := "1100 ordinary net asset gain", covers := [.pit],
    run := fun args g _ =>
      let v := pos g.household.capitalGains
      if g.entity == .company || !g.disposals.isEmpty || v == 0 then [] else
      let c := baseWithTaxableBenefits g
      let bumped : HouseholdLine := { c with adults := c.adults.zipIdx.map fun (a, i) =>
        if i == 0 then { a with selfEmployment := a.selfEmployment + v } else a }
      let due := pos (IdGlobal.pitOf args bumped - IdGlobal.pitOf args c)
      [flatCharge .pit "PPh ordinary net asset gain" due (base := v)
        (statute := "UU PPh Pasal 4(1)(d), as amended by UU 7/2021; ordinary rates Pasal 17(1)(a); reported net gain without typed disposal") ] }

def families : List Family := [fam0, ordinaryNetGain, saleF, propF, bondF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if g.incomes.any (fun i => i.kind == .dividend) then ["dividend exemption on reinvestment (Pasal 4 (3) f) not modelled"] else [])
  ++ (if g.disposals.any (fun d => d.kind == .unlistedShares) then ["typed unlisted share gain: ordinary Pasal 17 treatment not modelled"] else [])
  ++ (if g.household.capitalGains > 0 && !g.disposals.isEmpty then
        ["aggregate capitalGains not separately assessed with typed disposals because their overlap is unspecified"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] { id := "t", household := { id := "t" }, incomes := [{ kind := .interest, amount := 100000 }] } []).map (·.due) == [20000]
#guard (saleF.run [] { id := "t", household := { id := "t" }, disposals := [{ kind := .listedShares, proceeds := 1000000, cost := 1 }] } []).map (·.due) == [1000]

end IdGlobal.Capital
