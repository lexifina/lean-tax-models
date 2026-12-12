import GeGlobal.Vehicles

/-! # Georgia 2026: 4100 property tax and 5200 property tax on motor cars (natural persons)

Tax Code art. 202 (5) as rewritten (version of 2026-03-02, №1296; research ge.json entries 3 and 8, grade A): one band,
"არანაკლებ 0.8 პროცენტისა და არაუმეტეს 1 პროცენტისა" of the market value; art. 206 (1) ა): property (other than land) of
a family whose income is at most GEL 100 000 is exempt (prior-year income). Land (art. 204) and art. 201 unchanged. As in
2025, the municipal rate is taken at the statutory maximum (1 %) and the test uses the line's family income (flagged).
Builder 2. -/

namespace GeGlobal.Y2026.Property
open TaxKernel TaxKernel.Global

/-- art. 202 (5) maximum (bp), 0 when exempt under art. 206 (1) ა) (2026 text). -/
def propRateBp26 (income : Int) : Int := if income ≤ 100000 then 0 else 100

def propTax26 (income value : Int) : Int := divR .down (pos value * propRateBp26 income) BP

def carPropTax26 (income : Int) (months : Nat) (value : Int) : Int :=
  divR .down (propTax26 income value * (months : Int)) 12

def st26 : String := "Tax Code art. 201(1)(c.a), 202(5) 2026 text (0.8-1 %, maximum 100 bp), 206(1)(ა) (exempt to GEL 100 000), version of 2026-03-02 №1296"

def property : Family :=
  { name := "4100 ქონების გადასახადი (property tax)", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      if g.entity == .company then GeGlobal.enterprisePropertyCharges g ++ GeGlobal.landCharges g else
      let y := GeGlobal.familyIncome g
      ((g.assets.zipIdx.filter fun (a, i) => !GeGlobal.isForeignAsset g i && (a.kind == .home || a.kind == .realEstate || a.kind == .business)).map fun (a, i) =>
        let m := GeGlobal.assetMonthsOf g i
        charge .propertyRecurrent "ქონების გადასახადი" a.value pos (fun v => GeGlobal.prorateMonths (propTax26 y v) m) (event := s!"property {i + 1}")
          (statute := st26 ++ s!"; 202(9) ({m}/12)"))
      ++ GeGlobal.landCharges g }

def vehicles : Family :=
  { name := "5200 ქონების გადასახადი ავტომობილზე (property tax on motor cars)", covers := [.useOfGoods],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      let y := GeGlobal.familyIncome g
      (g.vehicles.zipIdx.filter fun (v, _) => !GeGlobal.isForeignVehicle g v && GeGlobal.taxableVehicleKind v.kind && v.value ≥ 0).map fun (v, k) =>
        let m := GeGlobal.vehicleMonthsFor g.year v
        charge .useOfGoods (GeGlobal.vehicleLabel v.kind) v.value pos (carPropTax26 y m)
          (event := s!"vehicle {k + 1} ({v.source})")
          (statute := st26 ++ s!"; 202(9) ({m}/12)") }

def unsupported (g : CanonGlobal) : List String :=
  ((GeGlobal.propertyUnsupported g) ++ (GeGlobal.vehiclesUnsupported g)).map fun t =>
    (t.replace "(0.2 % / 1 %)" "(1 %, 2026 text)")

-- family income 60 000: 0.2 % in 2025, exempt in 2026; 150 000: 1 % both years; boundary 100 000 exempt in 2026
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard propTax26 60000 500000 == 0 && GeGlobal.propTax 60000 500000 == 1000
#guard propTax26 150000 500000 == 5000 && GeGlobal.propTax 150000 500000 == 5000
#guard propTax26 100000 500000 == 0 && propTax26 100001 500000 == 5000
#guard carPropTax26 150000 6 40000 == 200

end GeGlobal.Y2026.Property
