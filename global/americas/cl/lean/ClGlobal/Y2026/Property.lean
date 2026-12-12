import ClGlobal.Property

/-! # Chile 2026: 5200 impuesto por permiso de circulación (builder B1)

DL 3.063 t.r. (D. 2.385/1996) art. 12 a), 15 N° 1, 17, 18: no LeyChile version in 2025-26 (reviewer R1, cl 15, A). The scale
is in UTM: art. 12 last paragraph takes the UTM of the month before the one preceding the payment, so the March renewal
of 2026 uses the January 2026 UTM 69.751 (2025: 67.429) and a first permit of month m uses the UTM of month m - 2
(SII tables `cl/law/2026/sii_utm2025.htm`, `sii_utm2026.htm`: Nov 2025 69.542 ... Oct 2026 72.151). The renewal reads
vehicles first registered up to 2025; 2026 registrations pay the first permit. -/

namespace ClGlobal.Y2026.Property
open TaxKernel TaxKernel.Global

def utmP26 : Int := 69751

def ev : String := "; 2026: DL 3.063 arts. 12, 15, 17, 18 unchanged (no LeyChile version in 2025-26); UTM from the SII tables 2025-26"

def permiso26 : VehicleTax :=
  { ClGlobal.Property.permiso with
    regTo := 2025,
    parts := [(.value, { ClGlobal.Property.permisoTbl with steps := [(0, 100), (60 * utmP26, 200), (120 * utmP26, 300), (250 * utmP26, 400), (400 * utmP26, 450)] })],
    minAmount := utmP26 / 2,
    statute := "DL 3.063 t.r. D. 2.385/1996 art. 12 a): to 60 UTM 1 %, to 120 UTM 2 %, to 250 UTM 3 %, to 400 UTM 4 %, above 4.5 %, at least half a UTM; art. 12 last paragraph, art. 15 N° 1: UTM of January 2026 69.751" ++ ev }

/-- UTM of month m - 2 for a first permit of month m of 2026 (SII): Nov 2025 ... Oct 2026 -/
def utmFirst26 : List Int := [69542, 69542, 69751, 69611, 69889, 69889, 70588, 71506, 71649, 71649, 71721, 72151]

def permisoFirst26 : List VehicleTax := (List.range 12).map fun (k : Nat) =>
  let u := utmFirst26.getD k 0
  let n : Int := 12 - (k : Int)
  { ClGlobal.Property.permiso with
      name := s!"Impuesto por permiso de circulación (first permit, month {k + 1})", regTo := 0,
      occasion := .registration, proRata := false, «when» := [(.firstRegMonth, (k : Int), (k : Int) + 1)],
      parts := [(.value, ClGlobal.Property.firstTbl u n)], minAmount := u * n / 24,
      statute := s!"DL 3.063 t.r. art. 18 (first permit: {12 - k}/12 of the year), art. 12 a) and last paragraph (UTM {u} of the month before the one preceding the payment), art. 17 (invoice price)" ++ ev }

def permisoF26 : Family := vehicleTaxFamily "permiso de circulación" (permiso26 :: permisoFirst26)

def families : List Family := [permisoF26]

def unsupported26 (g : CanonGlobal) : List String :=
  (if !g.vehicles.isEmpty then ["permiso de circulación: the vehicle's value taken as the SII precio corriente en plaza; UTM of January 2026 69.751 (art. 12 last paragraph, art. 15 N° 1); a first permit of 2026 (art. 18) is priced by the month of first registration (firstRegMonth: the invoice month), at the UTM of two months earlier, and the payment month is taken as that month; the March renewal reads firstRegYear (up to 2025); taxis, buses, trucks and trailers (art. 12 b), fixed UTM amounts) not computed"] else [])
  ++ (if !(vehicleTaxUnknown "permiso de circulación" (permiso26 :: permisoFirst26) g).isEmpty then ["5200 permiso de circulación: a vehicle lacks an attribute the rate needs (grade C)"] else [])

-- renewal, value 10 000 000: 2026 on UTM 69 751 (60 / 120 UTM = 4 185 060 / 8 370 120): 41 850.60 + 83 701.20 + 3 % x 1 629 880 = 174 448;
-- 2025 (UTM 67 429): 40 457.40 + 80 914.80 + 57 255.60 = 178 627
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard permiso26.amount 2026 { value := 10000000, firstRegYear := 2024 } == 174448
#guard ClGlobal.Property.permiso.amount 2025 { value := 10000000 } == 178627
-- the half-UTM minimum: 34 875 (2025: 33 714)
#guard permiso26.amount 2026 { value := 1000000, firstRegYear := 2020 } == 34875
#guard ClGlobal.Property.permiso.amount 2025 { value := 1000000 } == 33714
-- renewal reaches 2025 registrations in 2026, not 2026 ones
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard permiso26.computes 2026 { value := 10000000, firstRegYear := 2025 } == true
#guard permiso26.computes 2026 { value := 10000000, firstRegYear := 2026, firstRegMonth := 6, newReg := true } == false
-- first permit, June 2026 (UTM April 2026 69 889), 7/12 of the year
#guard (permisoFirst26.getD 5 permiso26).computes 2026 { value := 10000000, firstRegYear := 2026, firstRegMonth := 6, newReg := true } == true
#guard permisoFirst26.length == 12 && utmFirst26.length == 12

end ClGlobal.Y2026.Property
