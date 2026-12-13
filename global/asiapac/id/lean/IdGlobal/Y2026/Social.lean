import TaxKernel.Global2
import IdGlobal.Model
import TaxKernel.Keys

/-!
# Indonesia 2026: employer BPJS contributions (2200; builder Y3, research id 10, reviewer RW2, B)
BPJS Ketenagakerjaan article of 17.12.2025 and Perpres 82/2018 art. 30 as amended by Perpres 64/2020 (secondary reading Kantorku 10.6.2026): employer JHT 3.7 %
(PP 46/2015), JKK 0.24 % to 1.74 % by risk class (PP 44/2015), JKM 0.3 % (PP 44/2015), JP 2 %, BPJS Kesehatan 4 % up to Rp 12 m a month, all unchanged. The
worker side (JHT 2 %, JP 1 %, Kesehatan 1 %) is the PIT's employeeSocial and is not booked here. The one changed figure: the Jaminan Pensiun wage cap
rises from Rp 10,547,400 to Rp 11,086,300 a month from 1.3.2026 (BPJS Ketenagakerjaan letter B/1226/022026 of 25.2.2026, secondary reading Mondaq/Talenta): the
annual cap is 2 x 10,547,400 + 10 x 11,086,300 = 131,957,800 (was 126,568,800). JKK: the adult's `employerRiskClass` "1" / "I" is the lowest class (0.24 %), "5" / "V"
the highest (1.74 %); no class given: 0.24 % as in 2025 (the lowest class is presumed and the note says so); the middle classes II / III / IV (or 2 / 3 / 4) 0.54 %, 0.89 %, 1.27 % (PP 44/2015 art. 16, group A; builder W1). A class of any other name: not computed.
PP 50/2025 (50 % relief of JKK and JKM) covers only the non-wage workers (peserta Bukan Penerima Upah) and so does not touch these employer contributions (BPJS Ketenagakerjaan, read by builder W1). The 2025 family with the JP cap changed and JKK and JKM booked separately.
-/

namespace IdGlobal.Y2026.Social
open TaxKernel TaxKernel.Global

/-- JKK rate in basis points of the adult's employer risk class (adult `k`, 0-based): `none` = a class whose rate is not read. -/
-- PP 44/2015 Pasal 16(1)(b): "tingkat risiko rendah: 0,54% ... dari Upah sebulan".
def jkkRate (g : CanonGlobal) (k : Nat) : Option Int :=
  IdTax.employerJkkRateForAdult g.household k

/-- Jaminan Pensiun annual wage cap 2026: 2 months x Rp 10,547,400 + 10 months x Rp 11,086,300 (BPJS letter B/1226/022026). -/
def jpCap26 : Int := 131957800
/-- BPJS Kesehatan annual wage cap: 12 x Rp 12,000,000 (Perpres 64/2020 Pasal 32(1)). -/
def kesCap26 : Int := 144000000

def employer26 : Family :=
  { name := "2200 employer social contributions", covers := [.sscEmployer],
    run := fun _ g _ => if g.entity == .company then [] else
      (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).flatMap fun (a, k) =>
        [charge .sscEmployer "BPJS JHT (3.7 %)" a.wages pos (fun b => divR .down (370 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "PP 46/2015 Pasal 16"),
         charge .sscEmployer "BPJS JP (2 %)" a.wages (fun w => min (pos w) jpCap26) (fun b => divR .down (200 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "PP 45/2015 Pasal 28; wage cap Rp 10,547,400 a month to 28.2.2026, Rp 11,086,300 from 1.3.2026 (BPJS Ketenagakerjaan letter B/1226/022026): 131,957,800 a year")]
        ++ (match jkkRate g k with
            | some r => [charge .sscEmployer "BPJS JKK (0.24 % to 1.74 % by risk class)" a.wages pos (fun b => divR .down (r * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "PP 44/2015 Pasal 16 and Lampiran I: 0.24 % very low, 0.54 % low, 0.89 % medium, 1.27 % high, 1.74 % very high risk class")]
            | none => [])
        ++ [charge .sscEmployer "BPJS JKM (0.3 %)" a.wages pos (fun b => divR .down (30 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "PP 44/2015 Pasal 18"),
            charge .sscEmployer "BPJS Kesehatan (4 %)" a.wages (fun w => min (pos w) kesCap26) (fun b => divR .down (400 * b) BP) (event := s!"adult {k + 1}") (level := .social) (bearer := .employer) (statute := "Perpres 82/2018 Pasal 30 jo. Perpres 64/2020")] }

def fam0 : Family :=
  { employer26 with
    covers := [.sscEmployer, .sscSelf]
    run := fun a g p => if g.entity == .company then
      (IdGlobal.Social.fam0.run a { g with year := 2025 } p).map fun ch =>
        { ch with statute := ch.statute ++ "; carried forward, 2026 unverified (2025 company contribution rule)" }
    else employer26.run a g p ++ (IdGlobal.Social.bpuJht { g with year := 2025 }).map fun ch =>
      { ch with statute := ch.statute ++ "; carried forward, 2026 unverified (enrolled non-wage JHT rule)" } }

def families : List Family := [fam0]

/-- Listed for each adult with wages: the JKK class rate that is not read, or the presumed lowest class. -/
def notes26 (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
    (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).flatMap fun (_, k) =>
      match (employerOf g k).riskClass with
      | .absent =>
          match g.household.raw.getObjVal? TaxKernel.K.«idJkkRiskLevel».name with
          | .ok (.str level) => [s!"2200 BPJS JKK: adult {k + 1}: household risk level {level} used under PP 44/2015 Pasal 16(1); no adult class stated"]
          | .ok _ => [s!"2200 BPJS JKK: adult {k + 1}: household risk level unread; JKK not computed"]
          | .error _ => [s!"2200 BPJS JKK: adult {k + 1}: no employer risk class (\"employerRiskClass\"): the lowest class, 0.24 %, is taken as in 2025 (the rate runs to 1.74 % by class)"]
      | c => if (jkkRate g k).isSome then [] else [s!"2200 BPJS JKK: adult {k + 1}: risk class {c.text}: the rate of this class (not one of I to V) is not read: not computed (grade C)"]

private def one (w : Int) (cls : String) : CanonGlobal :=
  match Lean.Json.parse ("{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"adults\":[{\"wages\":" ++ toString w ++ (if cls == "" then "" else ",\"employerRiskClass\":\"" ++ cls ++ "\"") ++ "}]}}") with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam0.run [] (one 100000000 "") []).map (·.due) == [3700000, 2000000, 240000, 300000, 4000000]
#guard (fam0.run [] (one 100000000 "5") []).map (·.due) == [3700000, 2000000, 1740000, 300000, 4000000]
#guard (fam0.run [] (one 100000000 "I") []).map (·.due) == [3700000, 2000000, 240000, 300000, 4000000]
#guard (fam0.run [] (one 100000000 "3") []).map (·.due) == [3700000, 2000000, 890000, 300000, 4000000]
#guard (fam0.run [] (one 100000000 "II") []).map (·.due) == [3700000, 2000000, 540000, 300000, 4000000]
#guard (fam0.run [] (one 100000000 "4") []).map (·.due) == [3700000, 2000000, 1270000, 300000, 4000000]
#guard (fam0.run [] (one 100000000 "9") []).map (·.due) == [3700000, 2000000, 300000, 4000000]
#guard (fam0.run [] (one 200000000 "") []).map (·.due) == [7400000, 2639156, 480000, 600000, 5760000]
#guard (notes26 (one 100000000 "3")).length == 0
#guard (notes26 (one 100000000 "9")).length == 1
#guard (notes26 (one 100000000 "")).length == 1
#guard (notes26 (one 100000000 "V")).length == 0

end IdGlobal.Y2026.Social
