import BrGlobal.Transfers

/-!
# Brazil 2026: IPVA São Paulo (5200) (builder 5, errata H3 br 23)

Lei SP 13.296/2008 as compiled by ALESP, read 22.11.2026 (research `y2026/research/br.json` entry 23): rates of art. 9
unchanged; new art. 13 X (Lei SP 18.386/2025, from 1.1.2026): motorcycles up to 180 cilindradas owned by individuals
are exempt. The 2025 family's year-bound rules move one year: over 20 years from manufacture = first registered up to
2005; annual rules for vehicles first registered up to 2025; vehicles first acquired in 2026 pay the art. 3 II / 11 pro
rata. Companies keep the 2 % on motorcycles.
-/

namespace BrGlobal.Y2026.Transfers
open TaxKernel TaxKernel.Global AmerCommon BrGlobal BrGlobal.Transfers

def st26 : String := "; 2026: Lei SP 13.296/2008 compiled text (ALESP) read 22.11.2026, rate unchanged (errata H3 br 23)"
def ipvaOld26 : VehicleTax := { ipvaOld with regTo := 2005, statute := ipvaOld.statute ++ st26 }
def ipvaMoto180 : VehicleTax :=
  { name := "IPVA (SP): motorcycle/moped/scooter up to 180 cc of an individual, exempt", kinds := smallMotoKinds, «when» := [(.engineCcm, -1, 180)],
    level := .state, statute := "Lei SP 13.296/2008 art. 13 X and § 2 item 1 (Lei SP 18.386/2025, from 1.1.2026): motocicleta, ciclomotor ou motoneta up to 180 cc owned by an individual, with regular registration and licensing on the taxable-event date" }
def ipvaTruck26 : VehicleTax := { ipvaTruck with regTo := 2025, statute := ipvaTruck.statute ++ st26 }
def ipva226 : VehicleTax := { ipva2 with regTo := 2025, statute := ipva2.statute ++ st26 }
def ipva426 : VehicleTax := { ipva4 with regTo := 2025, statute := ipva4.statute ++ st26 }
def ipvaRental26 : VehicleTax := { ipvaRental with regTo := 2025, statute := ipvaRental.statute ++ st26 }
def ipvaMachinery226 : VehicleTax := { ipvaMachinery2 with regTo := 2025, statute := ipvaMachinery2.statute ++ st26 }
def ipvaGasConversion26 : VehicleTax := { ipvaGasConversion with regTo := 2025, statute := ipvaGasConversion.statute ++ st26 }
def ipvaNew26 (t : VehicleTax) (rateBp : Int) : List VehicleTax :=
  (ipvaNew t rateBp).map fun x => { x with name := x.name.replace "of 2025" "of 2026" }

def ipvaTs26 (hh : Bool) : List VehicleTax :=
  [ipvaOld26] ++ (if hh then [ipvaMoto180] else []) ++ [ipvaTruck26, ipva226, ipva426]
    ++ ipvaNew26 ipvaTruck26 150 ++ ipvaNew26 ipva226 200 ++ ipvaNew26 ipva426 400

/-- Lei SP 13.296/2008 art. 13 § 2 item 1, wording of Lei 18.386/2025 from
1 January 2026: exemption X applies “somente aos veículos em situação regular,
na data da ocorrência do fato gerador, quanto às obrigações relativas ao registro
e licenciamento”. This fact is recorded on each vehicle asset. -/
def registrationRegular (g : CanonGlobal) (k : Nat) : Bool :=
  BrGlobal.Transfers.vehicleFlag g k "ipvaRegularAtTaxableEvent"

def famHh : Family := vehicleTaxFamily "IPVA (São Paulo)" (ipvaTs26 true) (firstOnly := true)
def famCo : Family := vehicleTaxFamily "IPVA (São Paulo)" (ipvaTs26 false) (firstOnly := true)
def ipvaF26 : Family :=
  { famHh with run := fun _ g _ =>
      g.vehicles.zipIdx.flatMap fun (v, k) =>
        if !BrGlobal.Transfers.spPlace v.region then [] else
        let ts :=
          (if BrGlobal.Transfers.ipvaManufactureYearValid g k then
            (if BrGlobal.Transfers.ipvaManufactureAgeEligible g v k then [BrGlobal.Transfers.ipvaManufactureAgeExempt] else [])
           else [ipvaOld26]) ++
          (if BrGlobal.Transfers.ipvaAgriRailExemptEligible g v k then [BrGlobal.Transfers.ipvaAgriRailExempt] else []) ++
          (if BrGlobal.Transfers.ipvaArt13PublicEligible g v k then [BrGlobal.Transfers.ipvaArt13PublicExempt] else []) ++
          (if BrGlobal.Transfers.ipvaSchoolExemptEligible g v k then [BrGlobal.Transfers.ipvaSchoolExempt] else []) ++
          (if BrGlobal.Transfers.ipvaMachineryExemptEligible g v k then [BrGlobal.Transfers.ipvaMachineryExempt] else []) ++
          (if BrGlobal.Transfers.ipvaAltFuelEligible g v k then [BrGlobal.Transfers.ipvaAltFuel] else []) ++
          (if BrGlobal.Transfers.ipvaGasConversionEligible g v k then [ipvaGasConversion26] ++ ipvaNew26 ipvaGasConversion26 300 else []) ++
          (if BrGlobal.Transfers.ipvaRentalEligible g v k then [ipvaRental26] ++ ipvaNew26 ipvaRental26 100 else []) ++
          (if BrGlobal.Transfers.ipvaMachineryRateEligible g v k then [ipvaMachinery226] ++ ipvaNew26 ipvaMachinery226 200 else []) ++
          (ipvaTs26 (g.entity != .company && registrationRegular g k)).drop 1
        ((ts.filter (·.computesIn g v)).take 1).map (·.toChargeIn g v k) }

def unsupported26 (g : CanonGlobal) : List String :=
  when (g.entity != .company && g.vehicles.any fun v => BrGlobal.Transfers.spPlace v.region && smallMotoKinds.contains v.kind && v.engineCcm < 0) "IPVA (SP) 2026: a motorcycle, moped or scooter without engineCcm is charged 2 %; up to 180 cc it is exempt only with regular registration and licensing on the taxable-event date (art. 13 X and § 2 item 1)"
  ++ when (g.entity != .company && (g.vehicles.zipIdx).any fun (v, k) =>
      BrGlobal.Transfers.spPlace v.region && smallMotoKinds.contains v.kind && 0 <= v.engineCcm && v.engineCcm <= 180 && !registrationRegular g k)
    "IPVA (SP) 2026: art. 13 X exemption requires regular registration and licensing on the taxable-event date (§ 2 item 1); exemption only when that regularity is stated"

def m (cc : Int) (reg : Nat) : Vehicle := { kind := "motorcycle", value := 100000, engineCcm := cc, firstRegYear := reg }
-- art. 13 X: an individual's 160 cc motorcycle is exempt in 2026 (the first rule that selects it is the zero rule);
-- 250 cc or a company's: 2 % (art. 9 II), as in 2025
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((ipvaTs26 true).find? (·.selects 2026 (m 160 2022))).map (·.name) == some ipvaMoto180.name
#guard ((ipvaTs26 true).find? (·.selects 2026 (m 250 2022))).map (·.name) == some ipva226.name
#guard ((ipvaTs26 false).find? (·.selects 2026 (m 160 2022))).map (·.name) == some ipva226.name
#guard ipvaMoto180.amount 2026 (m 160 2022) == 0 && ipva226.amount 2026 (m 250 2022) == 2000
#guard ((ipvaTs.find? (·.selects 2025 (m 160 2022))).map (·.name)) == some ipva2.name
-- year boundaries moved by one: a vehicle first registered in 2005 is over 20 years old in 2026 only; one first
-- registered in 2025 pays the full year in 2026 (pro rata in 2025)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ipvaOld26.selects 2026 { kind := "car", value := 100000, firstRegYear := 2005 } && !ipvaOld.selects 2025 { kind := "car", value := 100000, firstRegYear := 2005 }
#guard ipva426.selects 2026 { kind := "car", value := 100000, firstRegYear := 2025 } && !ipva4.selects 2025 { kind := "car", value := 100000, firstRegYear := 2025 }
#guard ipva426.amount 2026 { kind := "car", value := 100000, firstRegYear := 2025 } == 4000
#guard ipvaMachinery226.amount 2026 { kind := "machinery", value := 100000, firstRegYear := 2020 } == 2000
#guard BrGlobal.Transfers.ipvaMachineryExempt.amount 2026 { kind := "machinery", value := 100000, firstRegYear := 2020 } == 0
#guard BrGlobal.Transfers.ipvaArt13PublicExempt.amount 2026 { kind := "bus", value := 100000, firstRegYear := 2020 } == 0
#guard BrGlobal.Transfers.ipvaManufactureAgeExempt.amount 2026 { kind := "car", value := 100000, firstRegYear := 2006 } == 0
#guard BrGlobal.Transfers.ipvaAgriRailExempt.amount 2026 { kind := "rail", value := 100000, firstRegYear := 2020 } == 0
#guard BrGlobal.Transfers.ipvaSchoolExempt.amount 2026 { kind := "car", value := 100000, firstRegYear := 2020 } == 0
#guard ipvaF26.name == ipvaF.name

end BrGlobal.Y2026.Transfers

-- B8 statute tests: begin
/- B8 (wrong-number detection): Lei SP 13.296/2008 (ALESP compiled text, law/alesp_lei13296_2008.txt) art. 9 I 1,5 %
trucks, II 2 % motorcycles, III 4 % other vehicles, and art. 3 II / art. 11 (a vehicle first acquired during the year
pays 1/12 for each month left, counting the month of acquisition) in 2026: value 120.000, first acquired (registered
this year) in July 2026 ->
6/12: truck 900, motorcycle (250 cc) 1.200, car 2.400; first acquired in 2025 -> the whole year: truck 1.800, car 4.800;
first registered in 2005 -> over 20 years from manufacture, exempt (art. 13 VIII). -/
-- provenance: statute (Lei SP 13.296/2008 arts. 3 II, 9 I-III, 11, 13 VIII, law/alesp_lei13296_2008.txt)
#guard ([({ kind := "truck", value := 120000, firstRegYear := 2026, firstRegMonth := 7, newReg := true }, 900),
  ({ kind := "motorcycle", value := 120000, engineCcm := 250, firstRegYear := 2026, firstRegMonth := 7, newReg := true }, 1200),
  ({ kind := "car", value := 120000, firstRegYear := 2026, firstRegMonth := 7, newReg := true }, 2400),
  ({ kind := "truck", value := 120000, firstRegYear := 2025 }, 1800),
  ({ kind := "car", value := 120000, firstRegYear := 2025 }, 4800),
  ({ kind := "car", value := 120000, firstRegYear := 2005 }, 0)] : List (TaxKernel.Global.Vehicle × Int)).all fun (v, due) =>
    (((BrGlobal.Y2026.Transfers.ipvaTs26 true).find? (·.selects 2026 v)).map (·.amount 2026 v)) == some due
-- B8 statute tests: end

-- B8 statute tests (2): begin
/- B8 (wrong-number detection): Lei SP 13.296/2008 art. 13 VIII ("veículo com mais de 20 (vinte) anos de fabricação",
law/alesp_lei13296_2008.txt): in 2026 a car first registered in 2006 is not yet over 20 years old and pays art. 9 III
4 % (120.000 -> 4.800); one first registered in 2005 is exempt. -/
-- provenance: statute (Lei SP 13.296/2008 arts. 9 III, 13 VIII, law/alesp_lei13296_2008.txt)
#guard ([({ kind := "car", value := 120000, firstRegYear := 2006 }, 4800), ({ kind := "car", value := 120000, firstRegYear := 2005 }, 0)] : List (TaxKernel.Global.Vehicle × Int)).all fun (v, due) =>
  (((BrGlobal.Y2026.Transfers.ipvaTs26 true).find? (·.selects 2026 v)).map (·.amount 2026 v)) == some due
-- B8 statute tests (2): end
