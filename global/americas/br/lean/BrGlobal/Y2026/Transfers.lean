import BrGlobal.Transfers

/-!
# Brazil 2026: IPVA São Paulo (5200) (errata H3 br 23)

Lei SP 13.296/2008 as compiled by ALESP, read 22.11.2026 (research entry 23): rates of art. 9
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
  { name := "IPVA (SP): motorcycle up to 180 cc of an individual, exempt", kinds := ["motorcycle"], «when» := [(.engineCcm, -1, 180)],
    level := .state, statute := "Lei SP 13.296/2008 art. 13 X (Lei SP 18.386/2025, from 1.1.2026): exempt, motorcycles up to 180 cilindradas owned by individuals" }
def ipvaTruck26 : VehicleTax := { ipvaTruck with regTo := 2025, statute := ipvaTruck.statute ++ st26 }
def ipva226 : VehicleTax := { ipva2 with regTo := 2025, statute := ipva2.statute ++ st26 }
def ipva426 : VehicleTax := { ipva4 with regTo := 2025, statute := ipva4.statute ++ st26 }
def ipvaNew26 (t : VehicleTax) (rateBp : Int) : List VehicleTax :=
  (ipvaNew t rateBp).map fun x => { x with name := x.name.replace "of 2025" "of 2026" }

def ipvaTs26 (hh : Bool) : List VehicleTax :=
  [ipvaOld26] ++ (if hh then [ipvaMoto180] else []) ++ [ipvaTruck26, ipva226, ipva426]
    ++ ipvaNew26 ipvaTruck26 150 ++ ipvaNew26 ipva226 200 ++ ipvaNew26 ipva426 400

def famHh : Family := vehicleTaxFamily "IPVA (São Paulo)" (ipvaTs26 true) (firstOnly := true)
def famCo : Family := vehicleTaxFamily "IPVA (São Paulo)" (ipvaTs26 false) (firstOnly := true)
def ipvaF26 : Family := { famHh with run := fun a g p => if g.entity == .company then famCo.run a g p else famHh.run a g p }

def unsupported26 (g : CanonGlobal) : List String :=
  when (g.entity != .company && g.vehicles.any fun v => v.kind == "motorcycle" && v.engineCcm < 0) "IPVA (SP) 2026: a motorcycle without engineCcm is charged 2 %; up to 180 cc it is exempt (art. 13 X, Lei SP 18.386/2025)"

def m (cc : Int) (reg : Nat) : Vehicle := { kind := "motorcycle", value := 100000, engineCcm := cc, firstRegYear := reg }
-- art. 13 X: an individual's 160 cc motorcycle is exempt in 2026 (the first rule that selects it is the zero rule);
-- 250 cc or a company's: 2 % (art. 9 II), as in 2025
#guard ((ipvaTs26 true).find? (·.selects 2026 (m 160 2022))).map (·.name) == some ipvaMoto180.name
#guard ((ipvaTs26 true).find? (·.selects 2026 (m 250 2022))).map (·.name) == some ipva226.name
#guard ((ipvaTs26 false).find? (·.selects 2026 (m 160 2022))).map (·.name) == some ipva226.name
#guard ipvaMoto180.amount 2026 (m 160 2022) == 0 && ipva226.amount 2026 (m 250 2022) == 2000
#guard ((ipvaTs.find? (·.selects 2025 (m 160 2022))).map (·.name)) == some ipva2.name
-- year boundaries moved by one: a vehicle first registered in 2005 is over 20 years old in 2026 only; one first
-- registered in 2025 pays the full year in 2026 (pro rata in 2025)
#guard ipvaOld26.selects 2026 { kind := "car", value := 100000, firstRegYear := 2005 } && !ipvaOld.selects 2025 { kind := "car", value := 100000, firstRegYear := 2005 }
#guard ipva426.selects 2026 { kind := "car", value := 100000, firstRegYear := 2025 } && !ipva4.selects 2025 { kind := "car", value := 100000, firstRegYear := 2025 }
#guard ipva426.amount 2026 { kind := "car", value := 100000, firstRegYear := 2025 } == 4000
#guard ipvaF26.name == ipvaF.name

end BrGlobal.Y2026.Transfers
