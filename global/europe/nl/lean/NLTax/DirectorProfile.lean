import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace NLTax.DirectorProfile
open Lean TaxKernel TaxKernel.Global

/-- WetLB12a(1)-(2),(4), national Netherlands,2025/2026:
"het hoogste van de volgende bedragen"; comparable employment, highest employee,
2025 "EUR56.000" /2026 "EUR58.000"; lower comparable pay only if "aannemelijk maakt".
The EUR5000 exception refers to the established aggregate customary wage.
Official dated XML, annual handbook amounts and full hashes: ownnlb/X87b9e997_law.json.
`nlWorkingControllingDirector` declares full-year resident active statutory director,
substantial interest and dismissal control, one established solvent own employer,
all entered current wages from that employer. It is an employment/control fact,
not inferred from dividends. This initial profile covers ages18-66 and no other
personal contribution streams, former pay, occupational deductions or benefits
other than already recognised shares. Mixed employers/periods need another profile.
Handboek2025 18.1.1 /2026 18.1.6: "geen premies werknemersverzekeringen";
"houdt ... de bijdrage Zvw in". The lower comparable exception is a separate input. -/
def declared (a : Json) : Bool := TaxKernel.K.«nlWorkingControllingDirector».bool a
def number (a : Json) (k : String) : Bool :=
  match a.getObjValD k with | .num n => n.mantissa >= 0 | _ => false

def eligible (year : Int) (h a : Json) : Bool :=
  (year == 2025 || year == 2026) && declared a &&
  number a "nlComparableAnnualWage" && number a "nlHighestEmployeeAnnualWage" &&
  TaxKernel.K.«age».int a >= 18 && TaxKernel.K.«age».int a < 67 &&
  TaxKernel.K.«pensionContributions».int h == 0 &&
  !TaxKernel.K.«nlPensionZvwRegularFullYearSinglePayer».bool h &&
  (["pension", "selfEmployment", "severanceToOwnCompany", "terminationPayment",
    "formerEmploymentPayment", "employerPensionContribution", "carListPrice",
    "companyCarListPrice", "employerHousingValue", "retirementLumpSumReceived",
    "pensionSurrenderLumpSum"] : List String).all (fun k => intField a k == 0)

def cents (a : Json) (k : String) : Int :=
  match a.getObjValD k with
  | .num n => n.mantissa * 100 / (10 : Int) ^ n.exponent
  | _ => 0

def wage (year : Int) (h a : Json) (actual : Int) : Int :=
  if !eligible year h a then actual else
  let comparable := cents a "nlComparableAnnualWage"
  let ordinary := max comparable (max (cents a "nlHighestEmployeeAnnualWage")
    (if year == 2026 then 5800000 else 5600000))
  let customary := if TaxKernel.K.«nlLowerComparableWageProven».bool a then comparable else ordinary
  -- WetLB12a(4): "niet hoger is dan EUR5.000"; actual remuneration stays taxable.
  max actual (if customary <= 500000 then 0 else customary)

def normalizeLine (line : String) : String :=
  match Json.parse line with
  | .error _ => line
  | .ok j => match parseGlobal j with
    | .error _ => line
    | .ok g =>
      if g.entity != .household then line else
      let h := j.getObjValD TaxKernel.K.«household».name
      let people := TaxKernel.K.«adults».arr h
      let updated := people.map fun a =>
        if !eligible g.year h a then a else
        let actual := match a.getObjValD TaxKernel.K.«wagesExact».name with
          | .num _ => cents a "wagesExact"
          | _ => TaxKernel.K.«wages».int a * 100
        let total := wage g.year h a actual
        (a.setObjVal! TaxKernel.K.«wages».name (toJson (numToInt ⟨total, 2⟩))).setObjVal!
          TaxKernel.K.«wagesExact».name (.num ⟨total, 2⟩)
      (j.setObjVal! TaxKernel.K.«household».name (h.setObjVal! TaxKernel.K.«adults».name (.arr updated))).compress

/-- A declared director outside this implemented fact profile is incomplete,
not an assessed exemption. Existing missing-input diagnostics are preserved. -/
def coverage (input output : String) : String :=
  match Json.parse input, Json.parse output with
  | .ok j, .ok out =>
    let h := j.getObjValD TaxKernel.K.«household».name
    let year := TaxKernel.K.«year».int j
    if !(TaxKernel.K.«adults».arr h).any (fun a => declared a && !eligible year h a) then output else
    let missing := (TaxKernel.K.«uncomputedInputs».arr out).toList ++ [Json.str "nlWorkingControllingDirector"]
    let pit := ((out.getObjValD TaxKernel.K.«pit».name).setObjVal! TaxKernel.K.«assessmentStatus».name (Json.str "incomplete")).setObjVal!
      TaxKernel.K.«uncomputedInputs».name (toJson missing)
    ((((out.setObjVal! TaxKernel.K.«pit».name pit).setObjVal! TaxKernel.K.«assessmentStatus».name (Json.str "incomplete")).setObjVal!
      TaxKernel.K.«uncomputedInputs».name (toJson missing)).setObjVal! TaxKernel.K.«unsupported».name
      (toJson ((TaxKernel.K.«unsupported».arr out).toList ++ [Json.str "WetLB12a: declared director employment needs annual comparable/highest employee wages and the supported full-year single-employer controlling-director profile; other remuneration or insurance circumstances are uncomputed."]))).compress
  | _, _ => output

end NLTax.DirectorProfile
