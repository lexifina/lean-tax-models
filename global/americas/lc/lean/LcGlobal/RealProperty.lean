import TaxKernel.Global2

/-! # LC: property tax (Land and House Tax Act) and stamp duty on conveyances of immovable property, kernel 2.15.0
property facts

Act 19/2024 s. 2, Cap. 15.13 s. 7(1)(l): “for years 2017, 2018, 2019, 2020, 2021, 2022, 2023,
2024 and 2025, residential property”. Act 25/2025 s. 2 replaces the list with “2024, 2025 and 2026” at its end.
Residential property is exempt in both model years. Commercial property and stamp duty below retain their prior rules.
Source for those retained rules (secondary): PwC Worldwide Tax
Summaries, Saint Lucia, Corporate - Other taxes, reviewed 12.10.2026, significant developments only the tax amnesty
(y2026/research/src/lc/r12/pwc_corporate_other-taxes.txt):
* "Commercial property tax is assessed annually at 0.4% of the open market value of the property ... All new commercial
  properties completed after 1 April 2001 can benefit from a three-year exemption";
* stamp duty, "Conveyance or sale of immovable property (resident or non-resident purchaser): 2%"; vendor: non-resident
  10 %, resident XCD 50,000 to 75,000 2.5 %, 75,001 to 150,000 3.5 %, 150,001 and over 5 % (the band's rate on the whole
  price).
The base Acts for commercial property and stamp duty were not read.

Inputs (`"property"`, API.md §4e.17): `use` (residential exempt, commercial 0,4 %; other uses not read), `marketValue`,
`transfers[]` (`price`, `role`). The entity is taken as resident (the non-resident vendor's 10 % is not applied); the
vendor's duty below XCD 50,000 and the three-year exemption of new commercial property are not read, listed. -/

namespace LcGlobal.RealProperty
open TaxKernel TaxKernel.Global

def name : String := "4100/4400 property tax and stamp duty on conveyances (Land and House Tax Act, Stamp Duty Act)"

def ptTax : String := "Property tax (Land and House Tax Act)"
def ptSrc : String := "Land and House Tax Act (PwC WWTS Saint Lucia, reviewed 12.10.2026; Act not read)"

def commercial : PropertyLevy :=
  { tax := ptTax, base := .marketValue, conds := [.use [.commercial]], level := .central,
    rate := { bands := [{ rateNum := 40 }], rateDen := 10000 }, statute := "commercial property: 0,4 % of the open market value a year; " ++ ptSrc }

def levies : List PropertyLevy :=
  [commercial,
   { tax := ptTax, conds := [.use [.industrial, .agricultural, .vacant]], level := .central,
     unpriced := some "the rate for industrial and agricultural property and vacant land is not read" }]

def residentialExemption (g : CanonGlobal) : List Charge :=
  if (g.year == 2025 || g.year == 2026) && readPropUse g.raw == .text "residential" then
    let marketValue := match readPropNum g.raw .marketValue with
      | .num value => value
      | _ => 0
    let amendment := if g.year == 2026 then "Act 25/2025 s. 2" else "Act 19/2024 s. 2"
    [charge .propertyRecurrent ptTax marketValue (fun _ => 0) (fun _ => 0) (event := "property")
      (statute := s!"Land and House Tax Act, Cap. 15.13 s. 7(1)(l), {amendment}: residential property exempt for {g.year}")]
  else []

def sdTax : String := "Stamp duty on conveyance of immovable property"
def sdSrc : String := "Stamp Duty Act Schedule (PwC WWTS Saint Lucia, reviewed 12.10.2026; Act not read)"

def transfers : List TransferLevy :=
  [{ tax := sdTax ++ " (purchaser)", rate := { bands := [{ rateNum := 2 }], rateDen := 100 },
     statute := "purchaser, resident or non-resident: 2 % of the price; " ++ sdSrc },
   { tax := sdTax ++ " (vendor)", side := .seller, conds := [.priceAbove 49999],
     rate := { bands := [{ upTo := 75000, rateNum := 25 }, { upTo := 150000, rateNum := 35 }, { rateNum := 50 }], rateDen := 1000, whole := true },
     statute := "resident vendor: XCD 50 000 to 75 000 2,5 %, to 150 000 3,5 %, above 5 % of the whole price; the entity is taken as resident (non-resident vendor 10 % not applied); " ++ sdSrc },
   { tax := sdTax ++ " (vendor)", side := .seller, conds := [.priceAtMost 49999],
     unpriced := some "the resident vendor's duty on a price below XCD 50 000 is not read" }]

def family : Family :=
  { propertyLevyFamily name levies transfers with
    run := fun _ g _ => residentialExemption g ++ propertyLevyCharges levies transfers g }

def notes (g : CanonGlobal) : List String :=
  propertyLevyNotes levies transfers g ++
  (if (commercial.charges g).isEmpty then [] else
    ["Property tax (LC): the three-year exemption of new commercial property completed after 1 April 2001 is not applied (an upper bound)"])

def t (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def hh (y : Nat) (prop : String) : CanonGlobal :=
  t ("{\"id\":\"h\",\"year\":" ++ toString y ++ ",\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40}]}" ++
     (if prop == "" then "" else ",\"property\":" ++ prop) ++ "}")
def dues (g : CanonGlobal) : List Int := (family.run [] g []).map (·.due)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (hh 2025 "{\"marketValue\":1000000,\"use\":\"residential\"}") == [0]
#guard dues (hh 2026 "{\"use\":\"residential\"}") == [0]
#guard dues (hh 2026 "{\"marketValue\":1000000,\"use\":\"commercial\"}") == [4000]
#guard (notes (hh 2026 "{\"marketValue\":1000000,\"use\":\"commercial\"}")).length == 3
#guard dues (hh 2025 "{\"marketValue\":1000000,\"use\":\"industrial\"}") == []
-- purchaser 2 % of 500 000; vendor at 60 000, 75 000, 100 000, 150 000, 200 000; below 50 000 listed
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (hh 2025 "{\"transfers\":[{\"price\":500000,\"date\":\"2025-05-01\"}]}") == [10000]
#guard dues (hh 2025 "{\"transfers\":[{\"price\":60000,\"role\":\"seller\"},{\"price\":75000,\"role\":\"seller\"},{\"price\":100000,\"role\":\"seller\"},{\"price\":150000,\"role\":\"seller\"},{\"price\":200000,\"role\":\"seller\"}]}") == [1500, 1875, 3500, 5250, 10000]
#guard dues (hh 2026 "{\"transfers\":[{\"price\":40000,\"role\":\"seller\"}]}") == []
#guard (notes (hh 2026 "{\"transfers\":[{\"price\":40000,\"role\":\"seller\"}]}")).length == 2
#guard dues (hh 2025 "") == []
#guard (notes (hh 2025 "")).length == 3

end LcGlobal.RealProperty
