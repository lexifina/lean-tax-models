import HtGlobal.Model
import TaxKernel.Global2
import TaxKernel.WellFormed

/-!
# Haiti, key 2027 (fiscal year 2026-27, from 1.10.2026): Code fiscal 2026 payroll, property and transfer taxes (builder B15)

Research `y2026/research/ht.json` entries 5, 6, 15 (reviewer R16, A): Code fiscal (Décret, Le Moniteur Spécial 48-A of
30.9.2026, in force 1.10.2026; DGI PDF `research/src/ht/code_fiscal_2026.pdf`, the rate table of art. 274 read on the page
image). New taxes of the year in this key (the 2025 model and key 2026, fiscal year 2025-26, have none: the earlier texts
were not read, grade C).
* Art. 152: taxe sur la masse salariale, 3 % of all remuneration paid by public and private entities, payable by the
  employer monthly (embassies and consulates exempt).
* Arts. 270-275: contribution foncière des propriétés bâties (CFPB, communal): base the annual rental value (art. 271);
  for an owner-occupied property the highest of a reference value, a comparison value and 0.25 % of the market value as
  monthly rent (art. 272 5.: 3 % a year; reference and comparison values are not inputs: the 3 % floor is the base);
  art. 274: one rate on the whole base by band: to 50,000 G 6.6 %, to 100,000 7.7 %, to 150,000 8.8 %, to 200,000 9.9 %,
  above 11 %, minimum 1,000 G; reductions (art. 275: owner over 70 on the main home 60 %; new homes on a Haitian loan) and
  exemptions (art. 270) not in the input.
* Arts. 227, 229, 231, 236: transfer of immovable property for value: fixed duty 500 G plus 4 % proportional duty
  (minimum 500 G) on the higher of the price, an arm's-length market price and the reference value (taken: the price),
  and the transcription duty 1 % of the same base; payable by the new owner (art. 235).
Not modelled in this key: inheritances and gifts (art. 228, 231: 2 % / 4 % x 1.25-1.75; entry 12) and the annual vehicle
registration tax (art. 154; entry 10): listed.
-/

namespace HtGlobal.Y2027.CodeFiscal
open TaxKernel TaxKernel.Global AmerCommon

def cf : String := "Code fiscal (Le Moniteur Spécial 48-A, 30.9.2026; in force 1.10.2026)"

def tms : Contribution := { name := "Taxe sur la masse salariale", sched := Schedule.flat 300 }

-- provenance: property (well-formedness of the parameter record)
theorem tms_valid : TaxKernel.Contribution.wf tms = true := by decide
def payrollF : Family :=
  employerFamily "3000 Taxe sur la masse salariale (Code fiscal 2026)" [tms] (cf ++ " art. 152: 3 % of all remuneration paid, payable by the employer") (oecd := .payroll) (level := .central)

def cfpbTax : String := "Contribution foncière des propriétés bâties (CFPB)"
def cfpbRate : PropRate :=
  { bands := [{ upTo := 50000, rateNum := 66 }, { upTo := 100000, rateNum := 77 }, { upTo := 150000, rateNum := 88 },
              { upTo := 200000, rateNum := 99 }, { rateNum := 110 }], rateDen := 1000, whole := true, minimum := 1000 }

def levies : List PropertyLevy :=
  [{ tax := cfpbTax, base := .rentalValue, rate := cfpbRate, conds := [.ownerOccupied false],
     statute := cf ++ " arts. 271, 274: one rate on the whole annual rental value by band (6.6 % to 50,000 G ... 11 % above 200,000), minimum 1,000 G; exemptions (art. 270) not in the input" },
   { tax := cfpbTax, base := .marketValue, ratioNum := 3, ratioDen := 100, rate := cfpbRate, conds := [.ownerOccupied true],
     statute := cf ++ " arts. 272 5., 274: owner-occupied: base at least 0.25 % of the market value a month (3 % a year; reference and comparison values not inputs), rates as above; art. 275 reductions (owner over 70: 60 %; new homes on a Haitian loan) not in the input" }]

def regTax : String := "Droits d'enregistrement (mutation d'immeuble à titre onéreux)"
def trTax : String := "Droit de transcription"
def transfers : List TransferLevy :=
  [{ tax := regTax, base := .price, rate := { bands := [{ rateNum := 4, fixed := 500 }], rateDen := 100, whole := true, minimum := 1000 },
     statute := cf ++ " arts. 227, 229, 231 1. b.: fixed duty 500 G and 4 % on the higher of the price, an arm's-length market price and the reference value (the price taken), payable by the new owner (art. 235)" },
   { tax := trTax, base := .price, rate := { bands := [{ rateNum := 1 }], rateDen := 100 },
     statute := cf ++ " art. 236: transcription 1 % of the same base, payable by the new owner" },
   { tax := regTax, side := .seller,
     unpriced := some "a sale: the duties are payable by the new owner (art. 235); the seller's side is not charged" }]

def propertyF : Family := propertyLevyFamily "4100/4400 CFPB and transfer duties (Code fiscal 2026)" levies transfers

def families : List Family := [payrollF, propertyF]

def notes27 (g : CanonGlobal) : List String :=
  propertyLevyNotes levies transfers g
  ++ (if g.entity == .company then [] else
      ["4300 inheritances and gifts: proportional registration duty 2 % (movables) / 4 % (immovables) x 1.25-1.75 by relationship (Code fiscal 2026 arts. 228, 231): not modelled in this key",
       "5200 annual vehicle registration tax (Code fiscal 2026 art. 154, by cylinders and engine size): not modelled in this key"])

def t (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def hh (prop : String) : CanonGlobal :=
  t ("{\"id\":\"h\",\"year\":2027,\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40,\"wages\":600000}]}" ++
     (if prop == "" then "" else ",\"property\":" ++ prop) ++ "}")
def dues (g : CanonGlobal) : List Int := (propertyF.run [] g []).map (·.due)
-- CFPB: let at a rental value of 120,000 G: 8.8 % of the whole = 10,560; 40,000 G: 6.6 % = 2,640; 10,000 G: the minimum 1,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (hh "{\"rentalValue\":120000,\"ownerOccupied\":false}") == [10560]
#guard dues (hh "{\"rentalValue\":40000,\"ownerOccupied\":false}") == [2640]
#guard dues (hh "{\"rentalValue\":10000,\"ownerOccupied\":false}") == [1000]
-- owner-occupied, market value 5,000,000 G: base 150,000 (3 %): 8.8 % = 13,200
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (hh "{\"marketValue\":5000000,\"ownerOccupied\":true}") == [13200]
-- a purchase at 2,000,000 G (owner-occupied: CFPB on 60,000 at 7.7 % = 4,620): 500 + 80,000 = 80,500 and transcription 20,000
#guard dues (hh "{\"ownerOccupied\":true,\"marketValue\":2000000,\"transfers\":[{\"price\":2000000}]}") == [4620, 80500, 20000]
-- the payroll tax: 3 % of wages 600,000 = 18,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (payrollF.run [] (hh "") []).map (·.due) == [18000]
#guard dues (hh "") == []

/- Pins of the art. 274 bands (one rate on the whole rental value, per mille, rounded down) and the 1,000 G minimum:
50,000 x 6.6 % = 3,300; 50,001 x 7.7 % = 3,850.08 -> 3,850; 100,000 x 7.7 % = 7,700; 100,001 x 8.8 % = 8,800.09 -> 8,800;
150,000 x 8.8 % = 13,200; 150,001 x 9.9 % = 14,850.1 -> 14,850; 200,000 x 9.9 % = 19,800; 200,001 x 11 % = 22,000.11 -> 22,000;
15,151 x 6.6 % = 999.97 -> 999, raised to the minimum 1,000. -/
-- provenance: statute (Code fiscal of 30.9.2026 arts. 271, 274 as quoted in `levies`: 6.6 % to 50,000 G ... 11 % above 200,000, minimum 1,000 G)
#guard [50000, 50001, 100000, 100001, 150000, 150001, 200000, 200001, 15151].map cfpbRate.due
  == [3300, 3850, 7700, 8800, 13200, 14850, 19800, 22000, 1000]
/- Registration duty minimum (art. 231 1. b. as quoted in `transfers`): price 10,000 G: 500 + 4 % x 10,000 = 900, raised to
the 1,000 G minimum; price 123,457 G: 500 + 4,938.28 -> 500 + 4,938 = 5,438. -/
-- provenance: statute (Code fiscal of 30.9.2026 arts. 227, 229, 231 1. b. as quoted in `transfers`)
#guard [10000, 123457].map (transfers.head!.rate.due) == [1000, 5438]

end HtGlobal.Y2027.CodeFiscal
