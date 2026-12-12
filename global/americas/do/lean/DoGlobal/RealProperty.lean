import TaxKernel.Global2

/-! # DO: impuesto sobre transferencias inmobiliarias (Ley 288-04, 3 %), kernel 2.15.0 property facts

Kernel maintainer K2b, 2026-11-23 (research DO 18, reviewer R12; grade B). Source (secondary): PwC Worldwide Tax Summaries,
Dominican Republic, Corporate - Other taxes, reviewed 25.8.2026, after Ley 30-26 (y2026/research/src/do/r10/
pwc_corporate_other-taxes.txt): "The Real Property Transfer Tax is assessed at a basic rate of 3% on any transfer of
ownership of real estate." Ley 288-04 art. 20 itself was not read; dominican-republic-law has no 2025-26 commit on it and
Ley 30-26 does not touch it (reviewer R12): the same rule in 2025 and 2026.

Input (`"property"`, API.md §4e.17): `transfers[]` (`price`) and `assessedValue` (the DGII appraisal: the higher of the
two is taxed). Booked to the buyer; who bears the tax (the law's taxpayer clause) is not read, listed for a sale.

2025 fix (builder B15, 2026-11-23, FINDINGS DO 2025-FIX-B15; research do 9, reviewer R16, B): the Impuesto al Patrimonio
Inmobiliario (IPI, Ley 18-88 as amended by Ley 288-04 and Ley 253-12; 4100): individuals pay 1 % of the value of their
real property above an exempt amount indexed each year, DOP 10,190,833 for 2025 (Deloitte Dominican Republic Highlights
2025, January 2025: "real estate tax is imposed on real property valued at more than DOP 10,190,833, with a 1% rate
applied on the excess"); companies do not pay it (their asset tax is the minimum income tax). Base: `assessedValue`
(the DGII valuation) of the one property the line gives; the sum over several properties and the exemptions
(agricultural land and others, not read) are not modelled (listed in the statute). -/

namespace DoGlobal.RealProperty
open TaxKernel TaxKernel.Global

def name : String := "4400 impuesto sobre transferencias inmobiliarias (Ley 288-04)"

def trTax : String := "Impuesto sobre transferencias inmobiliarias (Ley 288-04)"

def ipiTax : String := "Impuesto al Patrimonio Inmobiliario (IPI)"

/-- IPI with the year's exempt amount (individuals; 1 % of the DGII value above it). -/
def ipi (exempt : Int) (st : String) : PropertyLevy :=
  { tax := ipiTax, base := .assessedValue, exempt := exempt, rate := { bands := [{ rateNum := 1 }], rateDen := 100 },
    entity := some .household, level := .central, statute := st }

def levies : List PropertyLevy :=
  [ipi 10190833 "Ley 18-88 (IPI) as amended by Ley 288-04 and Ley 253-12: 1 % of the DGII value of the individual's real property above DOP 10,190,833 (2025 indexed exempt amount; Deloitte DR Highlights 2025); the sum over several properties and the exemptions (agricultural land and others) not modelled"]

def transfers : List TransferLevy :=
  [{ tax := trTax, base := .priceOr [.assessedValue], rate := { bands := [{ rateNum := 3 }], rateDen := 100 },
     statute := "Ley 288-04 art. 20: 3 % on any transfer of ownership of real estate, on the price or the DGII appraisal, whichever is higher (PwC WWTS Dominican Republic, reviewed 25.8.2026; law text not read); booked to the buyer" },
   { tax := trTax, side := .seller,
     unpriced := some "who bears the tax (Ley 288-04's taxpayer clause) is not read: the model books it to the buyer" }]

def family : Family := propertyLevyFamily name levies transfers

def notes (g : CanonGlobal) : List String := propertyLevyNotes levies transfers g

def t (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def hh (y : Nat) (prop : String) : CanonGlobal :=
  t ("{\"id\":\"h\",\"year\":" ++ toString y ++ ",\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40}]}" ++
     (if prop == "" then "" else ",\"property\":" ++ prop) ++ "}")
def dues (g : CanonGlobal) : List Int := (family.run [] g []).map (·.due)
-- 3 % of the higher of price 10 000 000 and appraisal 8 000 000 (or 12 000 000)
-- B15: the IPI charge comes first (0 below the exempt amount), then the transfer tax
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (hh 2025 "{\"assessedValue\":8000000,\"transfers\":[{\"price\":10000000,\"date\":\"2025-04-01\"}]}") == [0, 300000]
#guard dues (hh 2026 "{\"assessedValue\":12000000,\"transfers\":[{\"price\":10000000}]}") == [18091, 360000]
#guard dues (hh 2025 "{\"transfers\":[{\"price\":10000000}]}") == []
#guard dues (hh 2025 "{\"assessedValue\":8000000,\"transfers\":[{\"price\":10000000,\"role\":\"seller\"}]}") == [0]
#guard (notes (hh 2025 "{\"assessedValue\":8000000,\"transfers\":[{\"price\":10000000,\"role\":\"seller\"}]}")).length == 1
#guard dues (hh 2025 "") == []
#guard (notes (hh 2025 "")).length == 2
-- B15, IPI 2025: 1 % of (20,000,000 - 10,190,833) = 98,091; at the exempt amount 0; a company pays none
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (hh 2025 "{\"assessedValue\":20000000}") == [98091]
#guard dues (hh 2025 "{\"assessedValue\":10190833}") == [0]
#guard dues (t "{\"id\":\"c\",\"entity\":\"company\",\"year\":2025,\"company\":{\"profit\":1},\"property\":{\"assessedValue\":20000000}}") == []

end DoGlobal.RealProperty
