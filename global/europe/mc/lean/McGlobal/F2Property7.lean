import TaxKernel.Global2

/-!
# MC 7: Droits d'enregistrement (mutations immobilières) (4400), generated (2026-11-23)

Kind `flat_on_base`, input `property`.
2025: Registration duty on sales of real estate (Loi n. 1.381 of 19.6.2011), Government of Monaco Mon Service Public page as captured 10.9.2025 (last updated 25/03/2024) and as served 23.11.2026 (last updated 28/07/2026), same text: 4.5 % of the price when the buyer meets the legal transparency criteria (natural persons and transparent companies), otherwise 7.5 %; land publication a fixed EUR 10 (1 % when the transfer bears VAT). The buyer pays. Inputs: transfers[].price, buyerType (individual: 4.5 %; opaque company: 7.5 %).
2026: Registration duty on sales of real estate (Loi n. 1.381 of 19.6.2011), Government of Monaco Mon Service Public page as captured 10.9.2025 (last updated 25/03/2024) and as served 23.11.2026 (last updated 28/07/2026), same text: 4.5 % of the price when the buyer meets the legal transparency criteria (natural persons and transparent companies), otherwise 7.5 %; land publication a fixed EUR 10 (1 % when the transfer bears VAT). The buyer pays. Inputs: transfers[].price, buyerType (individual: 4.5 %; opaque company: 7.5 %).
Parameters:
* registration duty on real-estate sales, buyer meeting the transparency criteria (individuals): 4.5 (2025) -> 4.5 (2026); 
* registration duty on real-estate sales, other buyers: None (2025) -> None (2026); 

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace McGlobal.F2Property7
open TaxKernel TaxKernel.Global

def name : String := "4400 Droits d'enregistrement (mutations immobilières) (F2)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def levies25 : List PropertyLevy :=
  []
def levies26 : List PropertyLevy :=
  []
def transfers25 : List TransferLevy :=
  [{ tax := "Droits d'enregistrement (mutations immobilières)", entity := some .household, rate := { bands := [{ rateNum := 9 }], rateDen := 200 }, statute := "Loi n. 1.381 du 19.6.2011 (droits d'enregistrement sur les mutations immobilières): 4.5 % (natural persons and transparent companies)" },
   { tax := "Droits d'enregistrement (mutations immobilières)", entity := some .company, unpriced := some "a company pays 4.5 % when it meets the transparency criteria, else 7.5 %: the criteria are not an input", statute := "Loi n. 1.381 du 19.6.2011 (droits d'enregistrement sur les mutations immobilières): 4.5 % (transparent companies) or 7.5 % (other buyers)" }]
def transfers26 : List TransferLevy :=
  [{ tax := "Droits d'enregistrement (mutations immobilières)", entity := some .household, rate := { bands := [{ rateNum := 9 }], rateDen := 200 }, statute := "Loi n. 1.381 du 19.6.2011 (droits d'enregistrement sur les mutations immobilières): 4.5 % (natural persons and transparent companies)" },
   { tax := "Droits d'enregistrement (mutations immobilières)", entity := some .company, unpriced := some "a company pays 4.5 % when it meets the transparency criteria, else 7.5 %: the criteria are not an input", statute := "Loi n. 1.381 du 19.6.2011 (droits d'enregistrement sur les mutations immobilières): 4.5 % (transparent companies) or 7.5 % (other buyers)" }]

def family25 : Family := propertyLevyFamily name levies25 transfers25
def family26 : Family := propertyLevyFamily name levies26 transfers26
def notes25 (g : CanonGlobal) : List String := propertyLevyNotes levies25 transfers25 g
def notes26 (g : CanonGlobal) : List String := propertyLevyNotes levies26 transfers26 g

#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2025-06-01\"}]}}") == [45000]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2025-06-01\"}]}}") == [45000]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2026-06-01\"}]}}") == [45000]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2026-06-01\"}]}}") == [45000]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1

end McGlobal.F2Property7
