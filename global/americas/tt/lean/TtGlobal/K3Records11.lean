import TaxKernel.Global2

/-!
# TT 11: Insurance premium tax (5120), generated (2026-11-23)

Kind `flat_on_base`, input `records`. (PwC WWTS Trinidad and Tobago, reviewed 2.6.2026).
2025: PwC WWTS Trinidad and Tobago (pages last reviewed 2.6.2026; significant developments: commercial asset levy and landlord business surcharge from 1.1.2026, animal-shelter deductions). Insurance premium tax 6 % on general insurance premiums (life, ship/aircraft, goods in transit, risks outside T&T and reinsurance excluded); hotel accommodation tax 10 % of the accommodation value; transaction tax 15 % on certain VAT-exempt financial services. 2025 incomplete; parameters for both years. Gambling taxes (Gambling (Gaming and Betting) Control Act 2021) not read. Buildable only where the line has insurance-premium or hotel spending.
2026: PwC WWTS Trinidad and Tobago (pages last reviewed 2.6.2026; significant developments: commercial asset levy and landlord business surcharge from 1.1.2026, animal-shelter deductions). Insurance premium tax 6 % on general insurance premiums (life, ship/aircraft, goods in transit, risks outside T&T and reinsurance excluded); hotel accommodation tax 10 % of the accommodation value; transaction tax 15 % on certain VAT-exempt financial services. 2025 incomplete; parameters for both years. Gambling taxes (Gambling (Gaming and Betting) Control Act 2021) not read. Buildable only where the line has insurance-premium or hotel spending.
Parameters:
* insurance premium tax (general insurance): 6 (2025) -> 6 (2026); Miscellaneous Taxes Act Part (insurance premium tax)

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace TtGlobal.K3Records11
open TaxKernel TaxKernel.Global

def name : String := "5120 Insurance premium tax (K3)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def levies25 : List RecordLevy :=
  [{ list := .documents, oecd := .goodsOther, tax := "Insurance premium tax", kinds := ["insurancePolicy"], conds := [.text "class" ["general"]], rate := { bands := [{ rateNum := 3 }], rateDen := 50 }, statute := "Miscellaneous Taxes Act (insurance premium tax): 6 % of general insurance premiums (life, ship and aircraft, goods in transit, risks outside Trinidad and Tobago and reinsurance excluded)" }]
def levies26 : List RecordLevy :=
  [{ list := .documents, oecd := .goodsOther, tax := "Insurance premium tax", kinds := ["insurancePolicy"], conds := [.text "class" ["general"]], rate := { bands := [{ rateNum := 3 }], rateDen := 50 }, statute := "Miscellaneous Taxes Act (insurance premium tax): 6 % of general insurance premiums (life, ship and aircraft, goods in transit, risks outside Trinidad and Tobago and reinsurance excluded)" }]

def family25 : Family := recordLevyFamily name levies25
def family26 : Family := recordLevyFamily name levies26
def notes25 (g : CanonGlobal) : List String := recordLevyNotes levies25 g
def notes26 (g : CanonGlobal) : List String := recordLevyNotes levies26 g

#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"insurancePolicy\",\"class\":\"general\",\"amount\":120000,\"date\":\"2025-02-01\"}]}") == [7200]
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"insurancePolicy\",\"class\":\"life\",\"amount\":90000,\"date\":\"2025-02-01\"}]}") == []
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}") == []
#guard (notes25 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}")).length == 0
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"insurancePolicy\",\"class\":\"general\",\"amount\":120000,\"date\":\"2026-02-01\"}]}") == [7200]
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"insurancePolicy\",\"class\":\"life\",\"amount\":90000,\"date\":\"2026-02-01\"}]}") == []
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}") == []
#guard (notes26 (gl "{\"id\":\"k3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}")).length == 0

end TtGlobal.K3Records11
