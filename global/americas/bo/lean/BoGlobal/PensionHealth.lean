import TaxKernel.World

/-!
National Bolivia, 2025 and 2026: health deductions from received SIP pensions.
Ley 065 arts. 60 I and 67 I require the health deduction, not income tax.
Official APS text updated November 2019:
https://www.aps.gob.bo/documentos/webdocs/DJ/normativa/pensiones/PRINCIPALES/Ley_065.pdf
SHA256 1b76e8df5c8378b81d6cb13d76764772d1d0be8f14d3091a87ce4f30e9e9c2ce.
D.S. 822, 16 March 2011, art. 32 I: "descuento del tres por ciento (3%) para salud".
https://www.aps.gob.bo/documentos/webdocs/DJ/normativa/pensiones/PRINCIPALES/DS_822.pdf
SHA256 d1c100f96836262d5f6c3573e1971788ea77afbb42c7781af6ba2ec496391613.
Art. 32 expressly saves D.S. 24668 art. 8, 21 June 1997: "retención del cinco
por ciento (5%) de la pensión mensual" for COSSMIL. Official APS published copy:
https://www.aps.gob.bo/documentos/webdocs/DJ/normativa/pensiones/PRINCIPALES/DS_24668.pdf
SHA256 d688bae3f36917a95e7b871fc00f40f5f4aaf9b0fd1696ce6ac081fe7e76fa33.
These percentages are fixed, not annual indexed amounts; both rule years use them.
Default: one ordinary SIP pension per adult, annual received amount. Multiple
benefits require a qualified boPensionHealthBase or boPensionHealthContribution:
art. 32 IV/V: "únicamente por el beneficio del monto mayor" for the same person;
with simultaneous minimum withdrawals, only the pension/payment is charged.
Art. 33 requires a request and EGS coverage "como afiliado titular"; a certified
boPensionHealthNoDiscount marks this, not wages alone. boPensionNonSIP excludes
other benefit types. Art. 129 a): "No se aplicará el descuento por concepto de
salud" to the separately identified Gran Invalidez supplement; the qualified base
must exclude it. These qualifications and mixed COSSMIL/ordinary benefit shares
are inputs, not inferred. Remittance dates and the waiver procedure are not modeled.
boPensionHealthContribution supplies a qualified annual deduction; a supplied
boPensionHealthAlreadyIncluded identifies its part already in other supplied
contribution totals, preventing a second charge of that part.
-/

namespace BoGlobal
open TaxKernel

def pensionHealthAdditional (c : HouseholdLine) : Int :=
  let computed :=
    match c.int? "boPensionHealthContribution" with
    | some x => pos x
    | none =>
      if (c.bool? "boPensionNonSIP").getD false ||
          (c.bool? "boPensionHealthNoDiscount").getD false then 0 else
        -- D.S. 24668 art. 8: "cinco por ciento (5%)"; D.S. 822 art. 32 I:
        -- "tres por ciento (3%)". Fixed rates on both 2025 and 2026 keys.
        let rate : Int := if (c.bool? "boPensionCossmil").getD false then 500 else 300
        let gross := sumInts (c.adults.map fun a => pos a.pension)
        match c.int? "boPensionHealthBase" with
        | some b => divR .halfUp (min (pos b) gross * rate) BP
        | none => sumInts (c.adults.map fun a => divR .halfUp (pos a.pension * rate) BP)
  let supplied := pos ((c.int? "boEmployeeContrib").getD 0) +
    pos ((c.int? "boIndependentContrib").getD 0)
  let included := min supplied (pos ((c.int? "boPensionHealthAlreadyIncluded").getD 0))
  pos (computed - included)

-- provenance: statute (D.S. 822 art. 32 I: "descuento del tres por ciento (3%) para salud"; pension 123457*3 % = 3703.71 -> 3704 (half up); D.S. 24668 art. 8: "retención del cinco por ciento (5%) de la pensión mensual" (COSSMIL): 123457*5 % = 6172.85 -> 6173; fixed rates in force 2026)
def o2dPensionLine (cossmil : Bool) : HouseholdLine :=
  { id := "o2d", year := 2026, adults := [({ pension := 123457 } : Adult)],
    raw := if cossmil then Lean.Json.mkObj [("boPensionCossmil", Lean.Json.bool true)] else Lean.Json.null }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard pensionHealthAdditional (o2dPensionLine false) == 3704
#guard pensionHealthAdditional (o2dPensionLine true) == 6173

end BoGlobal
