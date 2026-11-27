-- DOC
**Netherlands.** Wet LB 1964 art. 31a(8), Uitvoeringsbesluit loonbelasting 1965 arts. 10e-10ei,
and Handboek Loonheffingen 2025/2026 (October editions), section 19.4.3. Both dated article 10eb(1) texts require
taxable annual wages strictly above the norm. Within the integer-euro component, the selected allowance leaves
at least one euro above that norm. Annual figures and source hashes: owners/NL/INBOUND_REVIEW.md.
The existing selection is incomplete: two years of non-residence does not establish the more-than-150-km test
for more than two thirds of the preceding 24 months, and application does not establish a qualifying decision.
The ordinary entry gate does not calculate lower partial allowances. Master/research exceptions, exact employment
periods, wage composition, prior-presence reductions, and the 2025 WNT transition are not represented here.
Disposals: the holding period (`heldMonths`) and the year acquired are counted from `acquisitionDate` to the date of sale, for the model's own holding-period rules.
-- RULES
-- Ub LB art. 10eb(1): 2025 "meer bedraagt dan € 46.660"; 2026 "meer bedraagt dan € 48.013".
def norm (yr : String) : Int := if yr == "2026" then 48013 else 46660
-- Handboek 19.4.3: "Voor 2025 bedraagt de WNT-norm € 246.000"; 2026: "€ 262.000".
def wnt (yr : String) : Int := if yr == "2026" then 262000 else 246000
def rules (yr : String) : Rules :=
  { inbound := [
      { name := "30 %-regeling (Uitvoeringsbesluit LB 1965 art. 10e)",
        statute := s!"Wet LB 1964 art. 31a lid 2 sub e; Uitvoeringsbesluit LB 1965 art. 10e-10ec: 30 % of the wage (of at most EUR {wnt yr}) free for 60 months; taxable wage above EUR {norm yr}; recruited from abroad; joint request",
        years := 5, minAbsent := 2, election := true, minWages := norm yr * 10 / 7,
        part := fun w _ => min (mulBp (min w (wnt yr)) 3000) (max 0 (w - norm yr - 1)) }] }
