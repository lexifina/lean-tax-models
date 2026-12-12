import AgGlobal.Pit
import TaxKernel.WellFormed

/-!
# Antigua and Barbuda 2025 and 2026: Antigua and Barbuda Sales Tax (ABST, 5111); excise grade C

Sources (laws.gov.ag, fetched 2026-11-21; `ag/law/`): ABST Act 2006 No. 5 of 2006 (scanned; OCR `abst_2006.ocr.txt`),
Amendment Acts No. 15 of 2011, 11 of 2012, 37 of 2017, 30 of 2018, 32 of 2019, 1 of 2024; Revenue (Miscellaneous
Provisions) Acts 13 of 2023 and 5 of 2024. Act 13 of 2023 s. 2(a) substitutes 17 for 14 in s. 8(3)(b),
and s. 2(b) substitutes 17 for 15 in s. 8(3)(d). No
consolidation: grade B.
* **s. 8 (3)**: "(a) if the supply or import is zero-rated, zero per cent; (b) if the supply is taxable because, under
  paragraph (2) of Schedule 4, the supplier chooses not to treat the supply as exempt under item 6 or 7 ... [rate];
  ... (d) in any other case, 15 per cent." Para (b) was 10.5 % (2006), "13 per cent" (Act 30 of 2018) and "14 per cent"
  (Act 32 of 2019), then "17 (seventeen)" (Act 13 of 2023 s. 2(a), in force 2025 and 2026).
  Section 8(3)(d): "in any other case"; Act 13 of 2023 s. 2(b) substitutes "17 (seventeen)" for 15.
  Schedule 4 para (2): hotel accommodation is not exempt for the first 45 days of a stay; taxable hotel supplies bear 17 %.
* **Schedule 3 (zero rated)**: 1 food "of a kind specified in the Regulations"; 3 (a) "electricity provided to residential
  premises for domestic use"; 4 "water"; 5 fuel.
* **Schedule 4 (exempt)**: 1 financial services; 7 residential accommodation; 9 "transportation of passengers by land,
  sea, or air within" the State; 10 education services; 11 medical services; 13 "prescription medicines".
* Food read as zero rated (only kinds listed in the Regulations: lower bound, flagged). The 2023 Revenue
  (Miscellaneous Provisions) Act changes both ABST rates; the 2024 Act does not change them.
-/

namespace AgGlobal.Consumption
open TaxKernel TaxKernel.Global AmerCommon AgGlobal

def vat : Vat :=
  -- ABST Act 2006 s. 8(3)(b),(d), Revenue (Miscellaneous Provisions) Act 13/2023 s. 2:
  -- "deleting the figure 14 (fourteen) and substituting the figure 17 (seventeen)";
  -- "deleting the figure 15 (fifteen) and substituting the figure 17 (seventeen)".
  -- Official Gazette 29 December 2023; laws.gov.ag/wp-content/uploads/2024/02/No.-13-of-2023-Revenue-Miscellaneous-Provision-Act-2023.pdf
  -- Held ag/law/revmisc_2023.pdf SHA256 d33bdf98fb79bf933fb1c7e690d152be4e3c259135f072da54febfa2d5ea2483.
  { name := "Antigua and Barbuda Sales Tax", standard := 1700, reduced := 1700,
    classOf := fun gd => match gd with
      | .food | .electricity | .water | .petrol | .diesel => .zero
      | .hotels => .reduced
      | .financial | .insurance | .rent | .transport | .education | .health | .medicines => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "ABST Act 2006 s. 8 (3) (d) 17 %, (b) 17 % (Act 13 of 2023 s. 2 (a), (b); taxable accommodation under Sched. 4 para (2)); Sched. 3 items 1, 3 (a), 4, 5 (zero); Sched. 4 items 1, 7, 9, 10, 11, 13 (exempt)"

def vatF : Family := vatFamily "Antigua and Barbuda Sales Tax" vat vatStatute .vat .central

def families : List Family := [vatF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.consumption.any fun s => s.good == .food) "food: zero rated only for the kinds specified in the ABST Regulations; other food 17 % under s. 8(3)(d), amended by Act 13/2023 s. 2 (lower bound)"
  ++ when (g.consumption.any fun s => s.good == .medicines) "medicines: only prescription medicines are exempt (Sched. 4 item 13); all read as exempt"
  ++ when (g.consumption.any fun s => s.good == .cigarettes || s.good == .tobaccoOther || s.good == .beer || s.good == .wine || s.good == .spirits) "excise and consumption taxes on alcohol and tobacco (incl. the 10 % additional excise tax of Act 13 of 2023) not modelled"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 1170 } == 170
#guard vat.embedded { good := .hotels, amount := 1170 } == 170
#guard vat.embedded { good := .water, amount := 1150 } == 0

end AgGlobal.Consumption
