import TaxKernel.Global2

/-!
# PK 1: Tax on capital gains on listed securities (s. 37A) (1100), generated (2026-11-23)

Kind `table_by_class`, input `attr`. (2026-11-23): PwC Pakistan individual income determination, 4.8.2025 capture and 24.8.2026.
2025: RW2: both years from PwC Pakistan: the 2025 capture (reviewed 4.8.2025, research/src/pk/r21/pwc25_individual_income-determination.txt) and the 2026 page (reviewed 24.8.2026, after Finance Act 2026). Interest of an individual (total up to PKR 5 m a year) is final tax at 20 % from a bank or financial institution and 15 % from others; above PKR 5 m slab rates. Listed securities acquired on or after 1.7.2024: 15 % for an active taxpayer (otherwise slab rates, minimum 15 %); acquired 1.7.2022 to 30.6.2024: 15 / 12.5 / 10 / 7.5 / 5 / 2.5 / 0 % by years held (under 1, 1-2, 2-3, 3-4, 4-5, 5-6, over 6); acquired on or before 30.6.2022: 12.5 %; before 1.7.2013: 0 %. These are unchanged by the Finance Act 2026 apart from the debt-securities rate (15 % to 20 % from 1.7.2026, param kept from the earlier row). Same in the 2025 and 2026 fiscal years.
2026: RW2: both years from PwC Pakistan: the 2025 capture (reviewed 4.8.2025, research/src/pk/r21/pwc25_individual_income-determination.txt) and the 2026 page (reviewed 24.8.2026, after Finance Act 2026). Interest of an individual (total up to PKR 5 m a year) is final tax at 20 % from a bank or financial institution and 15 % from others; above PKR 5 m slab rates. Listed securities acquired on or after 1.7.2024: 15 % for an active taxpayer (otherwise slab rates, minimum 15 %); acquired 1.7.2022 to 30.6.2024: 15 / 12.5 / 10 / 7.5 / 5 / 2.5 / 0 % by years held (under 1, 1-2, 2-3, 3-4, 4-5, 5-6, over 6); acquired on or before 30.6.2022: 12.5 %; before 1.7.2013: 0 %. These are unchanged by the Finance Act 2026 apart from the debt-securities rate (15 % to 20 % from 1.7.2026, param kept from the earlier row). Same in the 2025 and 2026 fiscal years.
Parameters:
* s. 37A rates on listed securities: 15 % / held-years table / 12.5 % / 0 % by acquisition date (2025) -> 15 % / held-years table / 12.5 % / 0 % by acquisition date (2026); ITO 2001 s. 37A, Division VII

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace PkGlobal.K4Attr1
open TaxKernel TaxKernel.Global

def name : String := "1100 Tax on capital gains on listed securities (s. 37A) (K4)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def levies25 : List DisposalAttrLevy :=
  [{ oecd := .pit, tax := "Tax on capital gains on listed securities (s. 37A)", kinds := [.listedShares], acquiredFrom := "2024-07-01", rateNum := 15, statute := "ITO 2001 s. 37A, First Schedule Part I Division VII (as amended to the Finance Act 2026), an active taxpayer: securities acquired on or after 1.7.2024, 15 %" },
   { oecd := .pit, tax := "Tax on capital gains on listed securities (s. 37A)", kinds := [.listedShares], acquiredFrom := "2022-07-01", acquiredTo := "2024-07-01", heldRates := [(0, 150), (1, 125), (2, 100), (3, 75), (4, 50), (5, 25), (6, 0)], rateDen := 1000, statute := "ITO 2001 s. 37A, First Schedule Part I Division VII (as amended to the Finance Act 2026), an active taxpayer: securities acquired 1.7.2022-30.6.2024: 15 % held under a year, 12.5 % 1-2 years, 10 % 2-3, 7.5 % 3-4, 5 % 4-5, 2.5 % 5-6, 0 % over 6 years" },
   { oecd := .pit, tax := "Tax on capital gains on listed securities (s. 37A)", kinds := [.listedShares], acquiredFrom := "2013-07-01", acquiredTo := "2022-07-01", rateNum := 125, rateDen := 1000, statute := "ITO 2001 s. 37A, First Schedule Part I Division VII (as amended to the Finance Act 2026), an active taxpayer: securities acquired 1.7.2013-30.6.2022, 12.5 %" },
   { oecd := .pit, tax := "Tax on capital gains on listed securities (s. 37A)", kinds := [.listedShares], acquiredTo := "2013-07-01", rateNum := 0, statute := "ITO 2001 s. 37A, First Schedule Part I Division VII (as amended to the Finance Act 2026), an active taxpayer: securities acquired before 1.7.2013, 0 %" },
   { oecd := .pit, tax := "Tax on capital gains on listed securities (s. 37A)", kinds := [.bonds], unpriced := some "whether a debt security was settled through NCCPL is not an input (gains not settled through NCCPL: 15 %, 20 % from 1.7.2026)", statute := "ITO 2001 s. 37A, First Schedule Part I Division VII (as amended to the Finance Act 2026), an active taxpayer: debt securities" }]

def family25 : Family := { disposalAttrFamily name levies25 with name := name }
def notes25 (g : CanonGlobal) : List String := disposalAttrNotes levies25 g

def levies26 : List DisposalAttrLevy :=
  [{ oecd := .pit, tax := "Tax on capital gains on listed securities (s. 37A)", kinds := [.listedShares], acquiredFrom := "2024-07-01", rateNum := 15, statute := "ITO 2001 s. 37A, First Schedule Part I Division VII (as amended to the Finance Act 2026), an active taxpayer: securities acquired on or after 1.7.2024, 15 %" },
   { oecd := .pit, tax := "Tax on capital gains on listed securities (s. 37A)", kinds := [.listedShares], acquiredFrom := "2022-07-01", acquiredTo := "2024-07-01", heldRates := [(0, 150), (1, 125), (2, 100), (3, 75), (4, 50), (5, 25), (6, 0)], rateDen := 1000, statute := "ITO 2001 s. 37A, First Schedule Part I Division VII (as amended to the Finance Act 2026), an active taxpayer: securities acquired 1.7.2022-30.6.2024: 15 % held under a year, 12.5 % 1-2 years, 10 % 2-3, 7.5 % 3-4, 5 % 4-5, 2.5 % 5-6, 0 % over 6 years" },
   { oecd := .pit, tax := "Tax on capital gains on listed securities (s. 37A)", kinds := [.listedShares], acquiredFrom := "2013-07-01", acquiredTo := "2022-07-01", rateNum := 125, rateDen := 1000, statute := "ITO 2001 s. 37A, First Schedule Part I Division VII (as amended to the Finance Act 2026), an active taxpayer: securities acquired 1.7.2013-30.6.2022, 12.5 %" },
   { oecd := .pit, tax := "Tax on capital gains on listed securities (s. 37A)", kinds := [.listedShares], acquiredTo := "2013-07-01", rateNum := 0, statute := "ITO 2001 s. 37A, First Schedule Part I Division VII (as amended to the Finance Act 2026), an active taxpayer: securities acquired before 1.7.2013, 0 %" },
   { oecd := .pit, tax := "Tax on capital gains on listed securities (s. 37A)", kinds := [.bonds], unpriced := some "whether a debt security was settled through NCCPL is not an input (gains not settled through NCCPL: 15 %, 20 % from 1.7.2026)", statute := "ITO 2001 s. 37A, First Schedule Part I Division VII (as amended to the Finance Act 2026), an active taxpayer: debt securities" }]

def family26 : Family := { disposalAttrFamily name levies26 with name := name }
def notes26 (g : CanonGlobal) : List String := disposalAttrNotes levies26 g

#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":1000000,\"cost\":600000,\"date\":\"2025-10-01\",\"listed\":true,\"acquired\":\"2024-09-01\"}]}") == [60000]
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":1000000,\"cost\":600000,\"date\":\"2025-10-01\",\"listed\":true,\"acquired\":\"2024-09-01\"}]}") == [60000]
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":1000000,\"cost\":600000,\"date\":\"2025-10-01\",\"listed\":true,\"acquired\":\"2023-01-15\"}]}") == [40000]
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":1000000,\"cost\":600000,\"date\":\"2025-10-01\",\"listed\":true,\"acquired\":\"2023-01-15\"}]}") == [40000]
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":1000000,\"cost\":600000,\"date\":\"2025-10-01\",\"listed\":true,\"acquired\":\"2023-11-15\"}]}") == [50000]
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":1000000,\"cost\":600000,\"date\":\"2025-10-01\",\"listed\":true,\"acquired\":\"2023-11-15\"}]}") == [50000]
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":1000000,\"cost\":600000,\"date\":\"2025-10-01\",\"listed\":true,\"acquired\":\"2020-05-01\"}]}") == [50000]
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":1000000,\"cost\":600000,\"date\":\"2025-10-01\",\"listed\":true,\"acquired\":\"2020-05-01\"}]}") == [50000]
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":1000000,\"cost\":600000,\"date\":\"2025-10-01\",\"listed\":true,\"acquired\":\"2010-01-01\"}]}") == [0]
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":1000000,\"cost\":600000,\"date\":\"2025-10-01\",\"listed\":true,\"acquired\":\"2010-01-01\"}]}") == [0]
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":500000,\"cost\":600000,\"date\":\"2025-10-01\",\"listed\":true,\"acquired\":\"2016-03-01\"}]}") == [0]
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":500000,\"cost\":600000,\"date\":\"2025-10-01\",\"listed\":true,\"acquired\":\"2016-03-01\"}]}") == [0]
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":1000000,\"cost\":600000,\"date\":\"2025-10-01\",\"listed\":true}]}") == []
#guard (notes25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":1000000,\"cost\":600000,\"date\":\"2025-10-01\",\"listed\":true}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":1000000,\"cost\":600000,\"date\":\"2025-10-01\",\"listed\":true}]}") == []
#guard (notes26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":1000000,\"cost\":600000,\"date\":\"2025-10-01\",\"listed\":true}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":1000000,\"cost\":600000,\"date\":null,\"listed\":true,\"acquired\":\"2023-01-15\"}]}") == []
#guard (notes25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":1000000,\"cost\":600000,\"date\":null,\"listed\":true,\"acquired\":\"2023-01-15\"}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":1000000,\"cost\":600000,\"date\":null,\"listed\":true,\"acquired\":\"2023-01-15\"}]}") == []
#guard (notes26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"listedShares\",\"proceeds\":1000000,\"cost\":600000,\"date\":null,\"listed\":true,\"acquired\":\"2023-01-15\"}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"bonds\",\"proceeds\":1000000,\"cost\":600000,\"date\":\"2025-10-01\",\"listed\":true,\"acquired\":\"2024-09-01\"}]}") == []
#guard (notes25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"bonds\",\"proceeds\":1000000,\"cost\":600000,\"date\":\"2025-10-01\",\"listed\":true,\"acquired\":\"2024-09-01\"}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"bonds\",\"proceeds\":1000000,\"cost\":600000,\"date\":\"2025-10-01\",\"listed\":true,\"acquired\":\"2024-09-01\"}]}") == []
#guard (notes26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"bonds\",\"proceeds\":1000000,\"cost\":600000,\"date\":\"2025-10-01\",\"listed\":true,\"acquired\":\"2024-09-01\"}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":1000000,\"cost\":600000,\"date\":\"2025-10-01\",\"listed\":true,\"acquired\":\"2024-09-01\"}]}") == []
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":1000000,\"cost\":600000,\"date\":\"2025-10-01\",\"listed\":true,\"acquired\":\"2024-09-01\"}]}") == []
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]}}") == []
#guard dues family25 (gl "{\"id\":\"k4c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2025,\"company\":{\"turnover\":1000000,\"profit\":100000}}") == []
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]}}") == []
#guard dues family26 (gl "{\"id\":\"k4c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2026,\"company\":{\"turnover\":1000000,\"profit\":100000}}") == []

end PkGlobal.K4Attr1
