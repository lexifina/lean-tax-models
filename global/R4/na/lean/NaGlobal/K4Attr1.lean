import TaxKernel.Global2

/-!
# NA 1: Land tax (commercial agricultural land) (6000), generated (2026-11-23)

Kind `flat_on_base`, input `attr`. (2026-11-23): GN 290 of 2017 read (lac.org.na/laws/2017/6459.pdf); no rate notice in the 2025-26 Gazettes.
2025: Conflict settled. The rate notice is GN 290 of 1.11.2017 (Gazette 6459, read: "a single farm owned by a Namibian national, 0.40% of the unimproved site value per hectare; ... foreign national, 1.40%"; +0.25 points for each further farm, schedule to 1.65 % (6th farm, Namibian) and 2.65 % (6th farm, foreign); GN 193 of 2004 repealed). The 0.75 % / 1.75 % in Deloitte 2026 and in the earlier entry are the pre-2017 rates of GN 193/2004; Parliament approved the cut in 2017 (Hon. Dienda contribution, NBC News). Regulations GN 285/2018 leave the rate to s. 76(1)(b) notices; the LAC quarterly index for Oct-Dec 2017 lists GN 290 as the determination, the 2018 indexes list no other, screened every Gazette of 2025-26 (no land-tax rate notice), so 0.40 % / 1.40 % applied in 2025 and 2026. Indexes 2019-2024 were not retrievable (for the text, B for no later notice).
2026: Conflict settled. The rate notice is GN 290 of 1.11.2017 (Gazette 6459, read: "a single farm owned by a Namibian national, 0.40% of the unimproved site value per hectare; ... foreign national, 1.40%"; +0.25 points for each further farm, schedule to 1.65 % (6th farm, Namibian) and 2.65 % (6th farm, foreign); GN 193 of 2004 repealed). The 0.75 % / 1.75 % in Deloitte 2026 and in the earlier entry are the pre-2017 rates of GN 193/2004; Parliament approved the cut in 2017 (Hon. Dienda contribution, NBC News). Regulations GN 285/2018 leave the rate to s. 76(1)(b) notices; the LAC quarterly index for Oct-Dec 2017 lists GN 290 as the determination, the 2018 indexes list no other, screened every Gazette of 2025-26 (no land-tax rate notice), so 0.40 % / 1.40 % applied in 2025 and 2026. Indexes 2019-2024 were not retrievable (for the text, B for no later notice).
Parameters:
* land tax rate by owner nationality and number of farms: 0.40 % (national) / 1.40 % (foreign) +0.25 points a further farm (2025) -> 0.40 % (national) / 1.40 % (foreign) +0.25 points a further farm (2026); GN 290 of 2017

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace NaGlobal.K4Attr1
open TaxKernel TaxKernel.Global

def name : String := "6000 Land tax (commercial agricultural land) (K4)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def levies25 : List PropAttrLevy :=
  [{ levy := { oecd := .other, tax := "Land tax (commercial agricultural land)", base := .assessedValue, conds := [.use [.agricultural]], level := .central, rate := { bands := [{ rateNum := 40 }], rateDen := 10000 }, statute := "Agricultural (Commercial) Land Reform Act 6 of 1995 s. 76-77; GN 290 of 2017 (Gazette 6459, from 1.11.2017): a farm of a Namibian national, 0.40 % of the unimproved site value, increased by 0.25 points for each further farm of the owner" }, when := [.ownerNational true], country := "NA", farmStepNum := 25 },
   { levy := { oecd := .other, tax := "Land tax (commercial agricultural land)", base := .assessedValue, conds := [.use [.agricultural]], level := .central, rate := { bands := [{ rateNum := 140 }], rateDen := 10000 }, statute := "Agricultural (Commercial) Land Reform Act 6 of 1995 s. 76-77; GN 290 of 2017 (Gazette 6459, from 1.11.2017): a farm of a foreign national, 1.40 % of the unimproved site value, increased by 0.25 points for each further farm of the owner" }, when := [.ownerNational false], country := "NA", farmStepNum := 25 }]

def family25 : Family := { propAttrFamily name levies25 with name := name }
def notes25 (g : CanonGlobal) : List String := propAttrNotes levies25 g

def levies26 : List PropAttrLevy :=
  [{ levy := { oecd := .other, tax := "Land tax (commercial agricultural land)", base := .assessedValue, conds := [.use [.agricultural]], level := .central, rate := { bands := [{ rateNum := 40 }], rateDen := 10000 }, statute := "Agricultural (Commercial) Land Reform Act 6 of 1995 s. 76-77; GN 290 of 2017 (Gazette 6459, from 1.11.2017): a farm of a Namibian national, 0.40 % of the unimproved site value, increased by 0.25 points for each further farm of the owner" }, when := [.ownerNational true], country := "NA", farmStepNum := 25 },
   { levy := { oecd := .other, tax := "Land tax (commercial agricultural land)", base := .assessedValue, conds := [.use [.agricultural]], level := .central, rate := { bands := [{ rateNum := 140 }], rateDen := 10000 }, statute := "Agricultural (Commercial) Land Reform Act 6 of 1995 s. 76-77; GN 290 of 2017 (Gazette 6459, from 1.11.2017): a farm of a foreign national, 1.40 % of the unimproved site value, increased by 0.25 points for each further farm of the owner" }, when := [.ownerNational false], country := "NA", farmStepNum := 25 }]

def family26 : Family := { propAttrFamily name levies26 with name := name }
def notes26 (g : CanonGlobal) : List String := propAttrNotes levies26 g

#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"assessedValue\":2000000,\"use\":\"agricultural\",\"ownerNational\":true,\"farms\":1}}") == [8000]
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"assessedValue\":2000000,\"use\":\"agricultural\",\"ownerNational\":true,\"farms\":1}}") == [8000]
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"assessedValue\":2000000,\"use\":\"agricultural\",\"ownerNational\":false,\"farms\":1}}") == [28000]
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"assessedValue\":2000000,\"use\":\"agricultural\",\"ownerNational\":false,\"farms\":1}}") == [28000]
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"assessedValue\":2000000,\"use\":\"agricultural\",\"ownerNational\":true,\"farms\":3}}") == [18000]
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"assessedValue\":2000000,\"use\":\"agricultural\",\"ownerNational\":true,\"farms\":3}}") == [18000]
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"assessedValue\":2000000,\"use\":\"agricultural\",\"ownerNational\":false,\"farms\":6}}") == [53000]
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"assessedValue\":2000000,\"use\":\"agricultural\",\"ownerNational\":false,\"farms\":6}}") == [53000]
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"assessedValue\":2000000,\"use\":\"agricultural\",\"ownerNationality\":\"ZA\",\"farms\":1}}") == [28000]
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"assessedValue\":2000000,\"use\":\"agricultural\",\"ownerNationality\":\"ZA\",\"farms\":1}}") == [28000]
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40,\"national\":true}]},\"property\":{\"assessedValue\":2000000,\"use\":\"agricultural\",\"farms\":2}}") == [13000]
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40,\"national\":true}]},\"property\":{\"assessedValue\":2000000,\"use\":\"agricultural\",\"farms\":2}}") == [13000]
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40,\"nationality\":\"NA\"}]},\"property\":{\"assessedValue\":2000000,\"use\":\"agricultural\",\"farms\":1}}") == [8000]
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40,\"nationality\":\"NA\"}]},\"property\":{\"assessedValue\":2000000,\"use\":\"agricultural\",\"farms\":1}}") == [8000]
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"assessedValue\":2000000,\"use\":\"residential\",\"ownerNational\":true,\"farms\":1}}") == []
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"assessedValue\":2000000,\"use\":\"residential\",\"ownerNational\":true,\"farms\":1}}") == []
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"assessedValue\":2000000,\"use\":\"agricultural\",\"ownerNational\":true}}") == []
#guard (notes25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"assessedValue\":2000000,\"use\":\"agricultural\",\"ownerNational\":true}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"assessedValue\":2000000,\"use\":\"agricultural\",\"ownerNational\":true}}") == []
#guard (notes26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"assessedValue\":2000000,\"use\":\"agricultural\",\"ownerNational\":true}}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"assessedValue\":2000000,\"use\":\"agricultural\",\"farms\":1}}") == []
#guard (notes25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"assessedValue\":2000000,\"use\":\"agricultural\",\"farms\":1}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"assessedValue\":2000000,\"use\":\"agricultural\",\"farms\":1}}") == []
#guard (notes26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"assessedValue\":2000000,\"use\":\"agricultural\",\"farms\":1}}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"use\":\"agricultural\",\"ownerNational\":true,\"farms\":1}}") == []
#guard (notes25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"use\":\"agricultural\",\"ownerNational\":true,\"farms\":1}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"use\":\"agricultural\",\"ownerNational\":true,\"farms\":1}}") == []
#guard (notes26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"property\":{\"use\":\"agricultural\",\"ownerNational\":true,\"farms\":1}}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"k4c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2025,\"company\":{\"turnover\":1000000,\"profit\":100000},\"property\":{\"assessedValue\":2000000,\"use\":\"agricultural\",\"ownerNational\":false,\"farms\":2}}") == [33000]
#guard dues family26 (gl "{\"id\":\"k4c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2026,\"company\":{\"turnover\":1000000,\"profit\":100000},\"property\":{\"assessedValue\":2000000,\"use\":\"agricultural\",\"ownerNational\":false,\"farms\":2}}") == [33000]
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]}}") == []
#guard dues family25 (gl "{\"id\":\"k4c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2025,\"company\":{\"turnover\":1000000,\"profit\":100000}}") == []
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]}}") == []
#guard dues family26 (gl "{\"id\":\"k4c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2026,\"company\":{\"turnover\":1000000,\"profit\":100000}}") == []

end NaGlobal.K4Attr1
