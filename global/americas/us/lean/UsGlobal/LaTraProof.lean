import UsGlobal.LaAdValorem
import UsGlobal.TableAnchorsLaTra

namespace UsGlobal.LaAdValorem

-- provenance: statute (expected rates parsed from the LA County Auditor-Controller's published TRA tax rates, onlineapps.auditor.lacounty.gov/TRA, FY 2025/2026 and 2026/2027, one saved response per TRA in law/la_tra_rates_fy2025-26_20261212/ and law/la_tra_rates_fy2026-27_20261212/; parser the build tools, which also checks each total = the sum of its agency rates)
/-- For each of the 635 TRA-years of `laTraRate2025` (FY 2025-26) and `laTraRate2026` (FY 2026-27), the model's rate on net
assessed value plus its land-only rate equals the Auditor-Controller's total rate for the TRA, and for the land-only TRAs the
land-only rate is the published WATER DISTRICT rate (and no other TRA has one). -/
theorem laTraRate_matches_source :
    UsLaTraBook.tra.length = 635 ∧
    UsLaTraBook.tra.all (fun (y, t, v, w) =>
      laTraRate (y : Int) t + laTraLandRate (y : Int) t == v &&
      laTraLandRate (y : Int) t == w) = true := by decide +kernel

end UsGlobal.LaAdValorem
