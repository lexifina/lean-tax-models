import R4Common

/-! # ZM 2025: headings not levied, each with the provision or absence evidence (gen_pkgs.py; updated by ownzm) -/

namespace ZmGlobal
open TaxKernel TaxKernel.Global

def absentList : List Absent :=
  [{ oecd := .wealth, why := "ZM: no net wealth tax. ZRA's list of the taxes it administers (turnover tax, PAYE, VAT, income tax, withholding tax, presumptive tax, property transfer tax, excise duty, base tax, insurance premium levy, mineral royalty) has none" },
   { oecd := .estate, why := "ZM: no estate, inheritance or gift tax. Estate Duty was repealed by the Estate Duty (Repeal) Act, 1996 (Cap. 334) (verified current on ZambiaLII legislation index 2026-11-27; ZRA Tax Information lists no estate, inheritance or gift tax; note: gratuitous transfers of Zambian land or unlisted shares outside immediate family may attract Property Transfer Tax under Cap. 340 ss. 4, 5 (4), 6 (4))" }]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard absentList.length == 2

end ZmGlobal
