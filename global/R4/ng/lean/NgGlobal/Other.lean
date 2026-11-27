import R4Common

/-! # NG 2025: Other (P3-P7; generated from specs/pkgs/ng.json)

Stamp duty on conveyances or transfers on sale of any property (75 kobo per N50 of the consideration, on the vendee) (Stamp Duties Act Cap. S8 LFN 2004 s. 3 and Schedule, heading 'CONVEYANCE OR TRANSFER ON SALE, of any property' (L.N. 49 of 1961; LFN 2004 print, PLAC copy via copy of 2017-01-10, Schedule pages scanned:, page 52, figure read in the N/k column); persons liable: 'Conveyance on sale: the vendee or transferee' (table under s. 18); s. 4 as amended by the Finance Act 2019 s. 53: FIRS where a company is a party, the State tax authority for instruments between individuals 'at such rates ... as may be agreed with the Federal Government'. The Finance Acts 2019 (ss. 2, 4, 89), 2020 (ss. 2, 89, 89A), 2021 (s. 89A) and 2023 (s. 89A) held do not touch the Schedule; the Nigeria Tax Act 2025 (from 1 January 2026) is not applied. B: the 2004 edition with the Finance Acts held, Finance Act 2022 and any order under s. 116 not checked (flag)): Schedule: 'CONVEYANCE OR TRANSFER ON SALE, of any property. For every N50, and also for every fractional part of N50, of the amount or value of the consideration for the sale: 75 [kobo]' = 1,5 %. (year-in-force fix: replaces the NTA 2025 model, downgraded to C by FT 6). ng-p1: N15 000 000 -> 225 000; N8 000 000 -> 120 000 (no N10 000 000 relief before 2026).

Tertiary education tax (3 % of assessable profit) (Tertiary Education Trust Fund (Establishment, etc.) Act 2011 s. 1 (2) as substituted by the Finance Act 2020 s. 34 and amended by the Finance Act 2023 s. 26 (2,5 % -> 3 %); finance_act_2023_ocr.txt): Finance Act 2020 s. 34: '(2) The tax, at the rate of two percent, shall be charged on the assessable profit of a company registered in Nigeria, other than a small company as defined under the Companies Income Tax Act'; Finance Act 2023 s. 26: 'Section 1 (2) of the Principal Act is amended by substituting for the figure "2.5%", the figure "3%"' (the 2,5 % of the Finance Act 2021 is not held). -/

namespace NgGlobal
open TaxKernel TaxKernel.Global

def stampConveyance : Family :=
  R4.transferDutyFamily "Stamp duty on conveyances or transfers on sale of any property (75 kobo per N50 of the consideration, on the vendee)" 150 [.home, .realEstate, .land] "Stamp Duties Act Cap. S8 LFN 2004 s. 3 and Schedule, heading 'CONVEYANCE OR TRANSFER ON SALE, of any property' (L.N. 49 of 1961; LFN 2004 print, PLAC copy via copy of 2017-01-10, Schedule pages scanned:, page 52, figure read in the N/k column); persons liable: 'Conveyance on sale: the vendee or transferee' (table under s. 18); s. 4 as amended by the Finance Act 2019 s. 53: FIRS where a company is a party, the State tax authority for instruments between individuals 'at such rates ... as may be agreed with the Federal Government'. The Finance Acts 2019 (ss. 2, 4, 89), 2020 (ss. 2, 89, 89A), 2021 (s. 89A) and 2023 (s. 89A) held do not touch the Schedule; the Nigeria Tax Act 2025 (from 1 January 2026) is not applied. B: the 2004 edition with the Finance Acts held, Finance Act 2022 and any order under s. 116 not checked (flag)"

def stampConveyanceT : CanonGlobal := { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 1000000 }] }
#guard ((stampConveyance.run [] stampConveyanceT []).map (·.due)) == [15000]

/-- 2025: Tertiary Education Trust Fund Act 2011 s.1(2), substituted by Finance Act 2021 s.28: "assessable profit of a company registered in Nigeria, other than a small company as defined under the Companies Income Tax Act"; Finance Act 2023 s.26: substitutes "3%" for "2.5%"; CITA s.105, Finance Act 2019 s.22: "small company" earns gross turnover of "N25,000,000 or less". Official held LIRS/FIRS gazettes, URLs, version dates and SHA256 National registered-company scope; assessable-profit input represented by company.profit. TET repealed from 2026 by Nigeria Tax Act 2025 s.196(5), handled by the separate year plan. -/
def tet : Family :=
  R4.profitLevyFamily .cit "Tertiary education tax (3 % of assessable profit)" 300 "2025: Tertiary Education Trust Fund Act 2011 s.1(2), substituted by Finance Act 2021 s.28: \"assessable profit of a company registered in Nigeria, other than a small company as defined under the Companies Income Tax Act\"; Finance Act 2023 s.26: substitutes \"3%\" for \"2.5%\"; CITA s.105, Finance Act 2019 s.22: \"small company\" earns gross turnover of \"N25,000,000 or less\". Official held LIRS/FIRS gazettes, URLs, version dates and SHA256 National registered-company scope; assessable-profit input represented by company.profit. TET repealed from 2026 by Nigeria Tax Act 2025 s.196(5), handled by the separate year plan." (25000000) (-1)

def tetT0 : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { turnover := 100000000, profit := 10000000 } }
#guard ((tet.run [] tetT0 []).map (·.due)) == [300000]
def tetT1 : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { turnover := 24999999, profit := 1000000 } }
#guard ((tet.run [] tetT1 []).map (·.due)) == []
def tetT2 : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { turnover := 25000000, profit := 1000000 } }
#guard ((tet.run [] tetT2 []).map (·.due)) == []
def tetT3 : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { turnover := 25000001, profit := 1000000 } }
#guard ((tet.run [] tetT3 []).map (·.due)) == [30000]
def tetT4 : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { turnover := 100000000, profit := 0 } }
#guard ((tet.run [] tetT4 []).map (·.due)) == [0]
#guard ((tet.run [] { id := "h", household := { id := "h" } } []).map (·.due)) == []


def otherNotes (g : CanonGlobal) : List String :=
  []

end NgGlobal
