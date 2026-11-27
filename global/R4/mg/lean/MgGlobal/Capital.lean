import R4Common

/-! # MG 2025: Capital (P3-P7; generated from specs/pkgs/mg.json)

Impôt sur les revenus des capitaux mobiliers (dividendes) (DGI CDI-LFI2025 art. 01.01.03(11°) exempts personal dividends from IR; ordinary dividends are not listed in arts. 01.04.02–03 for IRCM. Resident natural-person household; nonresident payer retention under art. 01.01.14 II B is separate.): CDI-LFI2025 art. 01.01.03(11°): « Les dividendes des personnes physiques. » The 2026 key applies its separate IRCM rules.

Impôt sur les plus-values immobilières (CGI art. 01.05.04 (gain = price − 75 % of the price), art. 01.05.07 (20 %): 5 % of the price [text version: CGI, édition 2025 incorporating the LFI 2025 (Loi de finances initiale 2025)]): art. 01.05.04: "La plus-value imposable est constituée par la différence entre : le prix de cession ... et le prix de revient fixé forfaitairement à 75% du montant susmentionné"; art. 01.05.07: "L'Impôt est calculé en appliquant à la plus-value imposable le taux de 20p.100". So the tax is 20 % x 25 % = 5 % of the price. -/

namespace MgGlobal
open TaxKernel TaxKernel.Global

def ircmDiv : Family :=
  R4.finalWhtFamily .dividend "Impôt sur les revenus des capitaux mobiliers (dividendes)" 0 "DGI CDI-LFI2025 art. 01.01.03(11°) exempts personal dividends from IR; ordinary dividends are not listed in arts. 01.04.02–03 for IRCM. Resident natural-person household; nonresident payer retention under art. 01.01.14 II B is separate."

def ircmDivT : CanonGlobal := { id := "h", household := { id := "h" }, incomes := [{ kind := .dividend, amount := 1000000 }] }
#guard ((ircmDiv.run [] ircmDivT []).map (·.due)) == [0]

def ircmInt : Family :=
  R4.finalWhtFamily .interest "Impôt sur les revenus des capitaux mobiliers (intérêts)" 2000 "CGI art. 01.04.04 (20 %) [text version: CGI, édition 2025 incorporating the LFI 2025 (Loi de finances initiale 2025)]"

def ircmIntT : CanonGlobal := { id := "h", household := { id := "h" }, incomes := [{ kind := .interest, amount := 1000000 }] }
#guard ((ircmInt.run [] ircmIntT []).map (·.due)) == [200000]

def ipvi : Family :=
  R4.gainsFamily "Impôt sur les plus-values immobilières" 500 [.home, .realEstate, .land] "CGI art. 01.05.04 (gain = price − 75 % of the price), art. 01.05.07 (20 %): 5 % of the price [text version: CGI, édition 2025 incorporating the LFI 2025 (Loi de finances initiale 2025)]" (onProceeds := true)

def ipviT : CanonGlobal := { id := "h", household := { id := "h" }, disposals := [{ kind := .home, proceeds := 5000000, cost := 3000000 }] }
#guard ((ipvi.run [] ipviT []).map (·.due)) == [250000]

def capitalNotes (g : CanonGlobal) : List String :=
  (if !(g.incomes.isEmpty && g.disposals.isEmpty) then ["CGI art. 01.04.04: 10 % on cooperative distributions not applied; the scope article (01.04.01) not checked for bank-deposit interest exemptions"] else []) ++ (if !(g.incomes.isEmpty && g.disposals.isEmpty) then ["IPVI: the administrative minimum value of the price (art. 01.05.04) and the exclusions of art. 01.05.03 not applied"] else [])

end MgGlobal
