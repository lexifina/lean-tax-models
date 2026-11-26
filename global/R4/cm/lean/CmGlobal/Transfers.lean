import R4Common

/-! # CM 2025: Transfers (P3-P7; generated from specs/pkgs/cm.json)

Droits de mutation par décès:2025 marginal rates1/2/3/4/5% at5M/10M/50M/500M FCFA (CGI544Bb1, Loi2024/020; DGI2025circular8.2paras230-244). The Family.name retains the historical label as the Y2026 replacement-plan identity; it is not the2025 tariff. Other-year paths are outside this2025 validation.

Droits de mutation entre vifs à titre gratuit (5 / 10 / 20 % by relationship) (CGI art. 349, 544 B c) (editions 2024 and 2026)): art. 544 B c): direct line and between spouses 5 %; between brothers and sisters 10 %; other relatives beyond the second degree and non-relatives 20 %. -/

namespace CmGlobal
open TaxKernel TaxKernel.Global

def successionLegacy : Family :=
  R4.estateBandFamily "Droits de mutation par décès (progressive 2 / 3 / 5 %)" [] ([(2000000, 200), (5000000, 300)], 500) [] 0 false "CGI art. 348, 544 B b) 1) (editions 2024 and 2026)" (onlyKind := some .inheritance)

/-- CGI544Bb1, Loi2024/020 du23Dec2024; DGI circular2025 section8.2 paragraphs230-244.
Authority: https://www.impots.cm/ (held official circular; original download URL recorded open).
The 2025 inheritance schedule takes effect1Jan2025; other years retain the previous path. -/
def succession : Family :=
  { successionLegacy with
    run := fun args g prev =>
      if g.year == 2025 || g.year == 2026 then
        (R4.estateBandFamily "Droits de mutation par décès" []
          ([(5000000, 100), (10000000, 200), (50000000, 300), (500000000, 400)], 500)
          [] 0 false (if g.year == 2026 then "CGI officialedition2026 updated1Jan2026, art348 and544Bb1:1/2/3/4/5% at5M/10M/50M/500MFCFA; heldDGIofficialPDF sha256374c1d95ba2843dc0d8288cda11b681aed0ebee00bb1730aa9a7d345026025c5, read26Nov2026; https://www.impots.cm/" else "CGI544Bb1, Loi2024/020; DGI circular2025 section8.2 paras230-244; https://www.impots.cm/")
          (onlyKind := some .inheritance)).run args g prev
      else successionLegacy.run args g prev }

def successionT : CanonGlobal := { id := "h", household := { id := "h" }, transfers := [{ kind := .inheritance, value := 100000000, relation := .unrelated }] }
#guard ((succession.run [] successionT []).map (·.due)) == [3350000]

#guard ((succession.run [] { successionT with year := 2024 } []).map (·.due)) == [4880000]

def donation : Family :=
  R4.estateBandFamily "Droits de mutation entre vifs à titre gratuit (5 / 10 / 20 % by relationship)" [([.child, .parent, .grandchild, .spouse], [], 500), ([.sibling], [], 1000)] ([], 2000) [] 0 false "CGI art. 349, 544 B c) (editions 2024 and 2026)" (onlyKind := some .gift)

def donationT : CanonGlobal := { id := "h", household := { id := "h" }, transfers := [{ kind := .gift, value := 10000000, relation := .child }, { kind := .gift, value := 10000000, relation := .sibling }, { kind := .gift, value := 10000000, relation := .unrelated }] }
#guard ((donation.run [] donationT []).map (·.due)) == [500000, 1000000, 2000000]

def transfersNotes (g : CanonGlobal) : List String :=
  []

end CmGlobal
