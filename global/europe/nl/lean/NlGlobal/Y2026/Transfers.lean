import NlGlobal.Transfers

/-!
# NL 2026: erfbelasting (4300) (y2026 S3)

Source: Successiewet 1956 (BWBR0002226), wetten.overheid.nl geldig op 2026-01-01:
* art. 24 lid 1: "€ 0 € 158.669 10% 30% € 158.669 en hoger 20% 40%" (2025: 154.197); note 1 (+80 % for grandchildren)
  unchanged;
* art. 32 lid 1 onderdeel 4°: "a. partner: € 828.035"; c. kinderen € 26.230; "d. kleinkinderen: € 26.230; e. ouders:
  € 62.110; f. overige verkrijgers: € 2.769" (2025: 804.698 / 25.490 / 25.490 / 60.359 / 2.690).
-/

namespace NlGlobal.Y2026.Transfers
open TaxKernel TaxKernel.Global NlGlobal.Transfers

def tariefI26 : Schedule := Schedule.ofList [(0, 1000), (158669, 2000)]
def tariefKleinkind26 : Schedule := Schedule.ofList [(0, 1800), (158669, 3600)]
def tariefII26 : Schedule := Schedule.ofList [(0, 3000), (158669, 4000)]

/-- art. 33 2026: "5°. door een kind van de ouders, tot een bedrag van € 6.908"; "7°. in alle andere gevallen:
€ 2.769" -/
def schenkbelasting26 : InheritanceTax :=
  { schenkbelasting with
    classes := [{ allowance := 2769, sched := tariefI26 }, { allowance := 6908, sched := tariefI26 },
                { allowance := 2769, sched := tariefKleinkind26 }, { allowance := 2769, sched := tariefII26 },
                { allowance := 2769, sched := tariefII26 }] }

def erfbelasting26 : InheritanceTax :=
  { erfbelasting with
    classes := [{ allowance := 828035, sched := tariefI26 }, { allowance := 26230, sched := tariefI26 },
                { allowance := 26230, sched := tariefKleinkind26 }, { allowance := 62110, sched := tariefII26 },
                { allowance := 2769, sched := tariefII26 }] }

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4300 erfbelasting", covers := [.estate],
     run := fun args g prev =>
       erfbelasting26.charges (g.transfers.filter fun t => t.kind == .inheritance && t.relation != .charity)
         "Successiewet 1956 art. 24 lid 1, art. 32 lid 1 onderdeel 4° (2026 text)"
       ++ giftCharges schenkbelasting26 g "Successiewet 1956 art. 24 lid 1, art. 33 onderdelen 5° en 7° (2026 text; schenkbelasting)" }]

#guard erfbelasting26.tax { kind := .inheritance, value := 200000, relation := .child } == 18887
#guard erfbelasting.tax { kind := .inheritance, value := 200000, relation := .child } == 19482
#guard erfbelasting26.tax { kind := .inheritance, value := 820000, relation := .spouse } == 0
#guard erfbelasting.tax { kind := .inheritance, value := 820000, relation := .spouse } == 1530
#guard erfbelasting26.tax { kind := .inheritance, value := 100000, relation := .grandchild } == 13278
#guard erfbelasting.tax { kind := .inheritance, value := 100000, relation := .grandchild } == 13411
#guard erfbelasting26.tax { kind := .inheritance, value := 100000, relation := .unrelated } == 29169
#guard erfbelasting26.tax { kind := .inheritance, value := 100000, relation := .parent } == 11367

end NlGlobal.Y2026.Transfers
