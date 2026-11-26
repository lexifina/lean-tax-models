import LuGlobal.Pit
import TaxKernel.Global2

/-!
# LU 2025: Wealth family not reached (incomplete)

* 4300 Inheritance and gift tax (Loi du 27 décembre 1817 (droits de succession)): tried not read; would unlock: the act's 2025 classes, allowances and tariff (or a provision showing the tax is not levied)
* 4200 Net wealth tax (Loi du 16 octobre 1934 (impôt sur la fortune des collectivités 0,5 %)): tried not read; would unlock: the act's 2025 rates and allowances (or a provision showing no wealth tax is levied)

* **4200 not levied (cited)**: PwC Worldwide Tax Summaries, Luxembourg, Individual - Other taxes, accessed 2025-06-24 (archived copy): wealth tax on individuals: abolished from 1.1.2006 (the companies' impôt sur la fortune is outside this household entry) (PwC WWTS Individual - Other taxes, 2025-06-24 (archived copy))
-/

namespace LuGlobal.Wealth
open TaxKernel TaxKernel.Global

/- Loi13juin1984 arts9,10(2e), Loi1aout2001 art25 (8bis), as read in the official Journal.
https://legilux.public.lu/eli/etat/leg/loi/1984/06/13/n1/jo
https://legilux.public.lu/eli/etat/leg/loi/2001/08/01/n16/jo
Ordinary net resident estate with one unrelated beneficiary; no foreign assets, ownership division or prior gifts. -/
def successionSteps25 : List (Int × Int) := [(10000, 1), (20000, 2), (30000, 3), (40000, 4), (50000, 5), (75000, 6), (100000, 7), (150000, 8), (200000, 9), (250000, 12), (380000, 13), (500000, 14), (620000, 15), (750000, 16), (870000, 17), (1000000, 18), (1250000, 19), (1500000, 20), (1750000, 22)]

def successionDue25 (value : Int) : Int :=
  let v := pos value
  let increment := (successionSteps25.filter (fun r => r.1 < v)).foldl (fun acc r => max acc r.2) 0
  let full := v * 15 * (10 + increment) / 1000
  if v ≤ 1250 then 0 else min full ((v - 1250) / 2)

def successionScope25 (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) && g.transfers.length == 1 && boolField g.raw "singleResidentEstate" &&
  strField g.raw "eventDate" == s!"{g.year}-12-31" &&
  (g.raw.getObjValAs? Int "estateRecipientCount").toOption == some 1 &&
  g.transfers.all (fun t => t.kind == .inheritance && t.relation == .unrelated && t.prior.isEmpty &&
    (g.raw.getObjValAs? Int "netEstateValue").toOption == some t.statutoryValue)

/-- Loi1817 art.24(2): "Tout ce qui est recueilli ou acquis entre époux" is exempt from both
succession and mutation duties. Explicit spouse inheritances need no estate-value or residence assumption.
AED official consolidated version1September2021, and current exemption page, read26November2026.
The same fixed exemption applies in2025 and2026; partnership duration and gifts are distinct. -/
def spouseOnlyInheritanceScope (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) && !g.transfers.isEmpty &&
  g.transfers.all (fun t => t.kind == .inheritance && t.relation == .spouse)

def successionFamily25 : Family :=
  { name := "4300 Droits de succession (2025)", covers := [.estate],
    run := fun _ g _ => if successionScope25 g then g.transfers.map (fun t =>
      charge .estate "Droits de succession" t.statutoryValue id successionDue25
        (event := "inheritance 1")
        (statute := "Loi13juin1984 arts9,10(2e); Loi1aout2001 art25 (8bis): 15% ordinary rate and whole-share surcharge; single net resident estate"))
      else if g.year == 2025 || g.year == 2026 then
        (g.transfers.zipIdx.filter (fun (t, _) => t.kind == .inheritance && t.relation == .spouse)).map (fun (t, i) =>
          charge .estate "Droits de succession: transmission entre époux" t.statutoryValue id (fun _ => 0)
            (event := s!"inheritance {i + 1}")
            (statute := "Loi27decembre1817 art.24(2): Tout ce qui est recueilli ou acquis entre époux; exempt from succession and mutation duties, AED coordinated1September2021/current exemption page"))
      else [] }

def families : List Family := [successionFamily25]

def absent : List Absent :=
  [{ oecd := .wealth, why := "wealth tax on individuals: abolished from 1.1.2006 (the companies' impôt sur la fortune is outside this household entry)" }]

def notes : List String := []

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if (!g.transfers.isEmpty || !g.assets.isEmpty) && !(successionScope25 g || spouseOnlyInheritanceScope g) then ["4300 Inheritance and gift tax: not modelled (incomplete: not read)"] else [])


#guard successionDue25 1250 == 0
#guard successionDue25 1300 == 25
#guard successionDue25 20000 == 3300
#guard successionDue25 1000000 == 405000

end LuGlobal.Wealth
