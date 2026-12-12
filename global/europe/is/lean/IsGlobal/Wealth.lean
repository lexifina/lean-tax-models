import IsGlobal.Pit
import TaxKernel.WellFormed

/-!
# IS 2025: Erfðafjárskattur (4300) and Net Wealth Tax (4200, not levied) (grade A)

Sources:
* Lög nr. 14/2004 um erfðafjárskatt, Lagasafn 156b (2025-09-01, `is/law/156b_2004_14.xml`) and 158a (2026-10-01, `is/law/158a_2004_14.xml`):
  - 1. gr.: inheritance tax on net estate assets passing on death (4. mgr.: pension savings taxed under lög 90/2003 exempt; 5. mgr.: charities under lög 90/2003 4. gr. 9. tölul. exempt).
  - 2. gr. 1.-3. mgr.: "Erfðafjárskattur er 10%. Þrátt fyrir ákvæði 1. mgr. skal engan erfðafjárskatt greiða af fyrstu 5.000.000 kr. í skattstofni dánarbús ... Skattfrelsismörk skv. 1. málsl. skulu taka breytingum í upphafi hvers árs í réttu hlutfalli við breytingu á vísitölu neysluverðs ... Ákvæði þetta gildir ekki um fyrirframgreiðslu arfs. Þrátt fyrir ákvæði 1. og 2. mgr. greiða engan erfðafjárskatt maki og sambúðarmaki..."
* Stjórnarráðið, "Skattabreytingar á árinu 2025" (20.12.2024, `baltic/is/refs/gov/_stjornarradid_is_efst_a_baugi_frettir_stok_frett_2024_12_20_Skattabreytingar_a_arinu_2025.txt`) and Ísland.is / Sýslumenn "Skattfrelsismörk erfðafjárskatts" (`y2026/research/src/is/island_erfda_skattfrelsi.html`):
  - 2025 indexed tax-free threshold: "6.498.129 kr." ("Skatthlutfall: 10%"). (2026 threshold 6.789.790 kr. is in `Y2026/Wealth.lean`).
* 4200 Net wealth tax: no net wealth tax is levied in Iceland (auðlegðarskattur expired after 2014).
-/

namespace IsGlobal.Wealth
open TaxKernel TaxKernel.Global

def p6erfdClass : Relation → Nat
  | _ => 0

def p6erfd : InheritanceTax :=
  { name := "Erfðafjárskattur", classOf := p6erfdClass,
    classes := [{ allowance := 6498129, sched := Schedule.flat 1000 }],
    exemptRelations := [.spouse], lookbackYears := 0,
    exemptValue := fun t => if t.kind == .gift then pos t.statutoryValue else 0 }

-- provenance: property (well-formedness of the parameter record)
theorem p6erfd_valid : TaxKernel.Global.InheritanceTax.wf p6erfd = true := by decide

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4300 Erfðafjárskattur", covers := [.estate],
     run := fun args g prev =>
       p6erfd.charges g.transfers "Lög nr. 14/2004 um erfðafjárskatt 2. gr. (10 %; skattfrelsismörk 2025: 6.498.129 kr.; maki undanþeginn)" }]

def absent : List Absent :=
  [{ oecd := .wealth, why := "no net wealth tax in force in Iceland (auðlegðarskattur expired after 2014)" }]

def notes : List String :=
  ["IS 4300 Erfðafjárskattur: Lög nr. 14/2004 1.-4. gr. (Lagasafn 156b) + Stjórnarráðið 20.12.2024 / island.is (6.498.129 kr.) (grade A)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if !g.transfers.isEmpty then ["4300 the allowance belongs to the estate (2. gr. 2. mgr.); applied per recipient here; advance inheritances (10 % without allowance) not separated from gifts"] else [])
  ++ (if g.transfers.any (·.kind == .gift) then ["4300 ordinary gifts are taxed as income (Lög nr. 90/2003 7. gr.) rather than erfðafjárskattur: not modelled here"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p6erfd.tax { kind := .inheritance, value := 100000, relation := .spouse } == 0
#guard p6erfd.tax { kind := .inheritance, value := 1000000, relation := .spouse } == 0
#guard p6erfd.tax { kind := .inheritance, value := 100000, relation := .child } == 0
#guard p6erfd.tax { kind := .inheritance, value := 1000000, relation := .child } == 0
#guard p6erfd.tax { kind := .inheritance, value := 100000, relation := .sibling } == 0
#guard p6erfd.tax { kind := .inheritance, value := 1000000, relation := .sibling } == 0
#guard p6erfd.tax { kind := .inheritance, value := 100000, relation := .unrelated } == 0
#guard p6erfd.tax { kind := .inheritance, value := 1000000, relation := .unrelated } == 0
#guard p6erfd.tax { kind := .gift, value := 1000000, relation := .unrelated } == 0
#guard p6erfd.tax { kind := .inheritance, value := 10000000, relation := .child } == 350187

end IsGlobal.Wealth
