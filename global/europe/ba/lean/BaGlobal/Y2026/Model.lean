import TaxKernel.Global2
import BaGlobal.Model
import BaGlobal.Y2026.Social
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# BA: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/ba.json` (rows of build/bB12/gap_snapshot.json) by builder B12. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/ba_cfg.json`.

| 2025 family | 2026 |
|---|---|

-/

namespace BaGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Porez na dobit (Federacija BiH)" =>
    .same "state, FBiH and RS law-repo act lists 2025-26 screened (state: only the VAT supplement 20/25 and its rulebook 45/26 touch tax rates or bases;; state, FBiH and RS law-repo act lists 2025-26 screened (state: only the VAT supplement 20/25 and its rulebook 45/26 touch tax rates or bases; (Reviewer R15; builder B13, B)"
  | "1200 Porez po odbitku (usluge, FBiH) (pass 9)" =>
    .same "FBiH CIT law not amended 2025-26. (Reviewer R15; builder B13, B)"
  | "5121 Akcize (Zakon o akcizama u BiH) (reviewer F1)" =>
    -- 2026: Odluka UIO SG BiH 79/25 (minimalna akciza na cigarete 188,50 KM/1.000 komada from 1.1.2026)
    .replace [BaGlobal.F1Excise2.family26]
  | "2200 employer contributions (gap pass)" =>
    .replace [BaGlobal.Y2026.Social.family26]
  | "5111 Porez na dodanu vrijednost" => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | "1100 Share disposal income (property rights; FBiH PIT)" =>
    .same "FBiH PIT Arts. 9 and 21 unchanged in 2026: the 2025 FMF opinion (PDF dated 2025-04-30) cites the Act through Official Gazette FBiH 65/13 and applies compensated share/capital-interest transfers to Article 21 property-right income; the existing 2026 PIT year plan records no later PIT amendment through 2026-11."
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "FBiH PIT unchanged B: 10 % and 3 600 KM (no amending law after 65/13 per the 2025 model record to 2026-11); employee contributions unchanged (33/25 changes employer rates only) | Brief pass (reviewer A, 2026-11-22): Not reached (entity-level FBiH / RS / BD laws). Unlock: UIO (VAT 17 %, uino.gov.ba) and FBiH / RS 2026 PIT and contribution laws. (research B; builder B12)",
    families := familyYear,
    absent := [] ++ [{ oecd := .wealth, why := "4200: not levied in 2025 and 2026: NEEDS25 (reviewer R22): Not levied in 2025 and 2026: Deloitte Bosnia and Herzegovina Highlights 2026 (updated January 2026, so stating the law at the start of 2026, after all 2025 acts), Other taxes; R15 screened the state, FBiH and RS act lists for 2025-26 (no wealth tax act at any level), so 2025 had none either. (reviewer F1)" }],
    notes := ["BA 2026: kernel 2.10.0 dated model; family statuses in BaGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => BaGlobal.F1Excise2.notes26 g ++ [] ++ (BaGlobal.Y2026.Social.notes26 g) }

/-- Porez na promet nekretnina, the cantonal tax on a transfer of immovable property (2 Dec 2026). Taxes on
transfers and on property are cantonal in the Federation, entity law in Republika Srpska and district law in Brčko.
Booked here: Kanton Sarajevo, the capital's canton, Zakon o porezu na promet nekretnina i porezu na naslijeđe i
poklone (Službene novine Kantona Sarajevo 28/18; Ministry of Finance of the Canton, mf.ks.gov.ba, read 2 Dec 2026):
član 7 a) the taxpayer is «kupac, odnosno lice na koje se vrši prenos vlasništva na nekretninama»; član 8 (1)
«Osnovica poreza na promet nekretnina je prometna vrijednost nekretnina»; član 11 (1) «Porez na promet nekretnina
plaća se po stopi od 5%». Amendments after 2018 were not searched beyond the Ministry's list. A purchase that names
no region is taken in Kanton Sarajevo; one whose `region` names another canton, Republika Srpska or Brčko is not
computed and is listed. Not applied: član 15 d) (first dwelling of a citizen up to 38 years resident in the Canton,
for 30 m² plus 15 m² for each further household member) and član 16 b) (a new building sold to its first buyer with
value added tax). The yearly Porez na imovinu of the Canton (Službene novine KS 07/09 član 3) falls on holiday
homes and let property, not on a dwelling the owner lives in: no yearly charge on a `home` asset. -/
def baSarajevo (r : String) : Bool :=
  ["", "Sarajevo", "Kanton Sarajevo", "KS", "Sarajevo Canton", "FBiH-KS"].contains r

def prometNekretnina26 : Family :=
  { name := "4400 Porez na promet nekretnina (Kanton Sarajevo)", covers := [.transactions],
    run := fun _ g _ =>
      g.purchases.zipIdx.filterMap fun (p, i) =>
        if !p.kind.isRealEstate || !baSarajevo p.region then none else
        let v := if p.assessed < 0 then p.price else p.assessed
        let due := divR .down (5 * v) 100
        if due ≤ 0 then none else
        some (flatCharge .transactions "Porez na promet nekretnina (5 %)" due (event := s!"purchase {i + 1}") (level := .state) (base := v)
          (statute := "Zakon o porezu na promet nekretnina i porezu na naslijeđe i poklone (Sl. novine Kantona Sarajevo 28/18) čl. 7 a), 8 (1), 11 (1): 5 % of the market value, on the buyer")) }

def prometNotes26 (g : CanonGlobal) : List String :=
  (if g.purchases.any (fun p => p.kind.isRealEstate && !baSarajevo p.region) then
    ["4400 Porez na promet nekretnina: a purchase outside Kanton Sarajevo is not computed (the law of its canton, entity or district is not held)"] else []) ++
  (if g.purchases.any (fun p => p.kind.isRealEstate && baSarajevo p.region) then
    ["4400 Porez na promet nekretnina (Kanton Sarajevo): the first-dwelling exemption of čl. 15 d) and the new-building exemption of čl. 16 b) are not applied"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((prometNekretnina26.run [] { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 250000 }] } []).map (·.due)) == [12500]

/-- Kanton Sarajevo, SN KS 28/18 čl. 17 (2): movables are charged « ako je pojedinačna vrijednost veća od 5.000 KM ». -/
def poklonThreshold26 : Int := 5000
/-- SN KS 28/18 čl. 21 (2): « Porez na poklone plaća se po stopi od 10% » (percent). -/
def poklonRate26 : Int := 10
/-- SN KS 28/18 čl. 21 (1): « Porez na nasljeđe plaća se po stopi od 8% » (percent). -/
def naslijedeRate26 : Int := 8

-- provenance: statute (law/ks_sn28-18_zakon_promet_nekretnina_naslijede_pokloni.txt, sha256 7bb285b788947a45; čl. 17 (2) « veća od 5.000 KM »; čl. 21 (1) « po stopi od 8% »; čl. 21 (2) « po stopi od 10% »)
theorem anchor_BaGlobal_Y2026_poklon26_o5c : (poklonThreshold26, poklonRate26, naslijedeRate26) = (5000, 10, 8) := by decide

/-- Zakon o porezu na promet nekretnina i porezu na naslijeđe i poklone (Službene novine Kantona Sarajevo 28/18).
Član 17 (2): the tax falls also on movables, «uključujući i gotov novac, novčana potraživanja i vrijednosne papire
ako je pojedinačna vrijednost veća od 5.000 KM»; član 18: the taxpayer is the individual who inherits or receives
the gift in the Canton; član 20 (1): the base is the value received; član 21: «Porez na nasljeđe plaća se po stopi
od 8%», «Porez na poklone plaća se po stopi od 10%»; član 22 (2): children, the spouse and parents are exempt.
A `transfers[]` record received by a household in Kanton Sarajevo (household `region`; the Canton when none is
named, as for purchases) is charged on its whole value when above 5,000 KM; records to a child, spouse, parent or
a charity are not charged. Real property passes on the same rates without the 5,000 KM test of član 17 (2); the
record does not say what passes, so every record is tested against the 5,000 KM. -/
def poklon26 : Family :=
  { name := "4300 Porez na naslijeđe i poklone (Kanton Sarajevo)", covers := [.estate],
    run := fun _ g _ =>
      let region := TaxKernel.K.«region».str g.household.raw (TaxKernel.K.«region».str g.raw)
      if !baSarajevo region then [] else
      g.transfers.zipIdx.filterMap fun (t, i) =>
        if [Relation.child, .spouse, .parent, .charity].contains t.relation || t.value ≤ poklonThreshold26 then none else
        let gift := t.kind != .inheritance
        some (charge .estate (if gift then "Porez na poklone (10 %)" else "Porez na naslijeđe (8 %)") t.value id
          (fun v => divR .down ((if gift then poklonRate26 else naslijedeRate26) * v) 100) (event := s!"transfer {i + 1}") (level := .state)
          (statute := "Zakon o porezu na promet nekretnina i porezu na naslijeđe i poklone (Sl. novine Kantona Sarajevo 28/18) čl. 17 (2), 18, 20 (1), 21, 22 (2)")) }

/- SN KS 28/18 čl. 21 (2) 10 %, čl. 21 (1) 8 %, čl. 17 (2) only above 5.000 KM; recipient unrelated, household in the Canton
   (no region = the Canton). Gift 123 457: 10 % = 12 345,7, rounded down 12 345; inheritance 123 457: 8 % = 9 876,56 -> 9 876;
   gift 5 000: not above 5.000 KM, no tax; gift 5 001: 500,1 -> 500. -/
-- provenance: statute (SN KS 28/18 čl. 17 (2) « veća od 5.000 KM », čl. 21 (1) « po stopi od 8% », (2) « po stopi od 10% »)
#guard (poklon26.run [] { id := "h", household := { id := "h" }, transfers := [{ kind := .gift, value := 123457, relation := .unrelated }] } []).map (·.due) == [12345]
#guard (poklon26.run [] { id := "h", household := { id := "h" }, transfers := [{ kind := .inheritance, value := 123457, relation := .unrelated }] } []).map (·.due) == [9876]
#guard (poklon26.run [] { id := "h", household := { id := "h" }, transfers := [{ kind := .gift, value := 5000, relation := .unrelated }] } []).map (·.due) == []
#guard (poklon26.run [] { id := "h", household := { id := "h" }, transfers := [{ kind := .gift, value := 5001, relation := .unrelated }] } []).map (·.due) == [500]

def model : GlobalModel :=
  { BaGlobal.model.forYear plan with
    families := (BaGlobal.model.forYear plan).families ++ [prometNekretnina26, poklon26],
    unsupported := fun args g => (BaGlobal.model.forYear plan).unsupported args g ++ prometNotes26 g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (BaGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- BA 6 (builder B14): services of a non-resident individual: the .same withholding family books the cited 0 in 2026
def ba6Line : CanonGlobal := { id := "c", household := { id := "c" }, entity := .company, company := { paymentsAbroad := [{ kind := .services, amount := 1000000, toCompany := false }] } }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((model.families.filter (·.name == "1200 Porez po odbitku (usluge, FBiH) (pass 9)")).flatMap fun f => f.run [] ba6Line []).map (·.due) == [0]
#guard ((model.families.filter (·.name == "1200 Porez po odbitku (usluge, FBiH) (pass 9)")).flatMap fun f => f.run [] ba6Line []).all fun ch => (ch.statute.splitOn "2026").length > 1

end BaGlobal.Y2026

namespace BaGlobal
open TaxKernel TaxKernel.Global

/-- BA with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem dated_base : dated.base = model := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]

end BaGlobal
