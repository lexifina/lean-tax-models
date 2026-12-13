import NlGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import NlGlobal.FamilyIds

/-!
# Netherlands 2025: erfbelasting (4300)

Source: Successiewet 1956 (BWBR0002226), wetten.overheid.nl geldend 2025 (`nl/law/sw1956_g2025.html`).
* **art. 24 lid 1** tarief: "Gedeelte van de belaste verkrijging tussen € 0 | € 154.197 | 10% | 30%"; "€ 154.197 en
  hoger | 20% | 40%" (column I "indien verkregen door partner of afstammelingen in de rechte lijn", II "in overige
  gevallen"); note 1: "Voor afstammelingen in de tweede of verdere graad bedraagt de belasting ... vermeerderd met 80%
  daarvan".
* **art. 32 lid 1 onderdeel 4°** (vrijstellingen erfbelasting): "a. partner: € 804.698"; "c. kinderen ...: € 25.490";
  "d. kleinkinderen: € 25.490"; "e. ouders: € 60.359"; "f. overige verkrijgers: € 2.690".
* **Schenkbelasting**: the same art. 24 tariff on gifts; art. 33 exemptions: "5°. door een kind van de ouders, tot een
  bedrag van € 6.713"; "7°. in alle andere gevallen: € 2.690" (2026: € 6.908 and € 2.769, `y2026/research/src/nl/
  sw-2026.html`). Gifts to the same person of the same relationship on one line are added up (one exemption a year).
  Not applied: the raised one-off exemption for a child aged 18-40 (art. 33 5° a, b: it must be claimed), art. 12
  (gifts within 180 days before death taxed as inheritance).
-/

namespace NlGlobal.Transfers
open TaxKernel TaxKernel.Global

def tariefI : Schedule := Schedule.ofList [(0, 1000), (154197, 2000)]

-- provenance: property (well-formedness of the parameter record)
theorem tariefI_valid : TaxKernel.Schedule.wf tariefI = true := by decide
def tariefKleinkind : Schedule := Schedule.ofList [(0, 1800), (154197, 3600)]

-- provenance: property (well-formedness of the parameter record)
theorem tariefKleinkind_valid : TaxKernel.Schedule.wf tariefKleinkind = true := by decide
def tariefII : Schedule := Schedule.ofList [(0, 3000), (154197, 4000)]

-- provenance: property (well-formedness of the parameter record)
theorem tariefII_valid : TaxKernel.Schedule.wf tariefII = true := by decide

/-- art. 24, 32: 0 partner, 1 child, 2 grandchild (+80 %), 3 parent (tarief II), 4 others (tarief II). -/
def classIdx (r : Relation) : Nat :=
  match r with
  | .spouse => 0 | .child => 1 | .grandchild => 2 | .parent => 3 | _ => 4

def erfbelasting : InheritanceTax :=
  { name := "Erfbelasting", classOf := classIdx,
    classes := [{ allowance := 804698, sched := tariefI }, { allowance := 25490, sched := tariefI },
                { allowance := 25490, sched := tariefKleinkind }, { allowance := 60359, sched := tariefII },
                { allowance := 2690, sched := tariefII }] }

-- provenance: property (well-formedness of the parameter record)
theorem erfbelasting_valid : TaxKernel.Global.InheritanceTax.wf erfbelasting = true := by decide

def charges (g : CanonGlobal) : List Charge :=
  erfbelasting.charges (g.transfers.filter fun t => t.kind == .inheritance && t.relation != .charity)
    "Successiewet 1956 art. 24 lid 1, art. 32 lid 1 onderdeel 4°"

/-- Gifts to the same person of the same kind and relationship on one line are added up (art. 33: one exemption a
year from the same donor). -/
def sameRecipient (a b : Transfer) : Bool := a.person == b.person && a.relation == b.relation && a.kind == b.kind
def perRecipient (ts : List Transfer) : List Transfer :=
  ts.foldl (fun acc t =>
    if acc.any (sameRecipient · t) then
      acc.map fun u => if sameRecipient u t then { u with value := u.statutoryValue + t.statutoryValue, assessed := -1 } else u
    else acc ++ [t]) []

/-- art. 24 tariff, art. 33 exemptions (5° a child from its parents, 7° everyone else). -/
def schenkbelasting : InheritanceTax :=
  { name := "Schenkbelasting", classOf := classIdx,
    classes := [{ allowance := 2690, sched := tariefI }, { allowance := 6713, sched := tariefI },
                { allowance := 2690, sched := tariefKleinkind }, { allowance := 2690, sched := tariefII },
                { allowance := 2690, sched := tariefII }] }

-- provenance: property (well-formedness of the parameter record)
theorem schenkbelasting_valid : TaxKernel.Global.InheritanceTax.wf schenkbelasting = true := by decide

/-- Successiewet27,both2025/2026: "door dezelfde schenker aan dezelfde
begiftigde ... één schenking ten belope van het gezamenlijke bedrag".
Art26(1): "Partners ... als één en dezelfde persoon"; art28 combines parental
annual gifts. A per-transfer nlGiftDonorGroup declares the statutory donor unit
AFTER those rules, not merely a person's identity. Same values mean one unit.
Initial scope: all taxable gifts have unrelated recipient class and a nonempty
statutory group. The caller supplies residence, identity, and article26 grouping.
Declared married recipient partners are handled below; other partner profiles,
nearer mixed kinship and nonordinary reliefs remain outside this extension.
Unknown/partial groups retain the existing combined calculation; no distinction
is inferred from array positions. Netherlands national, official dated2025/2026
articles21/24/26-29/33, annual publication and full hashes: ownnlb/X7aecb009_law.json. -/
def giftInputs (g : CanonGlobal) : List (Transfer × Nat) :=
  g.transfers.zipIdx.filter (fun p => p.1.kind == .gift && p.1.relation != .charity)

def donorGroup (g : CanonGlobal) (i : Nat) : String :=
  strField ((TaxKernel.K.«transfers».arr g.raw).toList.getD i Lean.Json.null) "nlGiftDonorGroup"

def donorGroupsKnown (g : CanonGlobal) : Bool :=
  (giftInputs g).all (fun p => p.1.relation == .unrelated && !(donorGroup g p.2).isEmpty)

/-- Successiewet26(1), both2025/2026: "Partners worden voor de berekening
van de schenkbelasting als één en dezelfde persoon aangemerkt".
For the existing declared married two-adult partner household, unrelated gifts
from a known statutory donor unit share one recipient unit. The unrelated class
excludes gifts between partners,26(3), and mixed nearer-family tariffs,26(1).
Other partner profiles, pre-marriage gifts, and personal liability allocation
remain outside this path; person0 represents the unit in the charge ledger.
Netherlands national; official dated articles1a/24/26/27/33, annual publication,
URLs, original words, hashes and conditions: ownnlb/X5b76e87d_law.json. -/
def giftRecipientUnit (g : CanonGlobal) (t : Transfer) : Transfer :=
  if g.entity == .household && g.household.married &&
      g.household.adults.length == 2 && t.relation == .unrelated && t.person < 2 then
    { t with person := 0 }
  else t

/-- Successiewet art. 28 (2025 and 2026 text): "Schenkingen, door ouders tezamen of afzonderlijk gedurende een
kalenderjaar aan een kind gedaan, worden aangemerkt als één schenking ten belope van het gezamenlijk bedrag"; art. 26
lid 1: "Partners worden voor de berekening van de schenkbelasting als één en dezelfde persoon aangemerkt". On a line
of two adults who each give to a child (the stated recipient is younger than both adults, so it is not one of them)
the two gifts are one gift: one exemption of art. 33 5° and one first bracket of art. 24. -/
def parentsOneGift (g : CanonGlobal) (t : Transfer) : Transfer :=
  if g.entity == .household && g.household.adults.length == 2 && t.relation == .child && t.person < 2 &&
      g.household.adults.all (fun a => t.recipientAge < a.age) then { t with person := 0 }
  else t

def perDonorRecipient (g : CanonGlobal) : List Transfer :=
  let gifts := giftInputs g
  if !donorGroupsKnown g then perRecipient (gifts.map (fun p => parentsOneGift g p.1)) else
  let grouped := gifts.foldl (fun acc p =>
    let key := donorGroup g p.2
    let recipient := giftRecipientUnit g p.1
    let same := fun q : String × Transfer => q.1 == key && sameRecipient q.2 recipient
    if acc.any same then
      acc.map (fun q => if same q then
        (q.1, { q.2 with value := q.2.statutoryValue + recipient.statutoryValue, assessed := -1 })
        else q)
    else acc ++ [(key, recipient)]) ([] : List (String × Transfer))
  grouped.map (·.2)

def giftCharges (it : InheritanceTax) (g : CanonGlobal) (st : String) : List Charge :=
  it.charges (perDonorRecipient g) (st ++ "; Successiewet arts.26(1),27 annual statutory donor/recipient-unit grouping")

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4300 erfbelasting", id := some NlGlobal.FamilyIds.fam4300Erfbelasting, covers := [.estate],
     run := fun args g prev =>
       charges g ++ giftCharges schenkbelasting g "Successiewet 1956 art. 24 lid 1, art. 33 onderdelen 5° en 7° (schenkbelasting)" }]

def absent : List Absent :=
  []

def notes : List String := ["NL 4300: Successiewet 1956, geldend 2025"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.transfers.any (·.kind == .gift) then ["schenkbelasting: the raised one-off exemption for a child aged 18-40 (art. 33 5° a, b) and art. 12 (gifts within 180 days before death) not applied"] else [])
  ++ (if (giftInputs g).any (fun p => !(donorGroup g p.2).isEmpty) && !donorGroupsKnown g then
      ["4300: nlGiftDonorGroup requires a complete statutory donor-unit declaration on every taxable gift and unrelated recipient class; partial or unsupported grouping is uncomputed, existing combined amounts retained"] else [])
  ++ (if g.transfers.any (·.relation == .charity) then ["ANBI exemption (art. 32 lid 1 3°) not read: charities not charged"] else [])
  ++ (if g.transfers.any (fun t => t.homeValue ≠ 0 || (t.businessValue ≠ 0 && g.year < 2026)) then ["bedrijfsopvolgingsregeling (art. 35b) not modelled"] else [])
  ++ (if g.year ≥ 2026 && g.transfers.any (fun t => t.businessValue ≠ 0) then ["bedrijfsopvolgingsregeling (art. 35b lid 1) applied to businessValue: 100 % up to € 1.543.500 and 75 % above; the request and the conditions of art. 35d and 35e are taken as met"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard erfbelasting.tax { kind := .inheritance, value := 200000, relation := .child } == 19482
#guard schenkbelasting.tax { kind := .gift, value := 106713, relation := .child } == 10000
#guard schenkbelasting.tax { kind := .gift, value := 12690, relation := .unrelated } == 3000
#guard erfbelasting.tax { kind := .inheritance, value := 800000, relation := .spouse } == 0
#guard erfbelasting.tax { kind := .inheritance, value := 100000, relation := .grandchild } == 13411
#guard erfbelasting.tax { kind := .inheritance, value := 100000, relation := .unrelated } == 29193

end NlGlobal.Transfers
