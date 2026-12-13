import ItGlobal.Place
import ItGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# IT 2025: IVIE headline model (wealth family)

* 4300 Inheritance and gift tax (D.Lgs. 346/1990 art. 7 (4 %, 6 %, 8 %) (fetched; rates not extracted)): tried not read in the P6 pass; would unlock: the act's 2025 classes, allowances and tariff (or a provision showing the tax is not levied)
* 4200 IVIE on foreign immovable property: 2025 statutory headline model added below (DL 201/2011 art. 19 cc. 13–16; L. 228/2012 art. 1 c. 518; L. 213/2023 art. 1 c. 91).

* IVAFE on foreign financial assets (DL 201/2011 art. 19 cc. 18 onward): not read or modelled in this pass.


## 4300 Imposta sulle successioni e donazioni (pass 6)
Source: D.Lgs. 346/1990 (TUS successioni e donazioni) art. 7, normattiva vigente al 2025-07-01 (testo in vigore dal 3-10-2024, effect from 1.1.2025 by D.Lgs. 139/2024 art. 9 c. 3), `it/law/tus346_vig20250701_art7.txt`; art. 56-bis c. 2 (`..._art56.txt`) refers to the gift rate of art. 56 c. 1 lett. d).
* art. 7 c. 1 (rates by relationship, each on the beneficiary's net share): a) spouse and lineal relatives 4 % on the part above EUR 1 000 000; b) brothers and sisters 6 % above EUR 100 000; c) other relatives to the fourth degree, lineal in-laws and collateral in-laws to the third degree 6 % with no franchigia; d) everyone else 8 %
* art. 7 c. 2: a disabled beneficiary (L. 104/1992 art. 3 c. 3) is taxed only above EUR 1 500 000 (not modelled)
-/

namespace ItGlobal.Wealth
open TaxKernel TaxKernel.Global

/-- D.Lgs. 346/1990 art. 7 c. 1 lett. a)-d) (4 % above EUR 1 000 000 per beneficiary; 6 % above EUR 100 000; 6 %; 8 %) -/
def p6succClass : Relation → Nat
  | .spouse => 0
  | .child => 0
  | .grandchild => 0
  | .parent => 0
  | .sibling => 1
  | .nieceNephew => 2
  | .otherRelative => 2
  | _ => 3
def p6succ : InheritanceTax :=
  { name := "Imposta sulle successioni e donazioni", classOf := p6succClass,   classes := [{ allowance := 1000000, sched := Schedule.flat 400 },   { allowance := 100000, sched := Schedule.flat 600 },   { allowance := 0, sched := Schedule.flat 600 },   { allowance := 0, sched := Schedule.flat 800 }],   exemptRelations := [], lookbackYears := 0 }

-- provenance: property (well-formedness of the parameter record)
theorem p6succ_valid : TaxKernel.Global.InheritanceTax.wf p6succ = true := by decide

/-- art. 7 c. 1: the franchigia applies to the beneficiary's whole share (the net value of what passes to that heir or
donee), not to each asset or record: transfers to the same person of the same kind and relationship are added up -/
def sameHeir (a b : Transfer) : Bool := a.person == b.person && a.relation == b.relation && a.kind == b.kind
def perHeir (ts : List Transfer) : List Transfer :=
  ts.foldl (fun acc t =>
    if acc.any (sameHeir · t) then
      acc.map fun u => if sameHeir u t then
        { u with value := u.statutoryValue + t.statutoryValue, assessed := -1, prior := u.prior ++ t.prior,
                 homeValue := u.homeValue + t.homeValue, businessValue := u.businessValue + t.businessValue } else u
    else acc ++ [t]) []

/-- OWN3 2026-11-29. D.Lgs. 346/1990 art. 57 c. 1 (as recast by D.Lgs. 139/2024, normattiva text in force from 3-10-2024 to
31-12-2026, effective for gifts from 1 January 2025 under its art. 9 c. 3; LH13/law/IT/art57_v3.html): «Il valore delle quote
spettanti o dei beni e diritti attribuiti a ciascun donatario è maggiorato, ai soli fini delle franchigie di cui all'articolo 56,
di un importo pari al valore delle donazioni a lui anteriormente fatte dal donante ... Per valore delle donazioni anteriori si
intende il valore attuale dei beni e dei diritti donati». The earlier gifts only use up the franchigia: with a flat rate above it,
the kernel's look-back (tax on prior + current less tax on prior) gives exactly that. No time limit is stated, so every `prior`
gift of a gift counts; an inheritance keeps no look-back (the article speaks of donatario and donante). Both year keys. -/
def p6succ57 : InheritanceTax := { p6succ with lookbackYears := 1000 }

-- provenance: property (well-formedness of the parameter record)
theorem p6succ57_valid : TaxKernel.Global.InheritanceTax.wf p6succ57 = true := by decide
def coacervo57 (ts : List Transfer) : List Transfer := ts.map fun t => if t.kind == .gift then t else { t with prior := [] }

/-- TUS 346/1990 arts. 7 (2), 56 (2), effective 1 January 2025
under D.Lgs. 139/2024 art. 9 (3): EUR 1,500,000 allowance for a
beneficiary whose severe disability is recognised under L. 104/1992 art. 3 (3).
https://www.normattiva.it/uri-res/N2Ls?urn:nir:stato:decreto.legislativo:1990-10-31;346!vig=2025-07-01
Arts. 7 (version 4) and 56 (version 6): official bodies in force
from 3 October 2024 through 31 December 2026, read 26 November 2026.
The allowance therefore applies in both 2025 and 2026.
Only one fully stated domestic cash transfer, without prior gifts or other
reliefs. Legal recognition and relationship class are supplied facts;
eligibility, multiple donors and asset valuation are outside this branch. -/
def severeCashEnabled (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) &&
    (eventDate g).startsWith (toString g.year) && g.transfers.length == 1 &&
    g.assets.isEmpty && g.purchases.isEmpty &&
    TaxKernel.K.«itTransferCompleteFacts».bool g.raw &&
    TaxKernel.K.«itCashOnlyNoOtherReliefs».bool g.raw &&
    TaxKernel.K.«itNoPriorTaxableGifts».bool g.raw &&
    TaxKernel.K.«itBeneficiarySevereDisabilityConfirmed».bool g.raw &&
    TaxKernel.K.«itResidentTaxableDomesticCash».bool g.raw &&
    TaxKernel.K.«itRelatedClassConfirmed».bool g.raw &&
    g.transfers.all (fun t => t.prior.isEmpty && t.homeValue == 0 &&
      t.businessValue == 0 && (t.kind == .inheritance ||
        (t.kind == .gift && TaxKernel.K.«itFormalGift».bool g.raw)))

def severeCashTax : InheritanceTax :=
  { p6succ with classes := p6succ.classes.map (fun c => { c with allowance := 1500000 }) }

-- provenance: property (well-formedness of the parameter record)
theorem severeCashTax_valid : TaxKernel.Global.InheritanceTax.wf severeCashTax = true := by decide

/-- TUS D.Lgs. 346/1990 art. 3 (4-ter), version 8 dated 3 October 2024,
effective 1 January 2025 under D.Lgs. 139/2024 art. 9 (3).
https://www.normattiva.it/uri-res/N2Ls?urn:nir:stato:decreto.legislativo:1990-10-31;346!vig=2025-07-01
One complete domestic business or company-interest transfer to a descendant
or spouse. Statutory company classification and control are supplied facts.
Business activity, capital-company control or other-company ownership must
be retained for five years, with the contemporaneous statutory undertaking.
No subsequent breach, penalty, interest or recapture event is represented.
Both 2025/2026 official act indexes select article version 8; the fetched body
is in force 3 October 2024 through 31 December 2026. Operative words:
"a favore dei discendenti e del coniuge ... non sono soggetti all’imposta";
"per un periodo non inferiore a cinque anni"; "apposita dichiarazione di impegno".
The 2025 start is D.Lgs.139/2024 art.9(3), quoted in the article update note.
Body/hash and full conditions: owners/IT/inputs/business_transfer_2026.json. -/
def businessTransferExempt25 (g : CanonGlobal) : Bool :=
  let category := TaxKernel.K.«itBusinessAssetCategory».str g.raw
  let statutoryCategory := category == "business" || category == "capitalCompany" ||
    category == "otherCompany"
  (g.year == 2025 || g.year == 2026) &&
  (eventDate g).startsWith (toString g.year) &&
  (TaxKernel.K.«eventDate».str g.raw).startsWith (toString g.year) && g.transfers.length == 1 &&
  g.assets.isEmpty && g.purchases.isEmpty && statutoryCategory &&
  TaxKernel.K.«itBusinessTransferCompleteFacts».bool g.raw &&
  TaxKernel.K.«itOneDomesticWholeBusinessInterest».bool g.raw &&
  TaxKernel.K.«itNoOtherReliefsOrPriorGifts».bool g.raw &&
  TaxKernel.K.«itBusinessFiveYearUndertakingMadeWithReturnOrDeed».bool g.raw &&
  TaxKernel.K.«itBusinessRequiredFiveYearConditionConfirmed».bool g.raw &&
  (category != "capitalCompany" ||
    TaxKernel.K.«itCapitalCompanyControlAcquiredOrIntegratedConfirmed».bool g.raw) &&
  TaxKernel.K.«itNoSubsequentBreachOrRecaptureEvent».bool g.raw &&
  TaxKernel.K.«itAllValuesStatutoryNetTaxableShare».bool g.raw &&
  TaxKernel.K.«itBeneficiaryRelationshipConfirmed».bool g.raw &&
  g.transfers.all (fun t => t.statutoryValue > 0 && t.businessValue == t.statutoryValue &&
    t.homeValue == 0 && t.prior.isEmpty &&
    (t.relation == .child || t.relation == .grandchild || t.relation == .spouse) &&
    (t.kind == .inheritance || (t.kind == .gift && TaxKernel.K.«itFormalGift».bool g.raw)))

def businessTransferTax25 : InheritanceTax :=
  { p6succ with exemptRelations := [.child, .grandchild, .spouse] }

-- provenance: property (well-formedness of the parameter record)
theorem businessTransferTax25_valid : TaxKernel.Global.InheritanceTax.wf businessTransferTax25 = true := by decide

/-- DL 201/2011 art. 19 cc. 13–16, as converted by L. 214/2011; L. 228/2012 art. 1 c. 518 adds the EUR 200
non-liability threshold and c. 15-bis the 0.4% main-home rate and EUR 200 deduction; L. 213/2023 art. 1 c. 91
sets the standard rate to 1.06% from 2024. Official texts:
https://www.gazzettaufficiale.it/eli/gu/2011/12/27/300/so/276/sg/pdf
https://www.gazzettaufficiale.it/eli/gu/2012/12/29/302/so/212/sg/pdf
https://www.gazzettaufficiale.it/eli/gu/2023/12/30/303/so/40/sg/pdf -/
def ivieForeign (a : Asset) : Bool := (ItGlobal.ItPlace.ofText a.region).isForeign
-- ENG9 (2026-11-26): c. 15-bis (normattiva, testo in vigore dal 1-1-2024 al 31-12-2026, read 26.11.2026): "L'imposta
-- di cui al comma 13 non si applica al possesso dell'abitazione principale e delle pertinenze della stessa ..., ad
-- eccezione delle unità immobiliari che in Italia risultano classificate nelle categorie catastali A/1, A/8 e A/9,
-- per le quali si applica l'aliquota nella misura ridotta dello 0,4 per cento e la detrazione ... di euro 200".
-- An unclassified main home remains excluded. The separate luxury-main-home
-- family below reads the corresponding Italian category from the raw asset record.
def ivieAsset (a : Asset) : Bool := ivieForeign a && a.kind.isRealEstate && a.kind != .home
def ivieOwnerAssets (as : List Asset) (owner : Nat) : List Asset :=
  as.filter fun a => ivieAsset a && a.person == owner
def ivieOwners (as : List Asset) : List Nat :=
  as.foldl (fun owners a =>
    if ivieAsset a then
      if owners.contains a.person then owners else owners ++ [a.person]
    else owners) []
def ivieBase (as : List Asset) (owner : Nat) : Int :=
  (ivieOwnerAssets as owner).foldl (fun total a => total + pos a.statutoryValue) 0
def ivieGross (as : List Asset) (owner : Nat) : Int :=
  let ticks := (ivieOwnerAssets as owner).foldl (fun total a =>
    total + pos a.statutoryValue * (if a.kind == .home then 40 else 106)) 0
  divR .down ticks 10000
def ivieDue (as : List Asset) (owner : Nat) : Int :=
  let gross := ivieGross as owner
  let mainHome := (ivieOwnerAssets as owner).any fun a => a.kind == .home
  let afterThreshold := if gross <= 200 then 0 else gross
  pos (afterThreshold - (if mainHome then 200 else 0))
def ivieCharges (as : List Asset) : List Charge :=
  (ivieOwners as).map fun owner =>
    charge .wealth "IVIE (immobili situati all'estero)" (ivieBase as owner) id (fun _ => ivieDue as owner)
      (event := s!"owner {owner + 1}")
      (statute := "DL 201/2011 art. 19 cc. 13–16; L. 214/2011; L. 228/2012 art. 1 c. 518 and c. 15-bis; L. 213/2023 art. 1 c. 91")

/-- DL201/2011 art.19(15-bis), official texts read for 2025 and 2026,
version 1 January 2024 through 31 December 2026:
https://www.normattiva.it/uri-res/N2Ls?urn:nir:stato:decreto.legge:2011-12-06;201~art19!vig=2026-11-26
"categorie catastali A/1, A/8 e A/9 ... aliquota ... 0,4 per cento ...
detrazione, fino a concorrenza del suo ammontare, di euro 200".
The asset input states the corresponding Italian category, not its foreign label.
The existing full-year/full-share valuation profile applies. One main home per
owner is represented; changes of main home and shared occupation need allocation.
DL167/1990 art.4(1), both years: resident natural persons are within scope. -/
def ivieLuxuryMainHome (g : CanonGlobal) (a : Asset) (i : Nat) : Bool :=
  ivieForeign a && a.kind == .home &&
    (["A/1", "A/8", "A/9"] : List String).contains
      (TaxKernel.K.«itIvieItalianCategory».str (assetJson g i))

def ivieLuxuryHomeCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .household || !(g.year == 2025 || g.year == 2026) then [] else
  (g.assets.zipIdx.filter (fun (a, i) => ivieLuxuryMainHome g a i)).flatMap fun (a, _) =>
    if (g.assets.filter (fun x => x.kind == .home && x.person == a.person)).length != 1 then [] else
    [charge .wealth "IVIE (abitazione principale A/1, A/8, A/9 all'estero)"
      (pos a.statutoryValue) id (fun base => pos (divR .down (base * 40) 10000 - 200))
      (event := s!"owner {a.person + 1}")
      (statute := "DL201/2011 art19(13)-(16), version 1Jan2024-31Dec2026; DL167/1990 art4(1). Declared equivalent Italian category A/1,A/8,A/9; resident natural person, one full-year/full-share foreign main home; 0,4 per cento and euro200 deduction limited to this home's tax; existing whole-EUR output convention.")]

def ivieLuxuryUnsupported (g : CanonGlobal) : List String :=
  if !(g.assets.zipIdx.any (fun (a, i) => ivieLuxuryMainHome g a i)) then [] else
  ["4200 IVIE luxury main home: resident natural-person, full-year/full-share profile; asset.assessed supplies the statutory art19(15) value, otherwise the existing market-value proxy is used. Part-year ownership or occupation, co-occupation allocation, appurtenances, assigned marital homes and foreign-tax credits require separate facts and are not computed."] ++
  (if g.entity != .household then ["4200 IVIE luxury main home: entity outside the natural-person profile; noncommercial bodies and simple partnerships need a separate taxpayer classification."] else []) ++
  (if g.assets.zipIdx.any (fun (a, i) => ivieLuxuryMainHome g a i &&
      (g.assets.filter (fun x => x.kind == .home && x.person == a.person)).length != 1)
   then ["4200 IVIE luxury main home: multiple home records for the same owner require occupation-period and deduction allocation; the luxury-home component is not computed for that owner."] else [])

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4300 Imposta sulle successioni e donazioni", covers := [.estate],
     run := fun args g prev =>
       if businessTransferExempt25 g then
         businessTransferTax25.charges g.transfers ("D.Lgs. 346/1990 art. 3 (4-ter); D.Lgs. 139/2024 art. 9 (3); one complete " ++ toString g.year ++ " domestic business/company transfer to descendant or spouse, statutory five-year condition and contemporaneous undertaking confirmed; no subsequent recapture event")
       else if severeCashEnabled g then
         severeCashTax.charges g.transfers "D.Lgs. 346/1990 arts. 7 (1)-(2), 56 (1)-(2), 57; D.Lgs. 139/2024 art. 9 (3); confirmed L. 104/1992 art. 3 (3); EUR 1500000 allowance, one complete cash beneficiary"
       else p6succ57.charges (coacervo57 (perHeir g.transfers)) "D.Lgs. 346/1990 art. 57 c. 1 (D.Lgs. 139/2024): earlier gifts from the donor to the donee added for the franchigia, no time limit;D.Lgs. 346/1990 art. 7 c. 1 lett. a)-d) (4 % above EUR 1 000 000 per beneficiary; 6 % above EUR 100 000; 6 %; 8 %); the franchigia on each beneficiary's whole share" },
   { name := "4200 IVIE (immobili all'estero)", covers := [.wealth],
     run := fun args g prev => ivieCharges g.assets ++ ivieLuxuryHomeCharges g }]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (p6succ.charges (perHeir [{ kind := .inheritance, value := 800000, relation := .child }, { kind := .inheritance, value := 700000, relation := .child }]) "").map (·.due) == [20000]
#guard (p6succ.charges (perHeir [{ kind := .inheritance, value := 800000, relation := .child }, { kind := .inheritance, value := 700000, relation := .child, person := 1 }]) "").map (·.due) == [0, 0]

def absent : List Absent := []

def notes : List String := ["IT 4200 IVIE: DL 201/2011 art. 19 cc. 13–16; L. 214/2011; L. 228/2012 art. 1 c. 518 and c. 15-bis; L. 213/2023 art. 1 c. 91 (official Gazzetta PDFs cited above; grade A for the headline provisions)", "IT 4300 Imposta sulle successioni e donazioni: normattiva, art. 7 testo in vigore dal 3-10-2024 (applies to successions from 1.1.2025) (grade A)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.transfers.any (·.kind == .gift) && !severeCashEnabled g && !businessTransferExempt25 g then ["4300 gifts: art. 56 (same letters a)-d), cited through art. 56-bis c. 2) not read; the art. 7 rates and franchigie are applied; the earlier gifts of art. 57 c. 1 are the transfer's `prior` records, taken at the values given (their current value) and as ordinary taxable donations (the exclusions of art. 1 c. 4 and of gifts registered free or at a fixed tax, arts. 55 and 59, are not identified)"] else [])
  ++ (if !g.transfers.isEmpty && !severeCashEnabled g && !businessTransferExempt25 g then ["4300 imposte ipotecaria e catastale (2 % + 1 %) on inherited real estate, the disabled-beneficiary franchigia (art. 7 c. 2), exempt beneficiaries (art. 3: public bodies, ONLUS) and reductions (arts. 25-26) not modelled"] else [])
  ++ (if g.assets.any ivieAsset then ["4200 IVIE: ownership share and months of possession are assumed full-year/full-share; the L. 228/2012 art. 1 c. 518 foreign-property-tax credit under c. 16 is not represented by Asset; where no statutory assessed value is supplied, market value stands in for acquisition cost or local cadastral value"] else [])
  ++ ivieLuxuryUnsupported g
  ++ (if g.assets.zipIdx.any (fun (a, i) => ivieForeign a && a.kind == .home && !ivieLuxuryMainHome g a i) then ["4200 IVIE: a main home abroad is not charged (DL 201/2011 art. 19 c. 15-bis); the exception for a unit that would be cadastral category A/1, A/8 or A/9 in Italy (0.4 % less EUR 200) needs a fact the Asset does not carry and is not modelled"] else [])
  ++ (if g.assets.any (fun a => ivieForeign a && (a.kind == .listedShares || a.kind == .unlistedShares || a.kind == .bonds || a.kind == .deposits || a.kind == .business || a.kind == .pensionFund)) then ["4200 IVAFE on foreign financial assets: DL 201/2011 art. 19 cc. 18 onward not read or modelled"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p6succ.tax { kind := .inheritance, value := 100000, relation := .spouse } == 0
#guard p6succ.tax { kind := .inheritance, value := 1000000, relation := .spouse } == 0
#guard p6succ.tax { kind := .inheritance, value := 100000, relation := .child } == 0
#guard p6succ.tax { kind := .inheritance, value := 1000000, relation := .child } == 0
#guard p6succ.tax { kind := .inheritance, value := 100000, relation := .sibling } == 0
#guard p6succ.tax { kind := .inheritance, value := 1000000, relation := .sibling } == 54000
#guard p6succ.tax { kind := .inheritance, value := 100000, relation := .unrelated } == 8000
#guard p6succ.tax { kind := .inheritance, value := 1000000, relation := .unrelated } == 80000

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ivieDue [{ kind := .realEstate, value := 10000, region := "FOREIGN:FR" }] 0 == 0
#guard ivieDue [{ kind := .realEstate, value := 10000, region := "FOREIGN:FR" }, { kind := .realEstate, value := 10000, region := "FOREIGN:FR" }] 0 == 212
#guard ivieGross [{ kind := .home, value := 100000, region := "FOREIGN:FR" }] 0 == 0
#guard ivieDue [{ kind := .home, value := 100000, region := "FOREIGN:FR" }] 0 == 0
#guard (ivieCharges [{ kind := .home, value := 1000000, region := "FOREIGN:FR" }]).length == 0
#guard ivieAsset { kind := .realEstate, value := 10000, region := "FR" } == false

end ItGlobal.Wealth
