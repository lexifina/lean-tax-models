import PhGlobal.Pit
import TaxKernel.Global2.Valuation
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Philippines 2025: estate tax and donor's tax (4300)
RA10963 primary sections22/23/28 and86(A)(7) re-read from official NTRC copy. NIRC s. 84: estate tax 6 % of the net estate; s. 86 (A) (1): standard deduction
PHP5m; the restricted complete2025resident/citizenestate branch also deducts eligible family-home FMV up to PHP10m. s. 99 (A): donor's tax 6 % of gifts above PHP 250,000 in the year.
-/

namespace PhGlobal.Transfers
open TaxKernel TaxKernel.Global

/-- NIRC84 and86(A)(1),(7), RA10963 sections22/23, effective1January2018.
Complete primary NTRC copy read; family-home scanned provision verified.
https://ntrc.gov.ph/download/10963-an-act-amending-sections-5-6-24-25-27-31-32-33-34-51-52-56-57-58-74-79-84-86-90-91-97-99-100-101-106-107-108-109-110-112-114-116-127-128-129-145-148-149-151/
PDF SHA256 f6809e5bc913eda4b56dd1662b5346b7df67c418635525f189a242825be6e779.
This restricted2025 branch requires the complete estate, the decedent's eligible
family-home ownership value, and confirmation that no other deduction applies.
Later statutory amendment audit, other deductions and special regimes remain open. -/
def completeFamilyHomeEstate25 (g : CanonGlobal) : Bool :=
  g.year == 2025 && (TaxKernel.K.«eventDate».str g.raw).startsWith "2025" &&
  (TaxKernel.K.«deathDate».str g.raw).startsWith "2025" &&
  g.transfers.length == 1 && g.assets.isEmpty && g.purchases.isEmpty &&
  TaxKernel.K.«phEstateCompleteFacts».bool g.raw &&
  TaxKernel.K.«phCitizenOrResidentDecedentConfirmed».bool g.raw &&
  TaxKernel.K.«phOneDecedentWholeEstateConfirmed».bool g.raw &&
  TaxKernel.K.«phGrossEstateValuationsAndFamilyHomeShareConfirmed».bool g.raw &&
  TaxKernel.K.«phNoSpousalShareDebtsPreviousTaxCreditsOrOtherDeductions».bool g.raw &&
  TaxKernel.K.«phNoForeignAssetsAmnestyOrSpecialClaims».bool g.raw &&
  TaxKernel.K.«phFamilyHomeStatutoryEligibilityConfirmed».bool g.raw &&
  TaxKernel.K.«phNoPriorOrOtherTransfersConfirmed».bool g.raw &&
  g.transfers.all (fun t => t.kind == .inheritance && t.relation == .child &&
    t.prior.isEmpty && t.businessValue == 0 && t.homeValue > 0 &&
    t.homeValue <= max t.value t.assessed)

def familyHomeAllowance25 (g : CanonGlobal) : Int :=
  5000000 + min 10000000 (g.transfers.foldl (fun total t => total + t.homeValue) 0)


/-- NIRC s. 88 (B) and s. 102: property is valued at its fair market value; real property at the fair market value
or the zonal value, whichever is higher (kernel 2.19.0 `estateChargeBy .higher`: the higher of `value` and `assessed`). -/
def inhF : Family :=
  { name := "4300 estate tax, donor's tax", covers := [.estate],
    run := fun _ g _ =>
      (let ts := g.transfers.filter (·.kind == .inheritance)
       if ts.isEmpty then [] else
       if completeFamilyHomeEstate25 g then
         [estateChargeBy .higher "Estate tax (6 %)" (Schedule.flat 600) {}
           (familyHomeAllowance25 g) [] ts
           "NIRC84,86(A)(1),(7),RA10963sections22/23: complete2025resident/citizenestate;5000000standard pluseligiblefamilyhomeFMVupto10000000; completevaluation/eligibility supplied"]
       else [estateChargeBy .higher "Estate tax (6 %)" (Schedule.flat 600) {} 5000000 [.charity] ts "NIRC s. 84, s. 86 (A) (1)"])
      ++ (let ts := g.transfers.filter (·.kind == .gift)
          if ts.isEmpty then [] else [estateChargeBy .higher "Donor's tax (6 %)" (Schedule.flat 600) {} 250000 [.charity] ts "NIRC s. 99 (A)"]) }

def families : List Family := [inhF]

def absent : List Absent :=
  [{ oecd := .wealth, why := "No net wealth tax; grade B" }]

def notes : List String := []

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (inhF.run [] { id := "t", household := { id := "t" }, transfers := [{ kind := .inheritance, value := 15000000, relation := .child }] } []).map (·.due) == [600000]

end PhGlobal.Transfers
