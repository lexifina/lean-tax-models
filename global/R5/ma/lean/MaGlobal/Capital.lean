import TaxKernel.Global
import R5Common
import MaTax.Basic
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Morocco 2025: IR on rents, dividends and real-estate profits (1100, final rates)

The 1.x model taxes salaries only (it reads none of the household's rents, dividends, interest or gains).
Source: CGI 2025 (`law/cgi2025fr.txt`):
* art. 73-II-B-5° (LF 60-24): 10 % on gross taxable rents (art. 61-I) below 120 000 dirhams; art. 73-II-C-4°: 15 % on
  gross rents of 120 000 dirhams or more (the rate is chosen by the size of the whole amount).
* art. 247-XXXVII-C: dividends ("produits des actions") distributed from 1 January 2025: 12,50 %.
* art. 73-II-F-6°: 20 % on net real-estate profits (art. 61-II), subject to the minimum of art. 144-II-1° (not read:
  not applied).
* arts. 66-II-A, 67-II, 68-II, 70 and 73-II-C-1°(a): ordinary resident individual sales of domestic listed shares.
Not modelled (flagged): special securities regimes, other fixed-income products and unallocated
professional household deposits (art. 73-II-F-1°, G-3°), main-home exemptions
(art. 63-II).
-/

namespace MaGlobal
open TaxKernel TaxKernel.Global R5Common

def incomesOf (g : CanonGlobal) (k : IncomeKind) : Int := isum ((g.incomes.filter (·.kind == k)).map (·.amount))

def rentTax (gross : Int) : Int := if gross < 120000 then divR .down (1000 * pos gross) BP else divR .down (1500 * gross) BP

/-- CGI arts. 14-III, 66-I-B, 69, 73-II-G-3° and finality paragraph: ordinary loan interest paid
by a Moroccan company subject to IS to a resident individual outside RNR/RNS. A missing instrument is the
ordinary owner-company loan represented by the composer. Named other instruments stay outside this family.
The article 69 eligible fees are a supplied fact, zero when none are claimed. -/
def ordinaryCompanyLoan (g : CanonGlobal) : Bool :=
  let p := (g.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«interest».name
  let instrument := TaxKernel.K.«instrument».str p
  g.entity != .company && TaxKernel.K.«payer».str p == "company" && TaxKernel.K.«payerResident».bool p false &&
    TaxKernel.K.«borrowerSubjectToIS».bool p true && TaxKernel.K.«beneficiaryBusinessRegime».str p == "" &&
    (instrument == "" || instrument == "loan")

/-- CGI arts. 14-II and 66-I-B: an unqualified personal interest aggregate denotes an ordinary domestic
bank deposit. Named instruments, residence, and professional or exempt accounts override that default. -/
def ordinaryBankDeposit (g : CanonGlobal) : Bool :=
  let payer := (g.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«interest».name
  let holder := (TaxKernel.K.«adults».arr g.household.raw).toList.getD 0 Lean.Json.null
  g.entity == .household && TaxKernel.K.«resident».bool holder true && TaxKernel.K.«payerResident».bool payer true &&
    TaxKernel.K.«beneficiaryResident».bool payer true && TaxKernel.K.«payer».str payer "bank" == "bank" &&
    !TaxKernel.K.«exempt».bool payer &&
    ["", "termDeposit", "demandDeposit", "investmentDeposit"].contains (TaxKernel.K.«instrument».str payer)

/-- CGI arts. 32-I and 73-II-F-1°/G-3°: actual net profit is the ordinary individual business regime;
either net-profit regime takes the deposit outside the final personal rate. -/
def netRegimeDeposit (g : CanonGlobal) : Bool :=
  let payer := (g.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«interest».name
  let regime := (TaxKernel.K.«beneficiaryBusinessRegime».str payer).toLower
  ["rnr", "rns"].contains regime || (regime == "" && g.household.adults.zipIdx.any fun (adult, index) =>
    let holder := (TaxKernel.K.«adults».arr g.household.raw).toList.getD index Lean.Json.null
    (adult.selfEmployment != 0 || TaxKernel.K.«businessRevenue».int holder > 0) && !TaxKernel.K.«simplifiedRegime».bool holder)

def finalBankDeposit (g : CanonGlobal) : Bool :=
  let payer := (g.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«interest».name
  ordinaryBankDeposit g && TaxKernel.K.«beneficiaryBusinessRegime».str payer == "" && !netRegimeDeposit g

def allocatedNetDeposit (g : CanonGlobal) : Bool :=
  ordinaryBankDeposit g && netRegimeDeposit g && g.household.adults.length == 1

/-- CGI arts. 14-II, 25, 32-I, 66-I-B, 69 and 73-II-F-1°: net interest on an allocated ordinary
bank deposit of a resident individual under RNR/RNS enters global taxable income (`revenu global
imposable`) under the progressive scale (`art. 73-I`). -/
def netDepositTaxable (g : CanonGlobal) : Int :=
  if allocatedNetDeposit g then
    let p := (g.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«interest».name
    let gross := pos g.household.interest
    gross - min gross (pos (TaxKernel.K.«eligibleArticle69Fees».int p))
  else 0

def routeNetDeposit (g : CanonGlobal) : HouseholdLine :=
  let taxable := netDepositTaxable g
  if taxable = 0 then g.household else
    let household := g.household
    let holder := household.adult1
    { household with adults := [{ holder with selfEmployment := holder.selfEmployment + taxable }] }

/-- Interest paid by a company outside Morocco to a resident individual (2 Dec 2026). CGI art. 25: «les revenus et
profits de source étrangère sont compris dans le revenu global imposable pour leur montant brut, à l’exclusion des
revenus et profits de capitaux mobiliers de source étrangère soumis aux taux spécifiques libératoires»; art. 73-II-C-2°:
«15% ... pour les revenus bruts de capitaux mobiliers de source étrangère». Gross amount, no art. 69 fees. -/
def foreignCompanyInterest (g : CanonGlobal) : Bool :=
  let p := (g.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«interest».name
  let holder := (TaxKernel.K.«adults».arr g.household.raw).toList.getD 0 Lean.Json.null
  let abroad := match p.getObjVal? TaxKernel.K.«payerResident».name with | .ok (.bool false) => true | _ => false
  g.entity != .company && TaxKernel.K.«resident».bool holder true && TaxKernel.K.«payer».str p == "company" && abroad

def fixedIncomeInterest (_assess : HouseholdLine → Out) (g : CanonGlobal) : List Charge :=
  let p := (g.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«interest».name
  let gross := pos g.household.interest
  let fees := min gross (pos (TaxKernel.K.«eligibleArticle69Fees».int p))
  let taxable := gross - fees
  let deposit := finalBankDeposit g
  if gross == 0 then [] else if allocatedNetDeposit g then
    let settlement := "CGI arts. 14-II, 25, 32-I, 66-I-B, 69, 73-I/II-F-1° et 159 : revenu net au barème ; retenue imputable avec droit à restitution"
    if fees != 0 then
      []
    else
      let retained := divR .down (2000 * gross) BP
      [flatCharge .pit "Retenue imputable sur intérêts de dépôt" retained (event := "interest withholding") (base := gross)
          (statute := "CGI arts. 73-II-F-1° et 159 : F.- 20% ; l’impôt prélevé est imputable sur la cotisation"),
       charge .pit "Imputation de la retenue sur intérêts de dépôt" gross (fun _ => taxable) (fun _ => 0)
          (credit := retained) (refundable := true) (event := "interest") (statute := settlement)]
  else if foreignCompanyInterest g then
    [charge .pit "IR sur revenus de capitaux mobiliers de source étrangère (intérêts)" gross (fun x => x)
      (fun x => divR .down (1500 * x) BP) (event := "interest")
      (statute := "CGI arts. 25 et 73-II-C-2° : 15% du montant brut des revenus de capitaux mobiliers de source étrangère, libératoire (2025 et 2026)")]
  else if !(deposit || ordinaryCompanyLoan g) || taxable == 0 then [] else
    [charge .pit (if deposit then "IR sur intérêts de dépôt bancaire" else "IR sur intérêts de prêt ordinaire") gross (fun _ => taxable)
      (fun x => divR .down (3000 * x) BP) (event := "interest")
      (statute := if deposit then
        "CGI arts. 14-II, 66-I-B, 69 et 73-II-G-3° : dépôts à terme ou à vue et dépôts d’investissement ; G.-30%, libératoire hors résultat net réel ou simplifié (2025 et 2026)"
       else if g.year == 2026 then
        "CGI arts. 14-III, 66-I-B, 69, 73-II-G-3°: 30% final for individual outside RNR/RNS; LF 50-25 art. 7 changes 14-V/VI and 73-II-A/F, not 14-III or 73-II-G-3°, 2026"
       else
        "CGI 2025 arts. 14-III, 66-I-B, 69, 73-II-G-3° and finality paragraph: 30% on taxable ordinary company-loan interest")]

private def securitiesSales (g : CanonGlobal) : List (Disposal × Lean.Json) :=
  let records := TaxKernel.K.«disposals».arr g.raw
  g.disposals.zipIdx.filterMap fun (sale, index) =>
    let facts := records[index]?.getD Lean.Json.null
    let date := TaxKernel.K.«date».str facts
    if (sale.kind.isShares || sale.kind == .bonds) && (date.isEmpty || date.startsWith (toString g.year ++ "-")) then
      some (sale, facts)
    else none

private def ordinarySecuritiesSale (g : CanonGlobal) (sale : Disposal) (facts : Lean.Json) : Bool :=
  let holder := (TaxKernel.K.«adults».arr g.household.raw)[sale.person]?.getD Lean.Json.null
  g.entity == .household && sale.person < g.household.adults.length && TaxKernel.K.«resident».bool holder true &&
    TaxKernel.K.«sourceCountry».str facts "MA" == "MA" && TaxKernel.K.«issuerResident».bool facts true &&
    !TaxKernel.K.«exempt».bool facts && ["", "taxable", "ordinary"].contains (TaxKernel.K.«accountType».str facts)

private def listedShareTax (g : CanonGlobal) : List Charge :=
  if !g.disposals.any (fun sale => sale.kind == .listedShares) then [] else
  let ordinary := ((securitiesSales g).filter fun (sale, facts) => ordinarySecuritiesSale g sale facts).map Prod.fst
  (List.range g.household.adults.length).filterMap fun person =>
    let sales := ordinary.filter (fun sale => sale.person == person)
    let listed := sales.filter (fun sale => sale.kind == .listedShares)
    let holder := (TaxKernel.K.«adults».arr g.household.raw)[person]?.getD Lean.Json.null
    let gain := (listed.map Disposal.gain).sum - pos (TaxKernel.K.«maEligibleListedShareLossCarryforward».int holder)
    if (sales.map (·.proceeds)).sum > 30000 && gain > 0 then -- CGI art. 68-II: « n’excèdent pas le seuil de trente mille (30 000) dirhams ».
      some (charge .pit "IR sur cessions d’actions cotées" gain id (fun base => divR .down (1500 * base) BP)
        (event := s!"listed-share sales, adult {person + 1}")
        (statute := "CGI arts. 66-II-A, 67-II, 68-II, 70, 73-II-C-1°(a) : C.- 15% pour les profits nets résultant des cessions d’actions cotées en bourse (2025 et 2026)"))
    else none

/-- CGI art. 73-II-F-2° (CGI 2025; LF 50-25 leaves it as it is): "F.- 20% : ... 2°- pour les profits nets résultant
    des cessions : - d'obligations et autres titres de créance"; art. 68-II: no tax where the year's sales of
    securities do not exceed 30 000 dirhams. Same holder and account conditions as the listed-share charge. -/
private def bondTax (g : CanonGlobal) : List Charge :=
  if !g.disposals.any (fun sale => sale.kind == .bonds) then [] else
  let ordinary := ((securitiesSales g).filter fun (sale, facts) => ordinarySecuritiesSale g sale facts).map Prod.fst
  (List.range g.household.adults.length).filterMap fun person =>
    let sales := ordinary.filter (fun sale => sale.person == person)
    let gain := ((sales.filter (fun sale => sale.kind == .bonds)).map Disposal.gain).sum
    if (sales.map (·.proceeds)).sum > 30000 && gain > 0 then
      some (charge .pit "IR sur cessions d’obligations et autres titres de créance" gain id (fun base => divR .down (2000 * base) BP)
        (event := s!"bond sales, adult {person + 1}")
        (statute := "CGI arts. 66-II-A, 68-II, 73-II-F-2° : 20% pour les profits nets résultant des cessions d’obligations et autres titres de créance (2025 et 2026)"))
    else none

def listedShareUnsupported (g : CanonGlobal) : List String :=
  if g.entity != .company && (securitiesSales g).any (fun (sale, facts) =>
      sale.kind == .listedShares && !ordinarySecuritiesSale g sale facts) then
    ["listed-share sale outside the resident individual domestic taxable-account rule; special account, source or holder treatment not computed"]
  else []

def disposalUnsupported (g : CanonGlobal) : List String :=
  listedShareUnsupported g ++
    (if g.entity == .household && g.household.capitalGains != 0 then -- CGI arts. 68-II, 70, 73-II-C-1°(a): the aggregate specifies neither the asset nor the proceeds.
      ["household.capitalGains is not assessed separately; for gains not already itemised, provide a disposal with asset type, holder, proceeds and acquisition cost"]
    else [])

def capitalAtDividendRate (dividendRateBp : Int) (dividendStatute : String) (assess : HouseholdLine → Out := MaTax.out) : Family :=
  { name := "1100 IR revenus fonciers, dividendes, profits fonciers", covers := [],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      let rent := g.household.rentalIncome + incomesOf g .rent
      let div := g.household.dividends + incomesOf g .dividend
      let props := g.disposals.filter (·.kind.isRealEstate)
      (if rent ≠ 0 then [charge .pit "IR revenus fonciers" rent id rentTax (event := "rents")
          (statute := "CGI art. 73-II-B-5° (10 % below 120 000), 73-II-C-4° (15 %)")] else [])
      ++ (if div ≠ 0 then [charge .pit "IR produits des actions" div pos (fun x => divR .down (dividendRateBp * x) BP) (event := "dividends")
          (statute := dividendStatute)] else [])
      ++ fixedIncomeInterest assess g
      ++ listedShareTax g
      ++ bondTax g
      ++ (props.zipIdx.map fun (d, i) =>
          charge .pit "IR profits fonciers" (d.proceeds - d.cost - d.costs) pos (fun x => divR .down (2000 * x) BP)
            (event := s!"disposal {i + 1}") (onDisposal := true) (statute := "CGI art. 73-II-F-6° (20 %); art. 144-II-1° minimum not applied")) }

def capital : Family := capitalAtDividendRate 1250 "CGI art. 247-XXXVII-C : 12,50% pour les montants distribués à compter du 1er janvier 2025"

def interestUnsupported (g : CanonGlobal) : List String :=
  let payer := (g.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«interest».name
  if g.household.interest != 0 && !(ordinaryCompanyLoan g || finalBankDeposit g || allocatedNetDeposit g || foreignCompanyInterest g) then
    ["other fixed-income-product treatment or recipient allocation not modelled"]
  else if g.household.interest > 0 && allocatedNetDeposit g && TaxKernel.K.«eligibleArticle69Fees».int payer > 0 then
    ["annual IR on net interest included; withholding and settlement not separately itemised with account fees"]
  else []

def capitalUnsupported (g : CanonGlobal) : List String :=
  (if g.disposals.any (fun sale => sale.kind == .unlistedShares) then ["unlisted-share special regimes (art. 73-II-F) not modelled"] else [])
  ++ disposalUnsupported g
  ++ interestUnsupported g
  ++ (if g.disposals.any (fun d => d.kind.isRealEstate && d.mainHome) then ["main-home exemption (art. 63-II) not applied"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard rentTax 119999 == 11999
#guard rentTax 120000 == 18000

end MaGlobal
