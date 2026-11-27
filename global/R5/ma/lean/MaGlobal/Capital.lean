import TaxKernel.Global
import R5Common

/-!
# Morocco 2025: IR on rents, dividends and real-estate profits (1100, final rates)

The 1.x model taxes salaries only (it reads none of the household's rents, dividends, interest or gains).
Source: CGI 2025:
* art. 73-II-B-5° (LF 60-24): 10 % on gross taxable rents (art. 61-I) below 120 000 dirhams; art. 73-II-C-4°: 15 % on
  gross rents of 120 000 dirhams or more (the rate is chosen by the size of the whole amount).
* art. 247-XXXVII-C: dividends ("produits des actions") distributed from 1 January 2025: 12,50 %.
* art. 73-II-F-6°: 20 % on net real-estate profits (art. 61-II), subject to the minimum of art. 144-II-1° (not read:
  not applied).
Not modelled (flagged): gains on shares (art. 73-II-C, F), non-loan fixed-income products and RNR/RNS
beneficiaries (art. 73-II-F-1°, G-3°), main-home exemptions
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
  let p := (g.raw.getObjValD "incomePayers").getObjValD "interest"
  let instrument := strField p "instrument"
  g.entity != .company && strField p "payer" == "company" && boolField p "payerResident" false &&
    boolField p "borrowerSubjectToIS" true && strField p "beneficiaryBusinessRegime" == "" &&
    (instrument == "" || instrument == "loan")

def companyLoanInterest (g : CanonGlobal) : List Charge :=
  let p := (g.raw.getObjValD "incomePayers").getObjValD "interest"
  let gross := pos g.household.interest
  let fees := min gross (pos (intField p "eligibleArticle69Fees"))
  let taxable := gross - fees
  if !ordinaryCompanyLoan g || taxable == 0 then [] else
    [charge .pit "IR sur intérêts de prêt ordinaire" gross (fun _ => taxable)
      (fun x => divR .down (3000 * x) BP) (event := "interest")
      (statute := if g.year == 2026 then
        "CGI arts. 14-III, 66-I-B, 69, 73-II-G-3°: 30% final for individual outside RNR/RNS; LF 50-25 art. 7 changes 14-V/VI and 73-II-A/F, not 14-III or 73-II-G-3°, 2026"
       else
        "CGI 2025 arts. 14-III, 66-I-B, 69, 73-II-G-3° and finality paragraph: 30% on taxable ordinary company-loan interest")]

def capital : Family :=
  { name := "1100 IR revenus fonciers, dividendes, profits fonciers", covers := [],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      let rent := g.household.rentalIncome + incomesOf g .rent
      let div := g.household.dividends + incomesOf g .dividend
      let props := g.disposals.filter (·.kind.isRealEstate)
      (if rent ≠ 0 then [charge .pit "IR revenus fonciers" rent id rentTax (event := "rents")
          (statute := "CGI art. 73-II-B-5° (10 % below 120 000), 73-II-C-4° (15 %)")] else [])
      ++ (if div ≠ 0 then [charge .pit "IR produits des actions" div pos (fun x => divR .down (1250 * x) BP) (event := "dividends")
          (statute := "CGI art. 247-XXXVII-C (12,50 % from 1 January 2025)")] else [])
      ++ companyLoanInterest g
      ++ (props.zipIdx.map fun (d, i) =>
          charge .pit "IR profits fonciers" (d.proceeds - d.cost - d.costs) pos (fun x => divR .down (2000 * x) BP)
            (event := s!"disposal {i + 1}") (statute := "CGI art. 73-II-F-6° (20 %); art. 144-II-1° minimum not applied")) }

def capitalUnsupported (g : CanonGlobal) : List String :=
  (if g.disposals.any (·.kind.isShares) then ["gains on shares (art. 73-II-C, F) not modelled"] else [])
  ++ (if g.household.interest ≠ 0 && !ordinaryCompanyLoan g then ["other fixed-income-product treatment not modelled"] else [])
  ++ (if g.disposals.any (fun d => d.kind.isRealEstate && d.mainHome) then ["main-home exemption (art. 63-II) not applied"] else [])

#guard rentTax 119999 == 11999
#guard rentTax 120000 == 18000

end MaGlobal
