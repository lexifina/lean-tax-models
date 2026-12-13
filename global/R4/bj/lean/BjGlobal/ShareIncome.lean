import TaxKernel.Global2.MultiYear
import BjGlobal.Corporate
import TaxKernel.Keys
import TaxKernel.KeyRead
import BjGlobal.FamilyIds
import BjGlobal.ChargeIds

/-!
Benin, national income tax, qualifying company security income and private
individual action disposals,2025/2026. Official DGI CGI2025/2026:
15(1) "revenu net des valeurs et capitaux mobiliers figurant à l'actif"
IRCM-taxed or exempt;15(2) "quote-part ... forfaitairement à30% de ce montant"
outside specified Beninese public issuers.72(1) exempts from IRCM qualifying
balance-sheet security disposal gains of an IS/IBA enterprise;69(11) defines
direct/indirect securities disposals. Company route: verified IS resident,
ordinary private-issuer security net income already fully in fiscal profit,
72 exemption/no prior15/17 relief, no loss/credit/deemed-distribution/exit.
Corporate taxable base excludes net income minus the30%expense share;
46/47 ordinary25/30% and minimum CIT continue via existing company family.
Company sector/actual47cashable-products base verified; no special fuel,
vehicle/mineral/other convention treatment. Net income multiple10 makes
30%expense share integral, a precision guard rather than law threshold.
Individual83(7): "différence entre le prix de cession et le prix d'acquisition",
"prix réels ... stipulés dans l'acte";86(1) "5% ... cessions d'actions par
les particuliers". The action-gain bullet has no dividend-market condition.
81 source/residence, non-business private action status, no72/other/treaty
exemption, actualcontract prices/ordinarydisposal/noloss-credit/complete
accounts are verified inputs. One positive sale/person0/oneadult, no other
capital records/scalars; gain multiple20 makes5%tax integral (precision).
LFR2026-10of24June arts3–7 modifies69(10),83(10),91 and undistributed-profit
transition; art12 additionally broadens81 to Beninese-enterprise securities
regardless of seller/buyer residence, subject to treaties. This resident-only
route uses the retained81first paragraph; no non-resident expansion is wired. LF/LFR art1 default income-year
application to31Dec2025 is read; the two annual share clauses unchanged.
Sources, dates, operative words, hashes, conditions and limits:
cover/SG1/BJ_share_income_20261127/evidence.json.
-/
namespace BjGlobal.ShareIncome
open TaxKernel TaxKernel.Global Lean

def companyFacts : List String :=
  ["bjShareResidentCompanyVerified", "bjShareBalanceSheetSecurityVerified",
   "bjShareOrdinarySecurityIncomeVerified", "bjShareArticle72ExemptionVerified",
   "bjShareNetFiscalIncomeVerified", "bjShareNonPublicIssuerVerified",
   "bjShareIncludedInProfitVerified", "bjShareNoPriorReliefVerified",
   "bjShareNoLossOrCreditVerified", "bjShareNoDistributionOrExitVerified",
   "bjShareMinimumTaxBaseVerified"]
def individualFacts : List String :=
  ["bjShareResidentIndividualVerified", "bjSharePrivateNonBusinessActionVerified",
   "bjShareSourceArticle81Verified", "bjShareNoIndividualExemptionVerified",
   "bjShareContractPricesVerified", "bjShareOrdinaryIndividualDisposalVerified",
   "bjShareNoIndividualLossOrCreditVerified", "bjShareCompleteIndividualAccountsVerified",
   "bjShareNoPriorIndividualGainTaxVerified"]

def verified (j : Json) (key : String) : Bool :=
  match j.getObjVal? key with
  | .ok (.bool true) => true
  | _ => false

/-- `company.shareGain` is included in profit; CGI arts. 15(1) and 72(1): « les plus-values de cession de titres
mobiliers inscrits à l’actif du bilan d’une entreprise soumise à l’impôt sur les bénéfices d’affaires ou à l’impôt
sur les sociétés » are IRCM-exempt. Keep the asset and taxpayer facts mandatory, and respect contrary inputs. -/
def companyFactHolds (raw : Json) (key : String) : Bool :=
  match raw.getObjVal? key with
  | .error _ => key == "bjShareIncludedInProfitVerified" || key == "bjShareArticle72ExemptionVerified"
  | .ok value => value == Json.bool true

def nonnegativeWhole (j : Json) (key : String) (missing : Option Int := some 0) : Option Int :=
  match j.getObjVal? key with
  | .error _ => missing
  | .ok Json.null => missing
  | .ok (.num n) =>
    let denominator : Int := (10 : Int) ^ n.exponent
    if n.mantissa >= 0 && n.mantissa % denominator == 0
    then some (n.mantissa / denominator) else none
  | _ => none

def emptyArrayField (j : Json) (key : String) : Bool :=
  match j.getObjVal? key with
  | .error _ => true
  | .ok Json.null => true
  | .ok (.arr xs) => xs.isEmpty
  | _ => false

def noRecords (j : Json) : Bool := emptyArrayField j "incomes"

def noCapital (g : CanonGlobal) : Bool :=
  let keys := ["capitalGains", "interest", "dividends", "rentalIncome"]
  let clean := fun j => keys.all (fun k => nonnegativeWhole j k == some 0) && noRecords j
  clean g.raw && clean g.household.raw &&
    (TaxKernel.K.«adults».arr g.household.raw).all clean

def currentYear (g : CanonGlobal) : Bool := g.year == 2025 || g.year == 2026
def coJson (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name
def companyAmount (g : CanonGlobal) : Int :=
  let j := coJson g
  let amount := (nonnegativeWhole j "shareGain" none).getD (-1)
  if !currentYear g || g.entity != .company || amount <= 0 || amount % 10 != 0 ||
      !companyFacts.all (companyFactHolds g.raw) ||
      !(companySectors g == some ["general"] || companySectors g == some ["commercialTrading"] ||
        companySectors g == some ["manufacturing"]) ||
      !g.company.flags.isEmpty || !emptyArrayField j "flags" || g.company.profit < amount || g.company.turnover < amount ||
      nonnegativeWhole j "profit" none != some g.company.profit ||
      nonnegativeWhole j "turnover" none != some g.company.turnover ||
      !["addBacks", "exemptIncome", "dividendsReceived", "lossesForward", "dividendsPaid"].all
        (fun k => nonnegativeWhole j k == some 0) ||
      !g.disposals.isEmpty || !emptyArrayField g.raw "disposals" || !g.incomes.isEmpty || !noCapital g then 0 else amount

def companyReduction (g : CanonGlobal) : Int :=
  let amount := companyAmount g
  amount - divR .down (3000 * amount) BP

def corporateCharge (c : Charge) : Bool :=
  c.oecd == .cit && c.level == .central && c.bearer == .entity &&
    c.isId BjGlobal.ChargeIds.ImpotSurLesSocietes
def companyQualified (m : GlobalModel) (args : List String) (g : CanonGlobal) : Bool :=
  if companyAmount g <= 0 then false else
  match (m.computeGlobal args g).charges.filter corporateCharge with
  | [c] => c.base == g.company.profit && c.relieved == g.company.profit && c.credit == 0
  | _ => false

def adjustedCompany (g : CanonGlobal) : CanonGlobal :=
  let reduction := companyReduction g
  let co := (coJson g).setObjVal! TaxKernel.K.«exemptIncome».name (toJson reduction)
  { g with company := parseCompany co, raw := g.raw.setObjVal! TaxKernel.K.«company».name co }

def companyStatute : String :=
  "CGI DGI2025/2026 arts10,15(1)/(2),69(11),72(1),46/47: revenu net de titres a l'actif, exonere d'IRCM par72, exclusion IS nette apres quote-part30% (70%); statut/residence/prix/base et minimum verifies, aucune perte/credit/deferral/distribution; taux ordinaire25/30% et minimum IS conserves"

def wrapCorporate (m : GlobalModel) (f : Family) : Family :=
  { f with run := fun args g previous =>
      if !companyQualified m args g then f.run args g previous else
      (f.run args (adjustedCompany g) previous).map (fun c =>
        if corporateCharge c then { c with statute := companyStatute } else c) }

/-- CGI art. 83 7): « la différence entre le prix de cession et le prix d'acquisition »; art. 86 1): 5 % on share
disposals by individuals. Every share disposal of the household with a positive difference is charged, whoever else
lives in the household and whatever other income there is; an explicit false verification flag or a stated exempt
share leaves the old (uncomputed) treatment. The scalar `capitalGains` is charged in the 1.x line: when it is stated
the dated records are taken to be the same gains. -/
def individualGain (g : CanonGlobal) : Int :=
  if !currentYear g || g.entity == .company || g.household.capitalGains != 0 ||
      individualFacts.any (fun k => match g.raw.getObjVal? k with | .ok (.bool false) => true | _ => false) ||
      nonnegativeWhole g.raw "exemptShareBp" != some 0 then 0 else
  sumInts (g.disposals.map fun d => if d.kind.isShares then pos (d.proceeds - d.cost) else 0)

def individualQualified (m : GlobalModel) (args : List String) (g : CanonGlobal) : Bool :=
  individualGain g > 0 && !(m.computeGlobal args g).charges.any (fun c =>
    c.oecd == .pit && (c.onDisposal || c.isId BjGlobal.ChargeIds.IrcmPlusValuesActions))

def individualStatute : String :=
  "CGI DGI2025/2026 arts69(11),81,83(7),86(1): plus-values de cessions d'actions par particuliers5%, prix reels cession moins acquisition; residence/source/statut/prix/exemptions verifies, operation privee sans perte/credit, comptes complets; aucune condition de marche des dividendes appliquee"

def individualFamily (m : GlobalModel) : Family :=
  { name := "1100 IRCM sur plus-values privées d'actions", covers := [],
    run := fun args g _ =>
      if !individualQualified m args g then [] else
      [charge .pit "IRCM sur les plus-values d'actions" (individualGain g) pos
        (fun x => divR .down (500 * x) BP) (event := "share disposal")
        (chargeId := some BjGlobal.ChargeIds.IrcmPlusValuesActions)
        (statute := individualStatute)] }

/-- CGI art. 86 1): 5 % for « les dividendes distribués par les sociétés cotées sur une bourse des valeurs agréées par
le Conseil régional de l'épargne publique et des marchés financiers au sein de l'UEMOA »: an income record of kind
dividend with `"listed": true`; art. 86 2): 10 % for other dividends (the family's own rate). -/
def listedFlags (g : CanonGlobal) : List Bool :=
  (TaxKernel.K.«incomes».arr g.raw).toList.map fun j => TaxKernel.K.«listed».bool j

def wrapDividend (f : Family) : Family :=
  { f with run := fun args g previous =>
      let flags := listedFlags g
      if g.entity == .company || flags.length != g.incomes.length || !flags.any id then f.run args g previous else
      let rest : CanonGlobal := { g with incomes := g.incomes.zipIdx.map fun (x, i) =>
        if x.kind == .dividend && flags.getD i false then { x with amount := 0 } else x }
      (f.run args rest previous).filter (fun c => c.base != 0) ++
        (g.incomes.zipIdx.filter fun (x, i) => x.kind == .dividend && !x.foreign && flags.getD i false).map fun (x, i) =>
          charge .pit "IRCM on dividends of listed companies (5 %)" x.amount id (fun y => divR .down (500 * pos y) BP)
            (event := s!"income {i + 1} (dividend, listed)")
            (statute := "CGI 2025/2026 art. 86 1): 5 % pour les dividendes distribués par les sociétés cotées sur une bourse des valeurs agréée (UEMOA)") }

/-- Individual businesses. CGI art. 178: IBA taxpayers « dont le chiffre d'affaires est inférieur ou égal à un seuil
fixé par arrêté » (50 000 000 F: arrêté n° 529-c/MEF/DC/SGM/DGI/DLC du 3 mars 2022, DGI Rescrits 2026 p. 105) owe the
taxe professionnelle synthétique in place of the IBA; art. 183: « application au montant des recettes annuelles, d'un
taux de 5% », not below 10 000 F, plus « une redevance de 4.000 FCFA ». Above the threshold art. 63 1): 30 % of the
profit, art. 64 1): not below 1,5 % of the produits encaissables, art. 64 3) a): nor below 250 000 F (500 000 F in
the 2025 edition, before LF 2026), art. 64 4): plus 4 000 F. Receipts: the adult's `businessRevenue`; when only the net
`selfEmployment` is stated the receipts are taken to be at least that profit. Not read: the exemptions of art. 180,
the option of art. 181, the special minima of art. 64 2) and the halving of art. 65. -/
def tpsThreshold : Int := 50000000
def businessCharges (g : CanonGlobal) : List Charge :=
  if !currentYear g || g.entity == .company then [] else
  let raws := (TaxKernel.K.«adults».arr g.household.raw).toList
  g.household.adults.zipIdx.flatMap fun (a, i) =>
    let j := raws.getD i Json.null
    let given := (nonnegativeWhole j "businessRevenue" none).bind fun r => if r > 0 then some r else none
    let costs := (nonnegativeWhole j "businessCosts" none).getD 0
    if a.selfEmployment == 0 && given.getD 0 <= 0 then [] else
    let rev := given.getD (pos a.selfEmployment)
    let profit := if a.selfEmployment != 0 then a.selfEmployment else rev - costs
    let levy := fun (t : String) (s : String) =>
      flatCharge .pit t 4000 (event := s!"adult {i + 1}") (statute := s)
    if rev <= tpsThreshold then
      [charge .pit "Taxe professionnelle synthétique" rev pos (fun y => max (divR .down (500 * y) BP) 10000)
        (event := s!"adult {i + 1}")
        (statute := "CGI 2025/2026 arts. 178, 183 1)-2): 5 % des recettes annuelles, minimum 10 000 F; seuil 50 000 000 F (arrêté 529-c du 3 mars 2022)"),
       levy "Redevance radiodiffusion et télévision (TPS)" "CGI art. 183 3): 4 000 F en sus de la taxe"]
    else
      let floor : Int := if g.year == 2025 then 500000 else 250000
      [charge .pit "Impôt sur les bénéfices d'affaires" profit pos
        (fun y => max (divR .down (3000 * y) BP) (max (divR .down (150 * rev) BP) floor))
        (event := s!"adult {i + 1}")
        (statute := "CGI arts. 54, 63 1) (30 %), 64 1) (minimum 1,5 % des produits encaissables), 64 3) a) (250 000 F; 500 000 F en 2025)"),
       levy "Redevance ORTB (IBA)" "CGI art. 64 4): 4 000 F"]

def businessFamily : Family :=
  { name := "1100 Taxe professionnelle synthétique / IBA", covers := [], run := fun _ g _ => businessCharges g }

def businessNotes (g : CanonGlobal) : List String :=
  if (businessCharges g).isEmpty then [] else
  let raws := (TaxKernel.K.«adults».arr g.household.raw).toList
  if raws.any (fun j => TaxKernel.K.«selfEmployment».int j != 0 && (nonnegativeWhole j "businessRevenue" none).getD 0 <= 0) then
    ["Business tax (TPS art. 183 / IBA arts. 63-64): businessRevenue not stated, the annual receipts are taken to be the net selfEmployment amount (a minimum; state businessRevenue for the exact tax)"]
  else []

def diagnostics (m : GlobalModel) (args : List String) (g : CanonGlobal) : List String :=
  if !currentYear g then [] else
  (if !companyFacts.any (verified g.raw) &&
      !(g.entity == .company && (nonnegativeWhole (coJson g) "shareGain").getD 0 > 0) then [] else
    if companyQualified m args g then
      ["Verified company security income: art15 net exclusion after30%expense share, art72 IRCM exemption; ordinary CIT and minimum base preserved."]
    else ["1200 company share income adjustment uncomputed: CGI arts. 15 and 72 require qualifying balance-sheet securities. A share gain included in profit does not alone establish book recognition or issuer status. Check the net amount, prior relief, company regime, minimum base and any contrary declarations. Existing treatment retained."]) ++
  (if !individualFacts.any (verified g.raw) then [] else
    if individualQualified m args g then
      ["Verified private individual action sale: IRCM5%on actual contract price difference. Income/PIT and other charges preserved."]
    else ["1100 private action gain uncomputed: requires verified ordinary resident/source/legal-action status, no exemption/credit/loss/prior tax and complete contract-price accounts; one positive share sale with integral5%tax. Existing treatment retained."])

def wrap (m : GlobalModel) : GlobalModel :=
  if m.year != 2025 && m.year != 2026 then m else
  { m with
    families := m.families.map (fun f => if f.covers.contains .cit then wrapCorporate m f
        else if (f.id == some BjGlobal.FamilyIds.fam1100IrcmOnDividends10) then wrapDividend f else f)
      ++ [individualFamily m, businessFamily]
    unsupported := fun args g => m.unsupported args g ++ diagnostics m args g ++ businessNotes g }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }
end BjGlobal.ShareIncome
