import FrGlobal.Y2026.Model
import TaxKernel.Keys
import TaxKernel.KeyRead
import FrGlobal.FamilyIds

/-!
# France: optional inputs read on top of the released model (2025 and 2026 keys)

Without the keys below every family and the PIT line are the released ones (`unlessF_off`); the added family returns
nothing. Statute (CGI, Légifrance, versions in force for the income of 2025 and 2026):
* **Démembrement.** CGI art. 669 I: the bare ownership given while the donor keeps the usufruct is valued at the full
  value less the usufruct (90 % before 21 years of age, then 10 points less each 10 years: 80, 70, 60, 50, 40, 30,
  20 %, 10 % from 91); art. 1133 (the usufruct ends at death without further duty).
* **Réductions d'impôt.** Art. 199 novovicies (Pinel: for acquisitions of 2023 9/12/14 % in 2024, 10,5/15/17,5 % in
  2023; Pinel + 12/18/21 %; price at most 300 000 € and 5 500 €/m²; spread evenly over the 6 or 9 years of the
  commitment, a 12-year commitment over 9 years plus 3); art. 199 undecies B (productive investment overseas, 38,25 %
  of the investment); art. 200-0 A (the sum of these advantages limited to 10 000 €, 18 000 € with the overseas
  ones, the art. 199 undecies B reduction counted for 44 % when retroceded); limited to the income tax due.
* **Locations meublées.** Art. 50-0 (micro-BIC abattement: furnished tourist lets classified 50 % up to 77 700 €,
  others 30 % up to 15 000 € from the income of 2025, loi 2024-1039; 71 % / 50 % before), art. 32 (micro-foncier 30 %).
* **Monuments historiques.** Art. 156 I 3° and II 1° ter: charges of a classified or listed building deducted from the
  revenu global without limit (100 % when open to the public, 50 % otherwise), outside art. 200-0 A (computed on the
  income tax as a reduction of the first adult's net taxable income).
* **Apport-cession.** Art. 150-0 B ter: the gain on shares contributed to a company the contributor controls is put in
  deferral (report) and not taxed in the year.
* **Usufruit temporaire.** Art. 13, 5 (LFR 2012): the price of a temporary usufruct sold is taxed as the income the
  usufruct would yield (revenus fonciers or revenus de capitaux mobiliers) in the year of the sale.
-/

namespace FrGlobal.Cover
open TaxKernel TaxKernel.Global Lean

def jv (j : Json) (k : String) : Json := j.getObjValD k
def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok Json.null => false | .ok _ => true | .error _ => false
def num (j : Json) (k : String) : Int := intField j k
def flag (j : Json) (k : String) : Bool := boolField j k
def str (j : Json) (k : String) : String := strField j k
def arr (j : Json) (k : String) : List Json := (arrField j k).toList
def setI (j : Json) (k : String) (v : Int) : Json := j.setObjVal! k (toJson v)
def addI (j : Json) (k : String) (d : Int) : Json := if d == 0 then j else setI j k (num j k + d)
def bp (x r : Int) : Int := x * r / 10000
def anyKey (j : Json) (ks : List String) : Bool := ks.any (has j)
abbrev Line := List String → Json → Json
def hh (g : CanonGlobal) : Json := g.household.raw

structure Yr where
  y : Nat
  pit : Line

/-! ## Démembrement (art. 669) -/
def usufructBp (age : Int) : Int :=
  if age < 21 then 9000 else if age ≥ 91 then 1000 else 9000 - 1000 * ((age - 11) / 10)

def trKeys : List String := ["usufructRetainedDonorAge"]
def transfersX (g : CanonGlobal) : List (Transfer × Json) :=
  let rs := (TaxKernel.K.«transfers».arr g.raw).toList
  g.transfers.zipIdx.map (fun (t, i) => (t, rs.getD i Json.null))
def trOverride (g : CanonGlobal) : Bool := (transfersX g).any (fun (_, r) => anyKey r trKeys)
def trG (g : CanonGlobal) : CanonGlobal :=
  { g with transfers := (transfersX g).map (fun (t, r) =>
      if TaxKernel.K.«usufructRetainedDonorAge».has r then
        { t with value := t.statutoryValue - bp t.statutoryValue (usufructBp (TaxKernel.K.«usufructRetainedDonorAge».int r)), assessed := -1 }
      else t) }

/-! ## Réductions d'impôt (Pinel, Girardin) within the global cap -/
def pinelRateBp (yr : Int) (plus : Bool) (years : Int) : Int :=
  let (a, b, c) : Int × Int × Int := if plus || yr ≤ 2022 then (1200, 1800, 2100) else if yr == 2023 then (1050, 1500, 1750) else (900, 1200, 1400)
  if years ≥ 12 then c else if years ≥ 9 then b else a

def pinelAnnual (h : Json) : Int :=
  if !TaxKernel.K.«pinelInvestment».has h then 0 else
  let price := min 300000 (min (pos (TaxKernel.K.«pinelInvestment».int h)) (if TaxKernel.K.«pinelSurfaceM2».has h then 5500 * TaxKernel.K.«pinelSurfaceM2».int h else 300000))
  let yrs := TaxKernel.K.«pinelCommitmentYears».int h
  let rate := pinelRateBp (TaxKernel.K.«pinelAcquisitionYear».int h) (TaxKernel.K.«pinelPlus».bool h) yrs
  let total := bp price rate
  if yrs ≥ 12 then (bp price (pinelRateBp (TaxKernel.K.«pinelAcquisitionYear».int h) (TaxKernel.K.«pinelPlus».bool h) 9)) / 9
  else if yrs ≥ 9 then total / 9 else total / 6

def girardin (h : Json) : Int := bp (pos (TaxKernel.K.«girardinInvestment».int h)) 3825

def redCharges (Y : Yr) (args : List String) (g : CanonGlobal) : List Charge :=
  let h := hh g
  if !anyKey h [TaxKernel.K.«pinelInvestment».name, TaxKernel.K.«girardinInvestment».name] then [] else
  let p := pinelAnnual h
  let gi := girardin h
  let pCapped := min p 10000
  let gCounted := bp gi 4400
  let gAllowed := if gCounted + pCapped ≤ 18000 then gi else pos (18000 - pCapped) * 10000 / 4400
  let ir := pos (TaxKernel.K.«incomeTax».int (Y.pit args h))
  let r := min ir (pCapped + gAllowed)
  [charge .pit "Réductions d'impôt (investissement locatif, outre-mer)" (pos (TaxKernel.K.«pinelInvestment».int h) + pos (TaxKernel.K.«girardinInvestment».int h)) id (fun _ => 0)
     (credit := r) (refundable := true)
     (statute := "CGI art. 199 novovicies, 199 undecies B, 200-0 A (10 000 € / 18 000 €, 44 %); limited to the impôt sur le revenu")]

/-! ## Meublés de tourisme (art. 50-0), location nue (art. 32), monuments historiques (art. 156) -/
def meubleTaxable (Y : Yr) (h : Json) : Int :=
  let r := pos (TaxKernel.K.«meubleTourismeReceipts».int h)
  let old := TaxKernel.K.«pre2025MicroBicRule».bool h || Y.y < 2025
  -- CGI art. 50-0 1 (loi 2025-127, from the 2025 impositions): classified meublés fall in «2° 83 600 € s'il s'agit
  -- d'autres entreprises» (77 700 € before the triennial update applied from 2026, as in HouseholdConcepts.frLim) with
  -- «un abattement de 50 %»; others in «1° bis 15 000 €» with «30 %»; «Ces abattements ne peuvent être inférieurs à 305 €».
  let (ab, lim) : Int × Int := if TaxKernel.K.«meubleClassified».bool h then (if old then (7100, 188700) else (5000, if Y.y ≥ 2026 then 83600 else 77700))
                               else (if old then (5000, 77700) else (3000, 15000))
  if r > lim then r - pos (TaxKernel.K.«meubleRealExpenses».int h) else r - min r (max 305 (bp r ab))

def incKeys : List String := ["meubleTourismeReceipts", "locationNueReceipts", "monumentHistoriqueCharges", "temporaryUsufructSaleProceeds"]
def incCharges (Y : Yr) (args : List String) (g : CanonGlobal) : List Charge :=
  let h := hh g
  if !anyKey h incKeys then [] else
  let m := if TaxKernel.K.«meubleTourismeReceipts».has h then meubleTaxable Y h else 0
  -- CGI art. 32(1): « n'excède pas 15 000 € », « diminué d'un abattement de 30 % »;
  -- (2): « s'appliquent à l'ensemble des revenus fonciers perçus par le foyer fiscal ».
  -- An expressly distinct ordinary gross rent joins the household ceiling.
  let n := if TaxKernel.K.«locationNueReceipts».has h then
    let distinctGross := TaxKernel.K.«frRentalIncomeDistinctGross».bool h && 0 ≤ TaxKernel.K.«rentalIncome».int h &&
      TaxKernel.K.«locationNueRealExpenses».int h == 0
    let alreadyIncluded := if distinctGross then pos (TaxKernel.K.«rentalIncome».int h) else 0
    let gross := pos (TaxKernel.K.«locationNueReceipts».int h) + alreadyIncluded
    let net := if gross ≤ 15000 then gross - bp gross 3000 else gross - pos (TaxKernel.K.«locationNueRealExpenses».int h)
    -- The baseline PIT already contains `rentalIncome`; charge only the net adjustment.
    net - alreadyIncluded
    else 0
  let u := pos (TaxKernel.K.«temporaryUsufructSaleProceeds».int h)
  let uRent := if TaxKernel.K.«pre2012UsufructRule».bool h then 0 else (if TaxKernel.K.«temporaryUsufructOf».str h == "shares" then 0 else u)
  let uDiv := if TaxKernel.K.«pre2012UsufructRule».bool h then 0 else (if TaxKernel.K.«temporaryUsufructOf».str h == "shares" then u else 0)
  let h1 := addI (TaxKernel.K.«rentalIncome».addInt h (m + n + uRent)) "dividends" uDiv
  let base := jsonIncomeTax (Y.pit args h)
  let t1 := jsonIncomeTax (Y.pit args h1) - base
  let mh := pos (TaxKernel.K.«monumentHistoriqueCharges».int h)
  let mhDed := if TaxKernel.K.«monumentOpenToPublic».bool h then mh else mh / 2
  let h2 := h1.setObjVal! TaxKernel.K.«adults».name (Json.arr (((TaxKernel.K.«adults».arr h1).toList).zipIdx.map (fun (ad, k) => if k == 0 then TaxKernel.K.«wages».addInt ad (-mhDed) else ad)).toArray)
  let t2 := if mh = 0 then 0 else TaxKernel.K.«incomeTax».int (Y.pit args h2) - TaxKernel.K.«incomeTax».int (Y.pit args h1)
  let gainU := if TaxKernel.K.«pre2012UsufructRule».bool h then bp u 3000 else 0
  [flatCharge .pit "Impôt sur le revenu et prélèvements sociaux: locations, usufruit temporaire" t1 (base := m + n + u)
     (statute := "CGI art. 50-0 (micro-BIC), art. 32 (micro-foncier), art. 13, 5 (usufruit temporaire, LFR 2012)"),
   flatCharge .pit "Charges des monuments historiques (déduction du revenu global)" t2 (base := mh)
     (statute := "CGI art. 156 I 3°, II 1° ter (hors plafonnement, art. 200-0 A)")]
  ++ (if gainU > 0 then [flatCharge .pit "Plus-value sur cession d'usufruit temporaire" gainU (base := u)
        (statute := "rule before LFR 2012 art. 13 5: price taxed as a gain (12,8 % + 17,2 %)")] else [])

/-! ## Apport-cession (art. 150-0 B ter) -/
def gainKeys : List String := ["contributedToOwnHolding"]
def gainOverride (g : CanonGlobal) : Bool := ((TaxKernel.K.«disposals».arr g.raw).toList).any (fun r => TaxKernel.K.«contributedToOwnHolding».bool r)
def gainG (g : CanonGlobal) : CanonGlobal :=
  let rs := (TaxKernel.K.«disposals».arr g.raw).toList
  { g with disposals := (g.disposals.zipIdx.filter (fun (_, i) => !TaxKernel.K.«contributedToOwnHolding».bool (rs.getD i Json.null))).map (·.1) }


/-! ## RSA and prime d'activité (CASF art. L262-2, CSS art. L842-3) -/

/-- One period's monthly amounts in cents: RSA and prime d'activité montants forfaitaires (single person), the
bonification's maximum, and the professional income (net) at which it starts and is full (CSS art. D843-2: «59 fois»
and «120 fois», from 1 April 2026 «138 fois», the hourly SMIC). -/
structure SmPeriod where
  mfR : Int
  mfP : Int
  bMax : Int
  bLo : Int
  bHi : Int

/-- 2025 (convention: the 1 April 2025 amounts all year): RSA 646,52, prime 633,21, bonification 29,101 % = 184,27 EUR,
from 59 × to 120 × the hourly SMIC of 11,88 EUR (700,92 and 1 425,60 EUR; D. 2018-1197 replaced «95 fois» by «120 fois»). -/
def smPeriods2025 : List (Nat × SmPeriod) :=
  [(12, { mfR := 64652, mfP := 63321, bMax := 18427, bLo := 70092, bHi := 142560 })]

/-- 2026: January-March at the April 2025 amounts with the hourly SMIC of 1 January 2026 (12,02 EUR: 709,18 and
1 442,40 EUR); from 1 April 2026 RSA 651,69 EUR (D. 2026-220), prime d'activité 638,28 EUR, bonification 37,7 % of it =
240,63 EUR, full from 138 × 12,02 = 1 658,76 EUR (D. 2026-222 arts. 1-3: «120 fois» → «138 fois», «29,101 %» → «37,7 %»;
CAF barème: «240.63 € si le montant de revenu de la personne est égal ou supérieur à 1 658.76 €», not due below 709.18 €). -/
def smPeriods2026 : List (Nat × SmPeriod) :=
  [(3, { mfR := 64652, mfP := 63321, bMax := 18427, bLo := 70918, bHi := 144240 }),
   (2, { mfR := 65169, mfP := 63828, bMax := 24063, bLo := 70918, bHi := 165876 }),
   -- CSS art. D843-2 (version in force since 1 April 2026) sets the two points at «59 fois» and «138 fois le montant du
   -- salaire minimum interprofessionnel de croissance»: the hourly SMIC is 12,31 EUR from 1 June 2026 (+2,41 %;
   -- service-public.gouv.fr A15811) and 12,51 EUR from 1 December 2026 (décret n° 2026-1082 du 25 novembre 2026;
   -- code.travail.gouv.fr), so 726,29 / 1 698,78 EUR and 738,09 / 1 726,38 EUR (service-public F2882).
   (6, { mfR := 65169, mfP := 63828, bMax := 24063, bLo := 72629, bHi := 169878 }),
   (1, { mfR := 65169, mfP := 63828, bMax := 24063, bLo := 73809, bHi := 172638 })]

def smPeriods (y : Nat) : List (Nat × SmPeriod) := if y ≥ 2026 then smPeriods2026 else smPeriods2025

/-- The bonification for one person's monthly net professional income `e` (cents): nil below `bLo`, rising linearly to
`bMax` at `bHi` (CSS art. D843-2). -/
def bonifOf (P : SmPeriod) (e : Int) : Int :=
  if e < P.bLo then 0 else if e ≥ P.bHi then P.bMax else P.bMax * (e - P.bLo) / (P.bHi - P.bLo)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard bonifOf { mfR := 65169, mfP := 63828, bMax := 24063, bLo := 70918, bHi := 165876 } 165876 == 24063
#guard bonifOf { mfR := 64652, mfP := 63321, bMax := 18427, bLo := 70092, bHi := 142560 } 112860 < 18427
def pence (j : Json) (k : String) : Int :=
  match j.getObjVal? k with
  | .ok (.num n) => let d : Int := (10 : Int) ^ n.exponent; (2 * n.mantissa * 100 + d) / (2 * d)
  | _ => 0
/-- household coefficient (bp): single 1, couple 1,5; children 0,3 each for the first two (0,5 for the first child of a
single parent), 0,4 from the third (CASF art. R262-1; CSS art. D843-1) -/
def coefBp (couple : Bool) (n : Nat) : Int :=
  let base : Int := if couple then 15000 else 10000
  let kid (k : Nat) : Int := if k == 0 && !couple then 5000 else if k < 2 then 3000 else 4000
  base + isum ((List.range n).map kid)
/-- forfait logement (CASF art. R262-9; CSS art. R844-3, same words): «1° A 12 % du montant forfaitaire ... applicable à
un foyer composé d'une seule personne ; 2° A 16 % du montant forfaitaire calculé pour deux personnes ...; 3° A 16,5 % du
montant forfaitaire calculé pour trois personnes lorsque le foyer se compose de trois personnes ou plus». The amount for
two persons is 1,5 × and for three persons 1,8 × the single amount (R262-1 / D843-1: +50 % for the second person, +30 %
for the third). `mf1` is the single-person amount (cents), `persons` the household size. -/
def forfaitLogement (mf1 : Int) (persons : Nat) : Int :=
  if persons ≤ 1 then bp mf1 1200 else if persons == 2 then bp (bp mf1 15000) 1600 else bp (bp mf1 18000) 1650
def socialMinima (y : Nat) (pj : Json) (h : Json) : Int :=
  if !TaxKernel.K.«rsaPrimeClaim».bool h then 0 else
  let as := (TaxKernel.K.«adults».arr h).toList
  let couple := as.length ≥ 2
  let n := ((TaxKernel.K.«children».arr h).toList).length
  let c := coefBp couple n
  let earnY := isum (as.map (fun a => TaxKernel.K.«wages».int a + TaxKernel.K.«selfEmployment».int a))
  let netY := pos (earnY - TaxKernel.K.«employeeSocial».int pj)
  let earn := netY * 100 / 12
  -- CSS L.842-4 2°: « Les revenus de remplacement des revenus professionnels »;
  -- CASF L.262-3: « L'ensemble des ressources du foyer ... est pris en compte ».
  -- Ordinary pension receipts enter resources, not earnings or their bonus.
  -- The optional net annual amount separates benefit receipts from a gross tax pension.
  let pensionY := isum (as.map (fun a =>
    match a.getObjVal? TaxKernel.K.«rsaPrimePensionNetAnnual».name with
    | .ok (.num v) => if v.mantissa ≥ 0 then pence a "rsaPrimePensionNetAnnual" else pos (pence a "pension")
    | _ => pos (pence a "pension")))
  -- CSS R. 844-1 / R. 844-5, CASF R. 262-6: family benefits received (here the allocations familiales of the pit
  -- line's `benefits`) are resources of the foyer for the RSA and the prime d'activité.
  let famBen := pos (pence pj "benefits")
  let other := pos (TaxKernel.K.«otherMonthlyResources».int h) * 100 + pensionY / 12 + famBen / 12
  -- each adult's monthly net professional income (CSS L842-4 1°), gross × household net / household gross
  let es := as.map (fun a => if earnY ≤ 0 then 0 else pos (TaxKernel.K.«wages».int a + TaxKernel.K.«selfEmployment».int a) * 100 * netY / (12 * earnY))
  isum ((smPeriods y).map (fun (m, P) =>
    let mfR := bp P.mfR c
    let mfP := bp P.mfP c
    let fl : Int := if TaxKernel.K.«housingAidOrFreeHousing».bool h then forfaitLogement P.mfR ((if couple then 2 else 1) + n) else 0
    let rsa := pos (mfR - (earn + other + fl))
    let bonif := isum (es.map (bonifOf P))
    -- CSS art. D843-3: the share of professional income is 59,85 % (61 % until the rights of March 2025;
    -- service-public.gouv.fr F2882, verified 1 December 2026: «59,85 % des revenus professionnels»).
    let pa := pos (mfP + bp earn 5985 + bonif - max mfP (earn + other + fl + rsa))
    (m : Int) * (rsa + (if pa < 1500 then 0 else pa))))

/-! ## Assembly -/
def unlessF (f : Family) (p : CanonGlobal → Bool) (alt : List String → CanonGlobal → List Charge → List Charge) : Family :=
  { f with run := fun args g prev => if p g then alt args g prev else f.run args g prev }
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem unlessF_off (f : Family) (p : CanonGlobal → Bool)
    (alt : List String → CanonGlobal → List Charge → List Charge) (args : List String) (g : CanonGlobal)
    (prev : List Charge) (h : p g = false) : (unlessF f p alt).run args g prev = f.run args g prev := by
  simp [unlessF, h]

def overrideF (f : Family) : Family :=
  if f.id == some FrGlobal.FamilyIds.fam4300DroitsDeMutationATitreGratuit then unlessF f trOverride (fun args g prev => f.run args (trG g) prev)
  else if (f.id == some FrGlobal.FamilyIds.fam1100PlusValuesMobilieresPfuPrelevemen) then unlessF f gainOverride (fun args g prev => f.run args (gainG g) prev)
  else f

def extraFamily (Y : Yr) : Family :=
  { name := "1100 optional inputs (réductions, locations, monuments, usufruit)", covers := [],
    run := fun args g _ => if g.entity == .company then [] else redCharges Y args g ++ incCharges Y args g }

def wrap (Y : Yr) (m : GlobalModel) : GlobalModel :=
  { m with
    pit := fun args c =>
      let pj := m.pit args c
      if !TaxKernel.K.«rsaPrimeClaim».has c.raw then pj else
      let v := socialMinima Y.y pj c.raw
      (pj.setObjVal! TaxKernel.K.«benefits».name (Json.num { mantissa := pence pj "benefits" + v, exponent := 2 })).setObjVal! TaxKernel.K.«benefitsAdded».name
        (Lean.Json.mkObj [("rsaAndPrimeActivite", Json.num { mantissa := v, exponent := 2 }),
                     ("statute", Json.str "CASF art. L262-2, R262-1 (RSA 646,52 EUR from 1 April 2025, forfait logement); CSS art. L842-3, D843-1 to D843-2 (prime d'activité 633,21 EUR, 61 %, bonification up to 184,27 EUR between 59 and 120 SMIC hours of net professional income; from 1 April 2026 RSA 651,69 EUR (D. 2026-220), prime 638,28 EUR, bonification up to 240,63 EUR at 138 SMIC hours (D. 2026-222)); April 2026 revaluation not read: 2025 amounts in both keys; CSS L842-4(2), CASF L262-3: ordinary pension receipts are household resources, not professional income. Stable monthly reference resources; pension is used as the declared receipt unless rsaPrimePensionNetAnnual supplies its net benefit-resource amount separately from gross taxable pension. otherMonthlyResources denotes additional resources, excluding the pension already counted")]),
    families := m.families.map overrideF ++ [extraFamily Y] }

def y25 : Yr := { y := 2025, pit := FrGlobal.pitLine }
def y26 : Yr := { y := 2026, pit := FrGlobal.Y2026.pitLine26 }
def model25 : GlobalModel := wrap y25 FrGlobal.model
def model26 : GlobalModel := wrap y26 FrGlobal.Y2026.model
def dated : DatedModel := { base := model25, years := [model26] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard usufructBp 20 == 9000
#guard usufructBp 21 == 8000
#guard usufructBp 65 == 4000
#guard usufructBp 71 == 3000
#guard usufructBp 95 == 1000
#guard pinelRateBp 2024 false 9 == 1200

end FrGlobal.Cover


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : FrGlobal.Cover.bp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : FrGlobal.Cover.bp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : FrGlobal.Cover.bp 10000 1 = 1 := by decide
-- B1 helper tests: end

namespace FrGlobal.Cover
/-! ## O2D statute pins (13 Dec 2026) -/
-- provenance: statute (CGI art. 669 I, law/cgi_669_o2d_france-law.md: «Moins de 21 ans révolus : 90 %», «Moins de 31 ans révolus : 80 %» ... «Plus de 91 ans révolus : 10 %»)
#guard usufructBp 30 == 8000 && usufructBp 31 == 7000 && usufructBp 40 == 7000 && usufructBp 41 == 6000
#guard usufructBp 50 == 6000 && usufructBp 51 == 5000 && usufructBp 61 == 4000 && usufructBp 81 == 2000
#guard usufructBp 90 == 2000 && usufructBp 91 == 1000
-- provenance: statute (CGI art. 199 novovicies VI, law/fr_cgi_199-novovicies_gl_20261212.md: 2024 acquisitions 9 % / 12 % / 14 % for 6 / 9 / 12 years; 2023: 10,5 % / 15 % / 17,5 %; Pinel+ and until 2022: 12 % / 18 % / 21 %)
#guard pinelRateBp 2024 false 6 == 900 && pinelRateBp 2024 false 12 == 1400
#guard pinelRateBp 2023 false 6 == 1050 && pinelRateBp 2023 false 9 == 1500 && pinelRateBp 2023 false 12 == 1750
#guard pinelRateBp 2024 true 6 == 1200 && pinelRateBp 2024 true 9 == 1800 && pinelRateBp 2022 false 12 == 2100
-- provenance: statute (CGI art. 199 novovicies: price capped at 300 000 € and 5 500 €/m²; 6-year commitment: price × 9 % / 6. Hand: 287 654 € × 9 % = 25 888,86 → 25 888; /6 = 4 314)
#guard pinelAnnual (Lean.Json.mkObj [("pinelInvestment", Lean.toJson (287654 : Int)), ("pinelCommitmentYears", Lean.toJson (6 : Int)), ("pinelAcquisitionYear", Lean.toJson (2024 : Int))]) == 4314
-- provenance: statute (same; 54,3 m² × 5 500 = cap with surface 50 m²: 275 000 €; 9 years at 12 %: 33 000 / 9 = 3 666)
#guard pinelAnnual (Lean.Json.mkObj [("pinelInvestment", Lean.toJson (287654 : Int)), ("pinelSurfaceM2", Lean.toJson (50 : Int)), ("pinelCommitmentYears", Lean.toJson (9 : Int)), ("pinelAcquisitionYear", Lean.toJson (2024 : Int))]) == 3666
-- provenance: statute (CGI art. 199 undecies B, law/cgi_199undB_o2d_france-law.md: «38,25 %»; hand: 123 457 × 38,25 % = 47 222,30 → 47 222)
#guard girardin (Lean.Json.mkObj [("girardinInvestment", Lean.toJson (123457 : Int))]) == 47222
-- provenance: statute (CASF R262-1 / CSS D843-1, law/casf_R262-1_o2d_france-law.md: +50 % second person, +30 % third and each further, +40 % from the third child; single parent first child 50 %)
#guard coefBp false 0 == 10000 && coefBp true 0 == 15000 && coefBp false 1 == 15000 && coefBp false 2 == 18000
#guard coefBp true 1 == 18000 && coefBp true 2 == 21000 && coefBp true 3 == 25000 && coefBp false 3 == 22000
-- provenance: statute (CASF R262-9 / CSS R844-3: 12 % of 651,69 € = 78,20; 16 % of 1,5 × 651,69 = 977,53 → 156,40; 16,5 % of 1,8 × 651,69 = 1 173,04 → 193,55)
#guard forfaitLogement 65169 1 == 7820 && forfaitLogement 65169 2 == 15640 && forfaitLogement 65169 3 == 19355 && forfaitLogement 65169 5 == 19355
-- provenance: statute (CSS D843-2 (from 1.4.2026): bonification nil below 59 × SMIC (709,18 €), full 240,63 € from 138 × (1 658,76 €); linear between: 240,63 × (1 183,97 − 709,18) / (1 658,76 − 709,18) = 120,31 → 12031 cents)
#guard bonifOf { mfR := 65169, mfP := 63828, bMax := 24063, bLo := 70918, bHi := 165876 } 70917 == 0
#guard bonifOf { mfR := 65169, mfP := 63828, bMax := 24063, bLo := 70918, bHi := 165876 } 118397 == 12031
-- provenance: statute (CGI art. 50-0 1, law/cgi_50-0_o2d_france-law.md; LEGIARTI000054373853: classified 2026 limit 83 600 €, 50 %: 80 001 − 40 000 = 40 001; unclassified 15 000 €, 30 %: 14 321 − 4 296 = 10 025; floor 305 €: 700 − 305 = 395; above 15 000 € real regime: 15 001 − 0)
#guard meubleTaxable y26 (Lean.Json.mkObj [("meubleTourismeReceipts", Lean.toJson (80001 : Int)), ("meubleClassified", Lean.toJson true)]) == 40001
#guard meubleTaxable y25 (Lean.Json.mkObj [("meubleTourismeReceipts", Lean.toJson (77701 : Int)), ("meubleClassified", Lean.toJson true)]) == 77701
#guard meubleTaxable y26 (Lean.Json.mkObj [("meubleTourismeReceipts", Lean.toJson (14321 : Int))]) == 10025
#guard meubleTaxable y26 (Lean.Json.mkObj [("meubleTourismeReceipts", Lean.toJson (700 : Int))]) == 395
#guard meubleTaxable y26 (Lean.Json.mkObj [("meubleTourismeReceipts", Lean.toJson (15001 : Int))]) == 15001
end FrGlobal.Cover
