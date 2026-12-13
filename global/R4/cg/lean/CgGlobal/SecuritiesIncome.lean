import CgGlobal.Y2026.Model
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
CG resident-person securities and capital income (IRCM), 2026 only.
Loi n° 42-2025 du 31 décembre 2025 (LF 2026), art. 47, JO éd. spéciale n° 3-2026
du 5 janvier 2026, pp. 59–61 (URL: https://www.finances.gouv.cg/sites/default/files/documents/congo-jo-2026-3-3.pdf;
held copy: exchange/law/CG/lf2026_jo_verified.pdf, SHA256 73c97ffedfd8381a8b1bae1efe708a002d363b7455eadbd25bec2b014179347d):
- CGI art. 103: « Sont soumis à l'impôt sur le revenu des capitaux mobiliers ... a) les revenus des valeurs mobilières ; ... c) les revenus des créances, dépôts, cautionnements et comptes courants ; d) les plus-values de cessions de valeurs mobilières ... perçus par des personnes physiques résident au Congo, quelle que soit leur provenance ».
- CGI art. 104(a): « les revenus distribués par les personnes morales soumises à l'impôt sur les sociétés ».
- CGI art. 105 B(b): « les dépôts de sommes d'argent à vue ou à échéance fixe, quel que soit le dépositaire et quelle que soit l'affectation du dépôt ».
- CGI art. 105 C: securities disposal gains (« la différence entre le prix de cession et le prix d'acquisition »).
- CGI art. 106: no exemption outside merger/partial-asset-transfer free share allocations.
- CGI art. 109(a), (e), (g): gross dividends, gross interest, net disposal gain.
- CGI art. 110: « Le taux de l'impôt sur le revenu des capitaux mobiliers est fixé à 15%. Ce taux est fixé à 35% pour les revenus occultes. »
- CGI art. 110 A(a): final withholding (« retenue libératoire ») for individuals; no offset of rental deficits or business losses.
Original disposal evidence: cover/SG1/CG_GAIN_EVIDENCE.json.
Prior disposal losses run through 31 December of the third year following disposal.
-/
namespace CgGlobal.SecuritiesIncome
open TaxKernel TaxKernel.Global Lean

def security (d : Disposal) : Bool :=
  [.listedShares, .unlistedShares, .bonds].contains d.kind
def resident (g : CanonGlobal) : Bool :=
  TaxKernel.K.«taxResident».bool g.household.raw true &&
    (TaxKernel.K.«adults».arr g.household.raw).all (fun j => TaxKernel.K.«taxResident».bool j true)
def special (j : Json) : Bool :=
  ["foreign", "undisclosed", "liquidation", "reorganisation", "gift"].any (fun k => boolField j k false)
def hasCost (j : Json) : Bool :=
  match j.getObjVal? TaxKernel.K.«cost».name with
  | .ok (.num _) => true
  | _ => false
def incomplete (g : CanonGlobal) (person : Nat) : Bool :=
  let raw := (TaxKernel.K.«disposals».arr g.raw).toList
  (g.disposals.zipIdx).any fun (d,i) => security d && d.person == person &&
    (special (raw.getD i Json.null) || !hasCost (raw.getD i Json.null) || d.proceeds < d.cost)
def carried (g : CanonGlobal) (person : Nat) : Int :=
  let losses := (TaxKernel.K.«cgSecuritiesLossCarryforward».arr g.household.raw).toList.filter fun j =>
      TaxKernel.K.«person».int j 0 == Int.ofNat person && TaxKernel.K.«year».int j 0 >= 2023 && TaxKernel.K.«year».int j 0 < 2026
  losses.foldl (fun s j => s + pos (TaxKernel.K.«amount».int j 0)) 0
/-- Règlement n° 14/07-UEAC-175-CM-15 du 19 mars 2007 (régime fiscal spécifique des opérations effectuées sur la BVMAC;
a CEMAC regulation, directly applicable): art. 5 c) exempts "les plus-values réalisées au titre de la cession des
valeurs mobilières"; art. 7: "Le taux de la retenue à la source sur les dividendes ... provenant de valeurs mobilières
privées admises à la cote de la BVMAC est fixé à 10%. ... Elle constitue un prélèvement libératoire de toute autre
imposition"; art. 16: "Le bénéfice du régime fiscal spécifique est soumis à la production d'une Attestation
d'inscription à la cote de la BVMAC." A disposal or dividend record with `bvmacListingCertificate` true takes that
regime; the 2026 CGI arts. 103-110 A (15 %) apply to every other security. -/
def bvmac (j : Json) : Bool := TaxKernel.K.«bvmacListingCertificate».bool j false

def base (g : CanonGlobal) (person : Nat) : Int :=
  let raw := (TaxKernel.K.«disposals».arr g.raw).toList
  pos (((g.disposals.zipIdx.filter fun (d, i) => security d && d.person == person && !bvmac (raw.getD i Json.null)).foldl
    (fun s (d, _) => s + d.proceeds - d.cost) 0) - carried g person)

/-- CGI art. 110 (LF 2026): ordinary IRCM rate, percent. -/
def ircmRateOrdinary : Int := 15
/-- CGI art. 110 (LF 2026): IRCM rate on undisclosed income ("revenus occultes"), percent. -/
def ircmRateUndisclosed : Int := 35

def ircmRate (g : CanonGlobal) : Int :=
  if TaxKernel.K.«undisclosed».bool g.household.raw false then ircmRateUndisclosed else ircmRateOrdinary

/-- model review, 2 Dec 2026: receipts stated as typed `incomes` records (kind dividend, interest) are the same gross
receipts as the household scalars (CGI art. 103: "quelle que soit leur provenance"; art. 109 a), e)); before, a typed
record was not charged. -/
def typedIncome (g : CanonGlobal) (k : IncomeKind) : Int :=
  sumInts ((g.incomes.filter (fun x => x.kind == k)).map fun x => pos x.amount)

def bvmacDividends (g : CanonGlobal) : Int :=
  let raw := (TaxKernel.K.«incomes».arr g.raw).toList
  sumInts ((g.incomes.zipIdx.filter fun (x, i) => x.kind == .dividend && bvmac (raw.getD i Json.null)).map fun (x, _) => pos x.amount)

def dividendCharges (g : CanonGlobal) : List Charge :=
  let listed := bvmacDividends g
  let gross := pos g.household.dividends + typedIncome g .dividend - listed
  (if listed <= 0 then [] else
    [charge .pit "Retenue sur dividendes de valeurs cotées à la BVMAC (10 %, libératoire)" listed id
      (fun b => divR .halfUp (10 * b) 100) (event := "BVMAC dividends")
      (statute := "Règlement n° 14/07-UEAC-175-CM-15 arts. 7, 16: 10 % final withholding on dividends of securities listed on the BVMAC, with the listing certificate")]) ++
  if gross <= 0 || TaxKernel.K.«cgIrcmExempt».bool g.household.raw false then [] else
  let r := ircmRate g
  [charge .pit s!"IRCM (revenus des valeurs mobilières, {r}%)" gross id
    (fun b => divR .halfUp (r * b) 100) (event := "household dividends")
    (statute := "Loi 42-2025 art. 47; CGI arts. 103(a), 104(a), 106, 107, 109(a), 110, 110 A(a) (2026): resident individual gross dividends, separate final 15% IRCM without rental-deficit or business-loss offset")]

def interestCharges (g : CanonGlobal) : List Charge :=
  let gross := pos g.household.interest + typedIncome g .interest
  if gross <= 0 || TaxKernel.K.«cgIrcmExempt».bool g.household.raw false then [] else
  let r := ircmRate g
  [charge .pit s!"IRCM (revenus des créances, dépôts et cautionnements, {r}%)" gross id
    (fun b => divR .halfUp (r * b) 100) (event := "household interest")
    (statute := "Loi 42-2025 art. 47; CGI arts. 103(c), 105 B(b), 106, 107, 109(e), 110, 110 A(a) (2026): resident individual gross deposit/claim interest, separate final 15% IRCM")]

/-- 2026-11-30: LF 2026 (Loi 42-2025, JO spécial 3-2026 pp. 61-62), CGI tome 1: IRF on "les revenus des propriétés
bâties" (art. 111 a)), due when "l'immeuble ... est situé au Congo, quelle que soit la résidence du bénéficiaire" or the
beneficiary is resident (art. 111 D); base "le montant des loyers bruts perçus par le propriétaire" (art. 112); rate "9% pour
les revenus locatifs" (art. 113). Exemptions only art. 111 C (free family occupancy, State/local bodies): not inputs here.
Household rent is domestic and taken as received by its owners; tenant withholding (art. 113 A) is a payment, not a credit
that changes the liability. -/
def rentCharges (g : CanonGlobal) : List Charge :=
  -- model review, 2 Dec 2026: rents stated as typed `incomes` records of kind rent are gross rents like the household scalar
  -- (art. 112; art. 111 D: a resident's rents whatever the place of the building); before, a typed record was not charged.
  let typed := sumInts ((g.incomes.filter (fun x => x.kind == .rent)).map fun x => pos x.amount)
  let gross := pos g.household.rentalIncome + typed
  if gross <= 0 then [] else
  [charge .pit "IRF (revenus fonciers, loyers 9%)" gross id
    (fun b => divR .down (9 * b) 100) (eventTag := some .householdRent)
    (statute := "Loi 42-2025 art. 47; CGI arts. 111 a), 111 C, 111 D, 112, 113 (2026): 9 % of gross rents")]

/-- model review, 2 Dec 2026. LF 2026 (Loi n° 42-2025 du 31 décembre 2025 art. 47, JO édition spéciale n° 3-2026 pp. 55-56),
CGI tome 1: art. 93 "Les bénéfices réalisés par les personnes physiques qui accomplissent habituellement, pour leur
propre compte, une activité à caractère lucratif, sont soumis à un impôt annuel désigné sous le nom d'impôt sur les
bénéfices d'affaires (IBA)"; art. 95 "toute fraction du bénéfice imposable inférieure à mille francs, est négligée. Le
taux de l'impôt sur les bénéfices d'affaires est fixé à 30%". `selfEmployment` is read as the taxable profit of the
general (réel) regime. Not computed, as they need the turnover: the minimum de perception (art. 95: 1.5 % of the
products) and the forfait regime below the VAT threshold (art. 96). -/
def ibaCharges (g : CanonGlobal) : List Charge :=
  (g.household.adults.zipIdx.filter fun (a, _) => a.selfEmployment > 0).map fun (a, k) =>
    charge .pit "IBA (impôt sur les bénéfices d'affaires, 30%)" a.selfEmployment (fun b => pos b / 1000 * 1000)
      (fun b => divR .down (30 * b) 100) (event := s!"adult {k + 1}")
      (statute := "Loi 42-2025 art. 47; CGI arts. 93, 93 A, 95 (2026): 30 % of the taxable profit, fraction below 1,000 F dropped; minimum de perception (1.5 % of products) and forfait regime (art. 96) not computed: turnover not an input")

/-- model review, 2 Dec 2026. CGI art. 103 d), 105 C, 109 g), 110 (LF 2026): the household's `capitalGains` scalar is read as
the net gain on disposals of securities ("la différence entre le prix de cession et le prix d'acquisition"), charged
15 % like a typed disposal; silent when typed securities disposals are given (those are charged above). -/
def scalarGainCharges (g : CanonGlobal) : List Charge :=
  if g.household.capitalGains <= 0 || g.disposals.any security || TaxKernel.K.«cgIrcmExempt».bool g.household.raw false then [] else
  [charge .pit "IRCM (cessions de valeurs mobilières, 15%)" g.household.capitalGains id
    (fun b => divR .down (15 * b) 100) (event := "household capitalGains")
    (statute := "Loi 42-2025 art. 47; CGI arts. 103 d), 105 C, 109 g), 110, 110 A (2026): net gain on disposals of securities, 15 %")]

def family : Family :=
  { name := "1100 IRCM: resident individual securities and capital income (2026)"
    covers := [.pit]
    run := fun _ g _ =>
      if g.entity != .household || !resident g then [] else
      let disposals := ((TaxKernel.K.«adults».arr g.household.raw).toList.zipIdx).filterMap fun (_,i) =>
        if incomplete g i || !(g.disposals.any fun d => security d && d.person == i) then none else
        some (charge .pit "IRCM (cessions de valeurs mobilières, 15%)" (base g i) id
          (fun b => divR .down (15*b) 100) (event := s!"securities person {i+1}")
          (statute := "Loi42-2025 art47; CGI103,105C,107-110A (2026): resident declared domestic sale; actual prices; eligible supplied prior losses; no separate incidental-cost deduction"))
      disposals ++ scalarGainCharges g ++ dividendCharges g ++ interestCharges g ++ rentCharges g ++ ibaCharges g }
def diagnostics (g : CanonGlobal) : List String :=
  if g.entity != .household || !(g.disposals.any security) then [] else
  (if !resident g then ["IRCM securities: nonresident issuer registration and related ownership during the preceding365days are not computed."] else []) ++
  (if ((TaxKernel.K.«adults».arr g.household.raw).toList.zipIdx).any (fun (_,i) => incomplete g i) then
    ["IRCM securities: missing cost, foreign tax-base adjustment, current loss ordering, undisclosed income or special transfer classification is not computed for the affected person."] else [])
def wrap (m : GlobalModel) : GlobalModel :=
  if m.year != 2026 then m else
  { m with
    families := m.families ++ [family]
    unsupported := fun a g => m.unsupported a g ++ diagnostics g }
def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }
end CgGlobal.SecuritiesIncome
