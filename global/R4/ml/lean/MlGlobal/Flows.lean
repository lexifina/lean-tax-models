import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # ML: prélèvements spécifiques of Ordonnance n° 2025-008/PT-RM du 7.2.2025, kernel 2.14.0 payment flows

Kernel maintainer K1, 2026-11-23 (ML 2025-FIX-3). Ord. 2025-008 "portant création du Fonds de soutien aux projets
d'infrastructures de base et de développement social", JO 2025-03 of 7.2.2025 pp. 91-92 (the issue of Ord. 2025-007;
y2026/research/src/ml/r7/jo/mali-jo-2025-03.full.txt):

* art. 4: "Les prélèvements spécifiques s'appliquent à tous les rechargements de crédits de téléphone et aux factures
  des abonnements et des consommations téléphoniques et internet ainsi qu'aux opérations de retrait d'argent via le
  mobile money";
* art. 5: base = the face value of the top-up, the amount of the subscription and usage bill, the amount withdrawn;
* art. 6: "10% pour les rechargements de crédits de téléphone et le montant des factures des abonnements et des
  consommations téléphoniques et internet ; 1% pour les opérations de retrait sur mobile money, indépendamment de la
  facturation ou non du service commercial de retrait";
* art. 7: collected from consumers by the operators; art. 9: rates revisable by decree; art. 10: a decree fixes the
  duration. Décret 2025-0077 arts. 3 and 13: the fund runs for five years, renewable, subject to earlier dissolution.

The ordinance sets no other date: from 7.2.2025, its signature and JO date (as Ord. 2025-007, MlGlobal.ord2025_007).
Inputs (`"flows"`): `airtime`, `telecomBills` (10 %, heading 5120 specific services) and `mobileMoneyWithdrawals`
(1 %, heading 4400); an undated 2025 line pays 328/365 of the year's flow; all of 2026. -/

namespace MlGlobal.Flows
open TaxKernel TaxKernel.Global

def name : String := "5120 Prélèvements spécifiques (Ord. 2025-008: téléphonie, internet, retraits mobile money)"

def ord008Day : TaxKernel.Global.CalDay := TaxKernel.Global.CalDay.ymd 2025 2 7
def ord008 : String := ord008Day.iso

def st (s : String) : String :=
  "Ordonnance n° 2025-008/PT-RM du 7.2.2025 (JO 2025-03 pp. 91-92) arts. 4-6, from 7.2.2025: " ++ s

def levies : List FlowLevy :=
  [{ flow := .airtime, oecd := .goodsOther, tax := "Prélèvement spécifique téléphonie et internet (rechargements de crédit, 10 %)",
     rateNum := 10, rateDen := 100, validFrom := some ord008Day, statute := st "10 % of the face value of each top-up" },
   { flow := .telecomBills, oecd := .goodsOther, tax := "Prélèvement spécifique téléphonie et internet (factures, 10 %)",
     rateNum := 10, rateDen := 100, validFrom := some ord008Day, statute := st "10 % of subscription and usage bills (telephone, internet)" },
   { flow := .mobileMoneyWithdrawals, oecd := .transactions, tax := "Prélèvement spécifique retraits mobile money (1 %)",
     rateNum := 1, rateDen := 100, validFrom := some ord008Day, statute := st "1 % of each mobile-money withdrawal" }]

def invalidFlowDate (input : CanonGlobal) : Bool := Id.run do
  let some fields := flowsObj? input.raw | return false
  let some value := TaxKernel.K.«date».propVal fields | return false
  if !levies.any (fun levy => (readFlow input.raw levy.flow) != .absent) then return false
  let some date := value.getStr?.toOption | return true
  let some (year, _, _) := isoYmd? date | return true
  return (date.splitOn "-").map String.length != [4, 2, 2] || year != (lineWhen none input).eventYear

def charges (input : CanonGlobal) : List Charge :=
  if invalidFlowDate input then [] else flowCharges levies input

def family : Family :=
  { flowFamily name levies with run := fun _ input _ => charges input }

def notes (input : CanonGlobal) : List String :=
  flowNotes levies input ++ (if invalidFlowDate input then
    ["Ord. 2025-008: payment flows not computed: flows.date must be a valid YYYY-MM-DD in the event year"] else [])

def t (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def hh (y : Nat) (flows : String) : CanonGlobal :=
  t ("{\"id\":\"h\",\"year\":" ++ toString y ++ ",\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40}]}" ++
     (if flows == "" then "" else ",\"flows\":" ++ flows) ++ "}")
def dues (g : CanonGlobal) : List Int := (family.run [] g []).map (·.due)
-- 2026: 10 % of 73 000 airtime and 120 000 bills, 1 % of 365 000 withdrawn
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (hh 2026 "{\"airtime\":73000,\"telecomBills\":120000,\"mobileMoneyWithdrawals\":365000}") == [7300, 12000, 3650]
-- 2025: from 7.2.2025, 328/365 of each annual flow
#guard dues (hh 2025 "{\"airtime\":73000,\"mobileMoneyWithdrawals\":365000}") == [6560, 3280]
#guard dues (hh 2024 "{\"airtime\":73000}") == []
#guard dues (hh 2025 "") == []
#guard (notes (hh 2025 "")).length == 3
#guard (notes (hh 2024 "")).length == 0

end MlGlobal.Flows

namespace MlGlobal.PublicNetwork
open TaxKernel TaxKernel.Global

def name : String := "5120 Taxe sur l’accès au réseau des télécommunications ouvert au public"

def statute : String := "CGI arts. 253-AB–AF: titulaire d’une licence d’exploitation du réseau ouvert au public délivrée par ou pour le compte de l’État du Mali; chiffre d’affaires hors TVA. Ord. 2025-006 art. 1 (7 février), Loi 2025-024 art. unique: le taux de la taxe est fixé à 7 %."

def earlierStatute : String := "CGI art. 253-AE (Loi n°2015-012) : le taux de la taxe est fixé à 5 %. Conseil des ministres du 5 février 2025 : taux en vigueur avant le projet de modification."

def periodDate (value : Lean.Json) (year : Nat) : Option String := do
  let date ← value.getStr?.toOption
  let (givenYear, _, _) ← isoYmd? date
  if givenYear == year && (date.splitOn "-").map String.length == [4, 2, 2] then some date else none

def basis (input : CanonGlobal) : Except String (Option (Int × Int)) := do
  if input.entity != .company then return none
  let firm := (TaxKernel.K.«company».propVal input.raw).getD Lean.Json.null
  let sector := (TaxKernel.K.«sector».str firm).trimAscii.toString.toLower
  let licensed := sector == "licensedpublictelecomnetwork" || input.company.flags.contains "mlPublicTelecomNetworkLicence"
  if !licensed then
    if ["telecom", "telecommunications"].contains sector then throw "Malian public-network operating licence not established"
    return none
  if input.company.flags.contains "publicTelecomConventionClaim" then throw "effect of the claimed international agreement not determined"
  let some value := TaxKernel.K.«turnover».propVal firm | throw "turnover excluding VAT not supplied"
  let some amount := value.getNat?.toOption | throw "turnover excluding VAT must be a nonnegative whole XOF amount"
  if amount == 0 then return none
  let year := (lineWhen none input).eventYear
  let start := TaxKernel.K.«turnoverPeriodStart».propVal firm
  let finish := TaxKernel.K.«turnoverPeriodEnd».propVal firm
  let mut rate : Int := 7
  match start, finish with
  | none, none =>
    let annualYear := ((TaxKernel.K.«year».propVal input.raw).bind fun item => item.getNat?.toOption).getD year
    if annualYear != year then throw "annual turnover and selected event year differ; turnover period needed"
    if year != 2026 then throw "turnover for the post-amendment period not separately identified"
  | some first, some last =>
    let some lower := periodDate first year | throw "invalid turnover period start or wrong event year"
    let some upper := periodDate last year | throw "invalid turnover period end or wrong event year"
    if lower > upper then throw "turnover period ends before it starts"
    if year == 2025 && upper < "2025-02-05" then rate := 5
    else if lower < "2025-02-07" then throw "rate not determined for the entire reported turnover period"
  | _, _ => throw "both turnover period boundaries needed"
  return some ((amount : Int), rate)

def family : Family :=
  { name, covers := [.goodsOther], run := fun _ input _ =>
      match basis input with
      | .ok (some (amount, rate)) => [charge .goodsOther "Taxe sur l’accès au réseau des télécommunications ouvert au public (TARTOP)" amount id (fun base => divR .down (base * rate) 100) (statute := if rate == 5 then earlierStatute else statute)]
      | _ => [] }

def notes (input : CanonGlobal) : List String :=
  match basis input with
  | .error reason => ["CGI art. 253-AB: TARTOP not computed: " ++ reason]
  | _ => []

end MlGlobal.PublicNetwork
