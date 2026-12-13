import FrGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! France, 2025/2026: annual fire-insurance contract assessments.
Official DILA XML, URLs, dated versions, hashes and complete conditions are in
owners/FR/INSURANCE_SOURCES.md. CGI991 (2024-01-01 onward): "montant des sommes
stipulées au profit de l'assureur et de tous accessoires". The supplied amount
is this tax-exclusive annual contractual base. Company activity does not identify
an insurer: the existing insurerTaxable input and issuer role supply liability.
CGI1001: "A 30 % pour toutes les autres assurances contre l'incendie".
The fire_general class means that ordinary, nonexempt category; it excludes
agricultural, administrative-building, departmental-fund and transport categories.
CGI1001, LEGIARTI000048835732: "réduits à 7 % ... affectés de façon permanente
et exclusive à une activité industrielle, commerciale, artisanale ou agricole".
LEGIARTI000051202426: "A 12 % ... usage professionnel ... autres ... risques
agricoles"; its NOTA (LF2025 art113II) applies to "conventions dont l'échéance
intervient à compter du 1er juillet 2025". Both 2026 versions retain these rates.
Thus the annual premium assessment due date selects the transition. The record
date supplies it unless contractDueDate explicitly differs; an explicit override
is retained, including refusals for unreadable values. After the transition,
riskActivity separates agricultural from nonAgricultural.
CGI1001 keeps nonexempt agricultural fire at7% and halves tariffs for risks in
Mayotte (department-region). The class supplies the nonexempt risk classification;
CGI995 special exemptions and CGI1000 foreign formal-use charges are not inferred.
CGI1724: "arrondie à l'euro le plus proche", "0,50 ... comptée pour1".
Round each annual contract assessment once; monthly collection reconciliation,
refunds and mixed-risk apportionment need additional facts and are not computed.
-/
namespace FrGlobal.Insurance
open TaxKernel TaxKernel.Global

-- CGI art. 1001 (2025/2026): « Le tarif de la taxe spéciale sur les contrats d'assurances est fixé ».
-- Keep the emitted tax label in sentence case for charge-name matching.
def taxName : String := "taxe sur les conventions d'assurances (incendie)"

def contract : RecordLevy :=
  { list := .documents, tax := taxName, kinds := ["insurancePolicy"],
    conds := [.textOr TaxKernel.K.«role» ["issuer"] "issuer", .flag TaxKernel.K.«insurerTaxable» true],
    validFrom := some (TaxKernel.Global.CalDay.ymd 2025 1 1), validTo := some (TaxKernel.Global.CalDay.ymd 2027 1 1),
    statute := "CGI991,1001,1724; annual fire-insurance contract assessment" }

def optionalText (r : Lean.Json) (key fallback : String) : Except String String :=
  match (r.getObjVal? key).toOption with
  | none => .ok fallback
  | some (.str s) => .ok s
  | _ => .error (key ++ " is unreadable")

/-- Strict calendar date; the general record parser accepts any day up to31. -/
def calendarDate (s : String) : Bool :=
  match s.splitOn "-" with
  | [ys, ms, ds] => ys.length == 4 && ms.length == 2 && ds.length == 2 && (isoYmd? s).isSome
  | _ => false

def contractStatus (g : CanonGlobal) (r : Lean.Json) (i : Nat) : RecStatus :=
  match contract.statusAt g r i with
  | .go x =>
    let date := TaxKernel.K.«date».str r
    if date != "" && !calendarDate date then .note "document date is not a calendar date"
    else .go x
  | status => status

/-- Rates in basis points; the supplied classification includes applicable exemption facts. -/
def rate (r : Lean.Json) : Except String Int := do
  let country ← optionalText r "riskCountry" "FR"
  if country != "FR" then throw "foreign-risk formal use under CGI1000 is not assessed"
  let region ← optionalText r "riskRegion" ""
  let cls := TaxKernel.K.«class».str r
  let ordinary ← if cls == "fire_general" then pure 3000
    else if cls == "fire_business_property" then do
      -- CGI1001; LF2025 art113II: « conventions dont l'échéance intervient ».
      -- An annual premium assessment record's date supplies its due date;
      -- contractDueDate overrides it when the two dates differ.
      let due ← optionalText r "contractDueDate" (TaxKernel.K.«date».str r)
      if !calendarDate due then throw "contractDueDate is required for the CGI1001 transition"
      if due < "2023-12-31" || due >= "2027-01-01" then throw "contractDueDate is outside the read period"
      if due < "2025-07-01" then pure 700
      else
        let activity ← optionalText r "riskActivity" ""
        if activity == "agricultural" then pure 700
        else if activity == "nonAgricultural" then pure 1200
        else throw "riskActivity agricultural/nonAgricultural is required after the CGI1001 transition"
    else throw "insurance class is outside the assessed fire categories; no exemption is inferred"
  pure (if region == "976" || region == "Mayotte" then ordinary / 2 else ordinary)

def chargeAt (g : CanonGlobal) (r : Lean.Json) (i : Nat) : Option Charge :=
  match contractStatus g r i, rate r with
  | .go x, .ok bp =>
    some (charge .transactions taxName (x.count * x.base) id
      (fun _ => x.count * divR .halfUp (x.base * bp) 10000)
      (event := s!"document {i}")
      (statute := s!"CGI991; CGI1001 (dated2025/2026 versions), LF2025 art113II contract-echeance transition; CGI1724 annual principal assessment; rate {bp}/10000"))
  | _, _ => none

def charges (g : CanonGlobal) : List Charge :=
  if g.year != 2025 && g.year != 2026 then [] else
  match readRecs g.raw .documents with
  | .list rs => rs.zipIdx.filterMap fun (r, k) => chargeAt g r (k + 1)
  | _ => []

def family : Family :=
  { name := "4400 insurance contract tax", covers := [.transactions],
    run := fun _ g _ => charges g }

def unsupported (g : CanonGlobal) : List String :=
  if g.year != 2025 && g.year != 2026 then [] else
  match readRecs g.raw .documents with
  | .absent => []
  | .bad v => ["4400 insurance contract tax: input unreadable (documents: " ++ v ++ ")"]
  | .list rs =>
    rs.zipIdx.filterMap fun (r, k) =>
      match contractStatus g r (k + 1) with
      | .skip => none
      | .note why => some (s!"4400 insurance document {k + 1}: unassessed: {why}")
      | .go _ =>
        match rate r with
        | .error why => some (s!"4400 insurance document {k + 1}: unassessed: {why}")
        | .ok _ => some (s!"4400 insurance document {k + 1}: annual contract assessment on supplied taxable domestic risk classification and full premium/accessories; ordinary national tariff unless riskRegion is Mayotte; monthly collection reconciliation, mixed risks and refunds not modelled")

end FrGlobal.Insurance
