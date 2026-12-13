import AdGlobal.Place
import AdGlobal.VehicleOwnership
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! Andorran ITP,2025/2026. National act29December2000arts1-9, official2019text:
"El tipus de gravamen estatal és de l'1%"; "valor real dels béns transmesos".
Andorra la Vella ordinances17December2024/18December2025,art53(2): "és del3%".
Ordinary full-ownership purchases only; no parish default. Conditions, original
quotes, source URLs/hashes and year-specific scope: owners/AD/ITP_REVIEW.md.
Canonical assessed is supplied statutory real value; absent it, ordinary price
is the transaction's real value. adItpRealValue states a different resolved real
value; unresolved valuation is a separate exception, not inferred to equal zero. -/
namespace AdGlobal.Itp
open Lean TaxKernel TaxKernel.Global

def transferClass (j : Json) : String := TaxKernel.K.«adItpClass».str j "ordinary"
def outside (j : Json) : Bool := TaxKernel.K.«adItpOutsideAndorra».bool j
def exempt (j : Json) : Bool :=
  ["publicBody", "church", "maritalCommunity", "securedRight"].contains (transferClass j)
def alv (p : Purchase) : Bool :=
  [AdGlobal.AdPlace.alv].contains (AdGlobal.AdPlace.ofText p.region)

def dateOk (g : CanonGlobal) (j : Json) : Bool :=
  let s := TaxKernel.K.«date».str j (TaxKernel.K.«date».str g.raw)
  if s == "" then true else
  match s.splitOn "-" with
  | [ys,ms,ds] =>
    match ys.toNat?, ms.toNat?, ds.toNat? with
    | some y, some m, some d => decide (y = g.year ∧ 1 <= m ∧ m <= 12 ∧ 1 <= d ∧ d <= daysInMonth y m)
    | _,_,_ => false
  | _ => false

def realValue (p : Purchase) (j : Json) : Int :=
  TaxKernel.K.«adItpRealValue».int j (if p.assessed < 0 then p.price else p.assessed)

def valueKnown (p : Purchase) (j : Json) : Bool :=
  !TaxKernel.K.«adItpValuationUnresolved».bool j &&
  (match j.getObjVal? TaxKernel.K.«adItpRealValue».name with
   | .ok (.num _) => decide (realValue p j >= 0)
   | .error _ => decide (realValue p j >= 0)
   | _ => false)

def ordinaryKnown (g : CanonGlobal) (p : Purchase) (j : Json) : Bool :=
  (g.year == 2025 || g.year == 2026) && dateOk g j && !p.firstHome &&
  valueKnown p j &&
  ["ordinary", "residentialLettingFiveYears"].contains (transferClass j)

/-- ITP act art. 3 (2) (a) (consolidated text, portaljuridicandorra.ad, read 3 December 2026): "La transmissió
d’accions o de participacions de societats mercantils ... quan almenys el 50 per cent de l’actiu de les dites societats
estigui compost per béns immobles o drets reals sobre els mateixos i que, com a resultat de la transmissió ...,
l’adquirent tingui més d’una cinquena part del capital de la societat o dels seus drets de vot." Inputs on a share
purchase: `realEstateCompanyShareDeal` (the 50 per cent asset condition holds) and `adItpStakeAfterBp` (the buyer's
share of capital or votes after the transfer, in basis points). -/
def shareDeal (g : CanonGlobal) (p : Purchase) (j : Json) : Bool :=
  p.kind.isShares && (g.year == 2025 || g.year == 2026) && dateOk g j && !outside j &&
  TaxKernel.K.«realEstateCompanyShareDeal».bool j && TaxKernel.K.«adItpStakeAfterBp».int j > 2000

/-- Art. 7 (10): "la base de tributació és la proporció del capital que representen les accions o participacions o els
drets de vot que s’ostenten com a resultat de la transmissió ..., aplicat al total del valor real de les accions o
participacions de la societat" (`adItpCompanyShareValue`; not stated: the price, taking the shares bought as the whole
holding). -/
def shareBase (p : Purchase) (j : Json) : Int :=
  let total := TaxKernel.K.«adItpCompanyShareValue».int j
  if total > 0 then divR .halfUp (total * TaxKernel.K.«adItpStakeAfterBp».int j) 10000 else max 0 p.price

/-- Llei 3/2024, de l'1 de febrer, de l'impost sobre la inversió estrangera immobiliària, arts. 5 i 8
(modificats pels arts. 28 i 29 de la Llei 2/2026, del 22 de gener): 6 % sobre el valor real per a un habitatge
o parcel·la unifamiliar (+ fins a 3 aparcaments i 3 trasters); 10 % per a la resta d'inversions (art. 8.1.a-b). -/
def foreignInvestmentCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  g.purchases.zipIdx.flatMap fun (p,i) =>
    let j := (TaxKernel.K.«purchases».arr g.raw).getD i Json.null
    if !p.kind.isRealEstate || outside j || !dateOk g j || !valueKnown p j ||
       !TaxKernel.K.«adForeignInvestmentTaxable».bool j then [] else
    let base := realValue p j
    if base <= 0 then [] else
    let high := TaxKernel.K.«adForeignInvestmentHighBand».bool j
    let bp : Int := if high then 1000 else 600
    [charge .transactions "Impost sobre la inversió estrangera immobiliària" base id
      (fun v => divR .halfUp (v * bp) 10000) (event := s!"purchase {i+1}")
      (statute := if high then
        "Llei 3/2024 arts. 5, 8.1.b (mod. Llei 2/2026 arts. 28-29): 10 % valor real, inversió estrangera immobiliària fora dels límits de l'art. 8.1.a"
       else
        "Llei 3/2024 arts. 5, 8.1.a (mod. Llei 2/2026 arts. 28-29): 6 % valor real, inversió estrangera immobiliària en un habitatge o parcel·la unifamiliar")]

def charges (g : CanonGlobal) : List Charge :=
  (g.purchases.zipIdx.flatMap fun (p,i) =>
    let j := (TaxKernel.K.«purchases».arr g.raw).getD i Json.null
    if shareDeal g p j then
      (if shareBase p j == 0 then [] else
      [charge .transactions "Impost sobre transmissions patrimonials immobiliàries (Estat)" (shareBase p j) id
        (fun v => divR .halfUp (v * 100) 10000) (event := s!"purchase {i+1}")
        (statute := "ITP act art. 3 (2) (a) (shares of a company whose assets are at least 50 % immovable, buyer above one fifth), art. 7 (10) (base: the holding's proportion of the real value of all the shares), art. 8 (1) 1 %")]) else
    if !p.kind.isRealEstate || outside j || exempt j || !ordinaryKnown g p j then [] else
    let base := realValue p j
    if base == 0 then [] else
    (if transferClass j == "residentialLettingFiveYears" then [] else
      [charge .transactions "Impost sobre transmissions patrimonials immobiliàries (Estat)" base id
        (fun v => divR .halfUp (v * 100) 10000) (event := s!"purchase {i+1}")
        (statute := "ITP29desembre2000arts1-9; art8(1)1%;2025/2026, ordinary ownership acquisition")]) ++
    (if alv p then
      [charge .transactions "Impost sobre transmissions patrimonials immobiliàries (Andorra la Vella)" base id
        (fun v => divR .halfUp (v * 300) 10000) (event := s!"purchase {i+1}") (level := .local)
        (statute := s!"Andorra la Vella ordinació tributària{g.year},art53(2)3%; ordinary ownership acquisition")]
     else [])) ++ foreignInvestmentCharges g

def unsupported (g : CanonGlobal) : List String :=
  (if (TaxKernel.K.«transfers».arr g.raw).any (fun j => TaxKernel.K.«kind».str j == "gift" &&
      ["home", "realEstate", "land"].contains (TaxKernel.K.«assetKind».str j)) then
    ["4400 ITP arts1/4: real-property gifts require donor relationship and valuation; not computed by purchase family"] else []) ++
  g.purchases.zipIdx.flatMap fun (p,i) =>
    let j := (TaxKernel.K.«purchases».arr g.raw).getD i Json.null
    if outside j then [] else
    if !p.kind.isRealEstate then
      (if shareDeal g p j then
        [s!"4400 ITP art3(2)(a), purchase {i+1}: share transfer of a real-estate company: national component only; the communal rate on a share transfer is not computed"]
      else if p.kind.isShares || p.kind == .other then
        [s!"4400 ITP purchase {i+1}: shares, rights and other transaction classes are not computed (a share purchase is charged under art3(2)(a) when realEstateCompanyShareDeal and adItpStakeAfterBp above 2000 are stated)"] else [])
    else if exempt j then []
    else if transferClass j == "businessSeller" then
      [s!"4400 ITP art1(2), purchase {i+1}: business/professional seller transaction outside ITP; related IGI is not computed by this family"]
    else if !["ordinary", "residentialLettingFiveYears"].contains (transferClass j) then
      [s!"4400 ITP purchase {i+1}: declared transaction class requires separate conditions/valuation; not computed"]
    else if !dateOk g j then [s!"4400 ITP purchase {i+1}: invalid or other-year accrual date; not computed"]
    else if p.firstHome then
      [s!"4400 ITP art4(11), purchase {i+1}: first-home income/residence/occupation and dated conditions unresolved; not computed"]
    else if !valueKnown p j then
      [s!"4400 ITP art7, purchase {i+1}: real-value basis unresolved or negative; not computed"]
    else
      (if p.nonResident && !(g.year == 2026 && TaxKernel.K.«adForeignInvestmentTaxable».bool j) then [s!"4400 ITP purchase {i+1}: separate foreign real-property investment tax is not computed"] else []) ++
      (if !alv p then [s!"4400 ITP purchase {i+1}: communal rate for the stated or missing parish is not computed; national component only"] else []) ++
      (if transferClass j == "residentialLettingFiveYears" then
        [s!"4400 ITP art8(1), purchase {i+1}: current national residential-letting exemption applied; future five-year breach/interest not automatically tracked"] else [])

def family : Family :=
  { name := "4400 ordinary property acquisition ITP", covers := [.transactions], run := fun _ g _ => charges g }
def oldNote : String := "4400 Real-estate transfer and stamp duties: not modelled (grade C: not read in the P5 pass)"
def model (m : GlobalModel) : GlobalModel :=
  let extended := { m with families := m.families ++ [family] }
  { extended with unsupported := fun args g => (m.unsupported args g).filter (· != oldNote) ++ unsupported g }
def dated (d : DatedModel) : DatedModel := { base := model d.base, years := d.years.map model }
/-! O6C probe pins (13 Dec 2026), 2026 key. ITP act art. 8 (1) «El tipus de gravamen estatal és de l'1%»; Andorra la Vella
ordinacio tributaria 2026 art. 53 (2) 3 %; Llei 3/2024 art. 8 (1) as replaced by Llei 2/2026 art. 29 (law/mirror_lleis_2026-002_article-029.md):
«del 6 per cent sobre el valor real» (a), «del 10 per cent» (b). Expected values: base x rate, half-up to whole euros. -/
def o6cDue (pur : String) : List Int :=
  match (Json.parse ("{\"schema\":\"global/2.0\",\"year\":2026,\"id\":\"p\",\"household\":{\"adults\":[{\"wages\":40000}]},\"purchases\":[" ++ pur ++ "]}")).bind parseGlobal with
  | .ok g => (charges g).map (·.due) | .error _ => [-1]
-- provenance: statute (art. 8 (1) 1 % and ALV art. 53 (2) 3 %: 187350 x 1 % = 1873.5 -> 1874; 187350 x 3 % = 5620.5 -> 5621)
#guard o6cDue "{\"kind\":\"home\",\"price\":187350,\"region\":\"Andorra la Vella\"}" == [1874, 5621]
-- provenance: statute (art. 8 (1) 1 % only outside Andorra la Vella: 250050 x 1 % = 2500.5 -> 2501)
#guard o6cDue "{\"kind\":\"home\",\"price\":250050,\"region\":\"Encamp\"}" == [2501]
-- provenance: statute (Llei 3/2024 art. 8 (1) (a) 6 %: 250050 x 6 % = 15003; plus ITP 1 % = 2501)
#guard o6cDue "{\"kind\":\"home\",\"price\":250050,\"region\":\"Encamp\",\"adForeignInvestmentTaxable\":true}" == [2501, 15003]
-- provenance: statute (Llei 3/2024 art. 8 (1) (b) 10 %: 250050 x 10 % = 25005; plus ITP 1 % = 2501)
#guard o6cDue "{\"kind\":\"home\",\"price\":250050,\"region\":\"Encamp\",\"adForeignInvestmentTaxable\":true,\"adForeignInvestmentHighBand\":true}" == [2501, 25005]
-- provenance: statute (ITP art. 7 (10) base = 3333 bp x 1,000,000 = 333300; art. 8 (1) 1 % = 3333)
#guard o6cDue "{\"kind\":\"unlistedShares\",\"price\":90000,\"realEstateCompanyShareDeal\":true,\"adItpStakeAfterBp\":3333,\"adItpCompanyShareValue\":1000000}" == [3333]
-- provenance: statute (ITP art. 7 (10) base = 1,234,567 x 3337 / 10000 = 411975.0079 -> 411975; art. 8 (1) 1 % = 4119.75 -> 4120)
#guard o6cDue "{\"kind\":\"unlistedShares\",\"price\":90000,\"realEstateCompanyShareDeal\":true,\"adItpStakeAfterBp\":3337,\"adItpCompanyShareValue\":1234567}" == [4120]
-- provenance: statute (ITP art. 3 (2) (a) «més d'una cinquena part»: a stake of exactly 2000 bp is not taxed; 2001 bp: 2001/10000 x 1,000,000 = 200100 x 1 % = 2001)
#guard o6cDue "{\"kind\":\"unlistedShares\",\"price\":90000,\"realEstateCompanyShareDeal\":true,\"adItpStakeAfterBp\":2000,\"adItpCompanyShareValue\":1000000}" == []
#guard o6cDue "{\"kind\":\"unlistedShares\",\"price\":90000,\"realEstateCompanyShareDeal\":true,\"adItpStakeAfterBp\":2001,\"adItpCompanyShareValue\":1000000}" == [2001]
-- provenance: property (a purchase dated 2026-12-31 lies in the 2026 year: 187350 -> ITP 1874 + ALV 5621; a 13th month is no date)
#guard o6cDue "{\"kind\":\"home\",\"price\":187350,\"region\":\"Andorra la Vella\",\"date\":\"2026-12-31\"}" == [1874, 5621]
#guard o6cDue "{\"kind\":\"home\",\"price\":187350,\"region\":\"Andorra la Vella\",\"date\":\"2026-13-01\"}" == []
end AdGlobal.Itp
