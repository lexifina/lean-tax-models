import AdGlobal.VehicleOwnership

/-! Andorran ITP,2025/2026. National act29December2000arts1-9, official2019text:
"El tipus de gravamen estatal és de l'1%"; "valor real dels béns transmesos".
Andorra la Vella ordinances17December2024/18December2025,art53(2): "és del3%".
Ordinary full-ownership purchases only; no parish default. Conditions, original
quotes, source URLs/hashes and year-specific scope
Canonical assessed is supplied statutory real value; absent it, ordinary price
is the transaction's real value. adItpRealValue states a different resolved real
value; unresolved valuation is a separate exception, not inferred to equal zero. -/
namespace AdGlobal.Itp
open Lean TaxKernel TaxKernel.Global

def transferClass (j : Json) : String := strField j "adItpClass" "ordinary"
def outside (j : Json) : Bool := boolField j "adItpOutsideAndorra"
def exempt (j : Json) : Bool :=
  ["publicBody", "church", "maritalCommunity", "securedRight"].contains (transferClass j)
def alv (p : Purchase) : Bool :=
  ["Andorra la Vella", "andorra-la-vella"].contains p.region

def dateOk (g : CanonGlobal) (j : Json) : Bool :=
  let s := strField j "date" (strField g.raw "date")
  if s == "" then true else
  match s.splitOn "-" with
  | [ys,ms,ds] =>
    match ys.toNat?, ms.toNat?, ds.toNat? with
    | some y, some m, some d => decide (y = g.year ∧ 1 <= m ∧ m <= 12 ∧ 1 <= d ∧ d <= daysInMonth y m)
    | _,_,_ => false
  | _ => false

def realValue (p : Purchase) (j : Json) : Int :=
  intField j "adItpRealValue" (if p.assessed < 0 then p.price else p.assessed)

def valueKnown (p : Purchase) (j : Json) : Bool :=
  !boolField j "adItpValuationUnresolved" &&
  (match j.getObjVal? "adItpRealValue" with
   | .ok (.num _) => decide (realValue p j >= 0)
   | .error _ => decide (realValue p j >= 0)
   | _ => false)

def ordinaryKnown (g : CanonGlobal) (p : Purchase) (j : Json) : Bool :=
  (g.year == 2025 || g.year == 2026) && dateOk g j && !p.firstHome &&
  valueKnown p j &&
  ["ordinary", "residentialLettingFiveYears"].contains (transferClass j)

def charges (g : CanonGlobal) : List Charge :=
  g.purchases.zipIdx.flatMap fun (p,i) =>
    let j := (arrField g.raw "purchases").getD i Json.null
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
     else [])

def unsupported (g : CanonGlobal) : List String :=
  (if (arrField g.raw "transfers").any (fun j => strField j "kind" == "gift" &&
      ["home", "realEstate", "land"].contains (strField j "assetKind")) then
    ["4400 ITP arts1/4: real-property gifts require donor relationship and valuation; not computed by purchase family"] else []) ++
  g.purchases.zipIdx.flatMap fun (p,i) =>
    let j := (arrField g.raw "purchases").getD i Json.null
    if outside j then [] else
    if !p.kind.isRealEstate then
      (if p.kind.isShares || p.kind == .other then
        [s!"4400 ITP purchase {i+1}: shares, rights and other transaction classes are not computed"] else [])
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
      (if p.nonResident then [s!"4400 ITP purchase {i+1}: separate foreign real-property investment tax is not computed"] else []) ++
      (if !alv p then [s!"4400 ITP purchase {i+1}: communal rate for the stated or missing parish is not computed; national component only"] else []) ++
      (if transferClass j == "residentialLettingFiveYears" then
        [s!"4400 ITP art8(1), purchase {i+1}: current national residential-letting exemption applied; future five-year breach/interest not automatically tracked"] else [])

def family : Family :=
  { name := "4400 ordinary property acquisition ITP", covers := [.transactions], run := fun _ g _ => charges g }
def oldNote : String := "4400 Real-estate transfer and stamp duties: not modelled (incomplete: not read)"
def model (m : GlobalModel) : GlobalModel :=
  let extended := { m with families := m.families ++ [family] }
  { extended with unsupported := fun args g => (m.unsupported args g).filter (· != oldNote) ++ unsupported g }
def dated (d : DatedModel) : DatedModel := { base := model d.base, years := d.years.map model }
end AdGlobal.Itp
