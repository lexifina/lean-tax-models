import SeGlobal.Model
import SeGlobal.Y2026.Pit.Legacy
import TaxKernel.Keys

/-! # Sweden 2026: the PIT line (the 1.x model copied by y2026/tools/pit_copy.py; 2026 parameters patched in
`Y2026/Pit/Params.lean` (`yearParams` 2026) by build/b2/se_patch26.py)

`copyLine` is `SeGlobal.pitLine` on the copy, with the year the line gives (for every year but 2026 byte-identical to
`SeGlobal.pitLine`); `pitLine26` the 2026 model's PIT (tax year 2026 whatever the line says). -/

namespace SeGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json := SeGlobal.pitLine args j

/-- The EUROMOD fallback is sourced only through 2025; explicit inputs are separate. -/
def euromod2026RateNotes (c : HouseholdLine) : List String :=
  (if (c.int? "seKommunBp").isNone then ["1100: 2026 EUROMOD municipal-rate fallback carries a 2025 figure; the local tax and total are provisional (grade C)."] else []) ++
  (if (c.int? "seBegravningBp").isNone && (c.int? "seBegravning100k").isNone then ["1100: 2026 EUROMOD burial-rate fallback carries a 2025 figure; the fee and total are provisional (grade C)."] else [])

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c =>
    let b := if args.contains "--oecd" then SETax26.p2025oecd else SETax26.p2025
    let k := SETax26.country b (args.contains "--state-first") (args.contains "--oecd")
    if args.contains "--euromod" then
      let o := k.compute (SETax26R.euromodCanon c)
      ({ o with detail := o.detail ++ [TaxKernel.Out.dStr "convention2" "EUROMOD (--euromod): CR SE 2.6.6 Table 2.28"],
                unsupported := o.unsupported ++ (if c.year == 2026 then euromod2026RateNotes c else []) }).toJson
    else (k.computeWith args c).toJson

/-- The line as of tax year 2026. A company line without a household has no PIT line (`HouseholdLine.raw` = `null`): it is
passed on unchanged (fix reviewer 2026-11-22, y2026/build/at26fix: `setObjVal!` panicked on it; the panic's value was
that same `null`, so no output changes). -/
def at2026 (j : Json) : Json :=
  match j with
  | .obj _ => j.setObjVal! TaxKernel.K.«year».name (toJson (2026 : Int))
  | _ => j
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard at2026 Json.null == Json.null
#guard (at2026 (Json.mkObj [("id", "a")])).getObjValD TaxKernel.K.«year».name == toJson (2026 : Int)

/-! ## Non-resident adults (gfr1b, 2026-11-30)
Lag (1991:586) om särskild inkomstskatt för utomlands bosatta (SINK; riksdagen text incl. SFS 2025:1355): 3 §
"Skattskyldiga är fysiska personer som är bosatta utomlands och uppbär inkomst som är skattepliktig enligt denna lag";
5 § 2 wages for work in Sweden; 7 § (in force to 2026-12-31) "Särskild inkomstskatt tas ut med 22,5 procent av
skattepliktig inkomst ... Öretal som uppkommer vid beräkning av skatten bortfaller"; 4 § "Från skattskyldighet enligt
3 § undantas den som begär att vara skattskyldig enligt inkomstskattelagen". On that request IL applies with the
grundavdrag (63 kap. 2 §) and jobbskatteavdrag (67 kap. 5 §) when the income is "uteslutande eller så gott som
uteslutande" Swedish (all income this model reads is), and 65 kap. 4 § andra stycket: "den kommunala inkomstskatten
summan av de skattesatser för kommunal skatt och regionskatt som genomsnittligt tillämpas för beskattningsåret" (2026:
32,38 %, SCB, as `Pit/Params.lean`). The household is taken to choose the lower of the two. No begravningsavgift
(begravningslagen 9 kap. 1 §: "Den som är folkbokförd i Sverige") and no public service-avgift (lag 2018:1893 3 §:
"Den som är obegränsat skattskyldig"). The allmän pensionsavgift (lag 1994:1744 3 §, on inkomst av anställning) is
kept on both routes. Applied when every adult is non-resident (`resident` or `taxResident` false); SINK only when the
household has pay alone (no self-employment, pension or capital income; SINK 5 § 4 pension threshold, kupongskatt and
the non-resident's capital income not modelled: such a household takes the IL route as given). -/

def adultNonresidentSe (a : Json) : Bool :=
  (a.getObjValAs? Bool "resident").toOption == some false ||
  (a.getObjValAs? Bool "taxResident").toOption == some false

/-- SINK 7 § (Lag 2025:1355), 2026: 22,5 %. -/
def sinkRateBp : Int := 2250
/-- IL 65 kap. 4 § andra stycket: the average total municipal rate, 2026 (SCB OE0101 region 00: 32,38 %). -/
def avgKommunBp : Int := 3238

def jIntField (j : Json) (k : String) : Int :=
  match j.getObjVal? k with
  | .ok (.num n) => numToInt n
  | _ => 0

def nrLine (args : List String) (j out : Json) : Json :=
  let adults := ((j.getObjValD TaxKernel.K.«adults».name).getArr?.toOption.getD #[]).toList
  if adults.isEmpty || !adults.all adultNonresidentSe then out else
  match parseCanon j with
  | .error _ => out
  | .ok c =>
    let il := copyLine args (j.setObjVal! TaxKernel.K.«seKommunBp».name (toJson avgKommunBp))
    -- the line's incomeTax holds the local tax and the surtaxes (begravningsavgift, public service-avgift) too
    -- `jsonIncomeTax` sums incomeTax, localIncomeTax and the surtaxes
    let fees := jIntField (il.getObjValD TaxKernel.K.«surtaxes».name) "begravningsavgift" +
      jIntField (il.getObjValD TaxKernel.K.«surtaxes».name) "publicServiceAvgift"
    let ilTax := jsonIncomeTax il - fees
    -- SINK route only for pay alone: a non-resident's capital income (kupongskatt, interest, rent) is not modelled here
    let sinkOk := c.adults.all (fun a => a.selfEmployment == 0 && a.pension == 0) && c.interest == 0 &&
      c.dividends == 0 && c.capitalGains == 0 && c.rentalIncome == 0
    let sink := c.adults.foldl (fun s a => s + max 0 a.wages * sinkRateBp / 10000) 0
    let useSink := sinkOk && decide (sink < ilTax)
    -- Lag (1994:1744) om allmän pensionsavgift 3 §: the fee is computed on earned income "om den enskilde är
    -- skattskyldig för inkomsten enligt inkomstskattelagen (1999:1229)"; pay taxed under lagen (1991:586) om särskild
    -- inkomstskatt för utomlands bosatta is not, so no pension fee is charged beside the 22.5 %.
    let base := if useSink then ((il.setObjVal! TaxKernel.K.«incomeTax».name (toJson sink)).setObjVal! TaxKernel.K.«localIncomeTax».name (toJson (0 : Int))).setObjVal! TaxKernel.K.«employeeSocial».name (toJson (0 : Int))
      else il
    let base := match base.getObjVal? TaxKernel.K.«surtaxes».name with
      | .ok (.obj _) =>
        let s := base.getObjValD TaxKernel.K.«surtaxes».name
        base.setObjVal! TaxKernel.K.«surtaxes».name ((s.setObjVal! TaxKernel.K.«begravningsavgift».name (toJson (0 : Int))).setObjVal!
          TaxKernel.K.«publicServiceAvgift».name (toJson (0 : Int)))
      | _ => base
    let notes := match base.getObjVal? TaxKernel.K.«unsupported».name with | .ok (.arr a) => a | _ => #[]
    match base with
    | .obj _ => base.setObjVal! TaxKernel.K.«unsupported».name (Json.arr (notes.push (Json.str (if useSink
        then s!"every adult non-resident: SINK (lag 1991:586 3, 5, 7 §§) 22,5 % of wages = {sink}, lower than IL tax at the average municipal rate ({ilTax}; SINK 4 §); no begravningsavgift or public service-avgift; pensionsavgift kept"
        else s!"every adult non-resident: IL tax on request (SINK 4 §) at the average municipal rate 32,38 % (IL 65 kap. 4 §), {ilTax}, lower than SINK 22,5 % ({sink}); no begravningsavgift or public service-avgift"))))
    | _ => out

def pitLine26 (args : List String) (j : Json) : Json := nrLine args (at2026 j) (copyLine args (at2026 j))

/-! Guards (PATTERN.md § 7): an employee aged 40 in Stockholm by annual wages, inkomstår 2026 against 2025. -/
def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
-- skiktgräns 625 800 -> 643 000 (state tax 3 440 less above it), pbb 59 200 (grundavdrag, jobbskatteavdrag), ibb 83 400
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [300000, 600000, 800000, 1200000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [29435, 86646, 170706, 373186]
#guard [300000, 600000, 800000, 1200000].map (fun w => jsonIncomeTax (origLine [] (hh w))) == [31447, 91808, 181028, 383708]
-- top-up (build/b2/se_patch26_jsa.py): JSA 67 kap. 7 sec. 25,1 % / 3,027 pbb, Stockholm 30,55 %, PS cap 1,42 ibb; at 800 000:
-- JSA = (3,027 x 59 200 - GA 17 400) x 30,55 % = 49 429, public service 1 % x 1,42 x 83 400 = 1 184
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((pitLine26 [] (hh 800000)).getObjValD TaxKernel.K.«surtaxes».name).getObjValD TaxKernel.K.«publicServiceAvgift».name == toJson (1184 : Int)
-- aged 70 (66+): 63 kap. 3 a sec. 2026 rows; 2025 values through the 2025 line
def hh70 (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (70 : Nat)), ("wages", w)]])]
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [300000, 600000].map (fun w => jsonIncomeTax (pitLine26 [] (hh70 w))) == [1298, 49308]
#guard [300000, 600000].map (fun w => jsonIncomeTax (origLine [] (hh70 w))) == [1367, 54743]
-- gfr1b: a non-resident employee on 1 500 000: SINK 22,5 % = 337 500 (lag 1991:586 7 §), below IL tax
def hhNr (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w), ("resident", false)]])]
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard jsonIncomeTax (pitLine26 [] (hhNr 1500000)) == 337500
-- no income: equal in both years
#guard jsonIncomeTax (pitLine26 [] (hh 0)) == jsonIncomeTax (origLine [] (hh 0))

end SeGlobal.Y2026

-- B7 statute tests: begin (kronor, inkomstår 2026; expected values by arithmetic from the anchored SINK rate (SeGlobal/Anchors.lean) and the quoted provisions; not the model's output)
section B7Sink
open TaxKernel TaxKernel.Global Lean
/- Lag (1991:586) om särskild inkomstskatt för utomlands bosatta (Lag 2025:1355): 3 § the tax is paid by persons
   "bosatta utomlands"; 7 § "Särskild inkomstskatt tas ut med 22,5 procent av skattepliktig inkomst ... Öretal som
   uppkommer vid beräkning av skatten bortfaller"; 4 § on request IL applies instead (the model takes the lower).
   IL at the average municipal rate 32,38 % (IL 65 kap. 4 §) on 2 000 000 kr of pay is at least
   32,38 % x (2 000 000 - grundavdrag 17 400) - jobbskatteavdrag at most (3,027 x 59 200 - 17 400) x 32,38 % (52 390)
   - pensionsavgift reduction at most 7 % x 8,07 x 83 400 (47 113) = 641 965 - 99 503 = 542 462 > SINK, so SINK applies:
   2 000 000: 22,5 % = 450 000; 2 000 003: 450 000,675, öretal dropped: 450 000;
   two non-resident adults on 2 000 000 and 1 500 000 (IL on the second at least 480 066 - 99 503 = 380 563):
   450 000 + 337 500 = 787 500.
   Lag (1994:1744) om allmän pensionsavgift 3 §: the fee is on income taxed under IL, so none beside SINK (employeeSocial 0);
   SINK replaces the municipal tax (localIncomeTax 0). A resident (3 §): not SINK, the line is left as it was. -/
-- provenance: statute (Lag (1991:586) 3, 4, 7 §§, via anchor anchor_SeGlobal_Y2026_sinkRateBp)
#guard jsonIncomeTax (SeGlobal.Y2026.nrLine [] (SeGlobal.Y2026.at2026 (SeGlobal.Y2026.hhNr 2000000)) (SeGlobal.Y2026.copyLine [] (SeGlobal.Y2026.at2026 (SeGlobal.Y2026.hhNr 2000000)))) == 450000
#guard jsonIncomeTax (SeGlobal.Y2026.nrLine [] (SeGlobal.Y2026.at2026 (SeGlobal.Y2026.hhNr 2000003)) (SeGlobal.Y2026.copyLine [] (SeGlobal.Y2026.at2026 (SeGlobal.Y2026.hhNr 2000003)))) == 450000
private def b7two : Json := Json.mkObj [("id", "a"), ("year", (2026 : Nat)), ("adults", Json.arr #[
  Json.mkObj [("age", (40 : Nat)), ("wages", (2000000 : Nat)), ("resident", false)],
  Json.mkObj [("age", (40 : Nat)), ("wages", (1500000 : Nat)), ("resident", false)]])]
#guard jsonIncomeTax (SeGlobal.Y2026.nrLine [] b7two (SeGlobal.Y2026.copyLine [] b7two)) == 787500
-- provenance: statute (Lag (1994:1744) 3 §, Lag (1991:586) 7 §, via anchor anchor_SeGlobal_Y2026_sinkRateBp)
#guard ((SeGlobal.Y2026.nrLine [] (SeGlobal.Y2026.at2026 (SeGlobal.Y2026.hhNr 2000000)) (SeGlobal.Y2026.copyLine [] (SeGlobal.Y2026.at2026 (SeGlobal.Y2026.hhNr 2000000)))).getObjValD TaxKernel.K.«employeeSocial».name) == toJson (0 : Int)
#guard ((SeGlobal.Y2026.nrLine [] (SeGlobal.Y2026.at2026 (SeGlobal.Y2026.hhNr 2000000)) (SeGlobal.Y2026.copyLine [] (SeGlobal.Y2026.at2026 (SeGlobal.Y2026.hhNr 2000000)))).getObjValD TaxKernel.K.«localIncomeTax».name) == toJson (0 : Int)
-- provenance: statute (Lag (1991:586) 3 §, via anchor anchor_SeGlobal_Y2026_sinkRateBp)
#guard SeGlobal.Y2026.nrLine [] (SeGlobal.Y2026.at2026 (SeGlobal.Y2026.hh 2000000)) (Json.str "unchanged") == Json.str "unchanged"
end B7Sink
-- B7 statute tests: end
