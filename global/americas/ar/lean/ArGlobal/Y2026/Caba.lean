import ArGlobal.Consumption
import ArGlobal.Capital

/-! # Argentina 2026: IIBB (CABA) thresholds and the impuesto cedular (builder B1, reviewer R1 rows ar 1, 5)

* 5112 IIBB (CABA): Ley 6927 (Ley Tarifaria 2026) Anexo arts. 3, 5-11 keep the 2025 rates; the higher-rate thresholds
  are $2.004.000.000 (arts. 3, 6, 8-11) and $364.000.000 (art. 5, commerce) from 1.1.2026, and $2.154.300.000 /
  $391.128.000 from 1.6.2026 (Ley 6948). By the event date (`Family.dated`); the band still reads the line's turnover.
* 1100 impuesto cedular: LIG art. 26 n) (Ley 27.802 art. 192) exempts the art. 99 real-estate gains for sales from
  1.1.2026; the art. 98 c) charge on unlisted shares stays. -/

namespace ArGlobal.Y2026.Caba
open TaxKernel TaxKernel.Global AmerCommon Lean

def iibbWith (bigT bigCT : Int) (co : Company) : Int :=
  let big := decide (co.turnover > bigT)
  let bigC := decide (co.turnover > bigCT)
  isum ((co.sales.filter (fun s => !s.exported)).map fun s => divR .down (ArGlobal.Consumption.iibbRate big bigC s.good * pos s.net) BP)

def famWith (bigT bigCT : Int) (st : String) : Family :=
  { ArGlobal.Consumption.iibbF with
    run := fun _ g _ =>
      if g.entity != .company || g.company.sales.isEmpty || !ArGlobal.Consumption.cabaCompany g then [] else
      [charge .salesTax "Impuesto sobre los Ingresos Brutos (CABA)" (isum (g.company.sales.map (·.net))) id
        (fun _ => iibbWith bigT bigCT g.company) (event := "sales") (level := .state) (statute := st)] }

def stA : String := "Ley 6927 (Ley Tarifaria CABA 2026) Anexo arts. 3, 5-11: 3 % / 2 % transport / higher rates above $364.000.000 (commerce) or $2.004.000.000 (rates as 2025)"
def stB : String := "Ley 6927 Anexo arts. 3, 5-11 as substituted by Ley 6948, from 1.6.2026: higher rates above $391.128.000 (commerce) or $2.154.300.000"

def iibbF26 : Family :=
  Family.dated "5112 impuesto sobre los ingresos brutos (CABA)" [.salesTax]
    (versions [((TaxKernel.Global.CalDay.ymd 2026 1 1), famWith 2004000000 364000000 stA), ((TaxKernel.Global.CalDay.ymd 2026 6 1), famWith 2154300000 391128000 stB)])

def cedEv : String := "; 2026: art. 98 c) unchanged by Ley 27.802; art. 99 real-estate gains exempt for sales from 1.1.2026 (art. 26 n))"

def cedF26 : Family :=
  { ArGlobal.Capital.cedF with
    run := fun a g p =>
      ((ArGlobal.Capital.cedF.run a g p).filter fun ch => ch.isId ArGlobal.Capital.cedSharesId).map
        fun ch => { ch with statute := ch.statute ++ cedEv } }

def notes26 (g : CanonGlobal) : List String :=
  (if g.entity != .company && g.disposals.any (fun d => (d.kind == .home || d.kind == .realEstate || d.kind == .land) && (d.acquiredYear == 0 || decide (d.acquiredYear ≥ 2018))) then
    ["1100 impuesto cedular: real-estate gains (LIG art. 99) exempt for sales from 1.1.2026 (art. 26 n), Ley 27.802 art. 192): no charge"] else [])
  ++ (if g.entity == .company && !g.company.sales.isEmpty then ["5112 IIBB (CABA) 2026: thresholds by the event date ($364.000.000 / $2.004.000.000 to 31.5.2026, $391.128.000 / $2.154.300.000 from 1.6.2026); band by the line's turnover"] else [])

-- IIBB: 2025 thresholds reproduce the 2025 function
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard iibbWith 1670000000 303200000 { turnover := 400000000, sales := [{ good := .clothing, net := 400000000 }] } == ArGlobal.Consumption.iibb { turnover := 400000000, sales := [{ good := .clothing, net := 400000000 }] }
-- commerce, turnover 380 000 000: 5 % in 2025 and to 31.5.2026 (> 364 000 000), 3 % from 1.6.2026 (< 391 128 000)
#guard ArGlobal.Consumption.iibb { turnover := 380000000, sales := [{ good := .clothing, net := 380000000 }] } == 19000000
#guard iibbWith 2004000000 364000000 { turnover := 380000000, sales := [{ good := .clothing, net := 380000000 }] } == 19000000
#guard iibbWith 2154300000 391128000 { turnover := 380000000, sales := [{ good := .clothing, net := 380000000 }] } == 11400000
-- turnover 350 000 000: 5 % in 2025 (> 303 200 000), 3 % in 2026
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ArGlobal.Consumption.iibb { turnover := 350000000, sales := [{ good := .clothing, net := 350000000 }] } == 17500000
#guard iibbWith 2004000000 364000000 { turnover := 350000000, sales := [{ good := .clothing, net := 350000000 }] } == 10500000
-- restaurants, turnover 1 800 000 000: 4,5 % in 2025 (> 1 670 000 000), 3 % in 2026 (< 2 004 000 000)
#guard ArGlobal.Consumption.iibb { turnover := 1800000000, sales := [{ good := .restaurants, net := 1800000000 }] } == 81000000
#guard iibbWith 2004000000 364000000 { turnover := 1800000000, sales := [{ good := .restaurants, net := 1800000000 }] } == 54000000

def gLine (s : String) : CanonGlobal :=
  match Json.parse s with
  | .ok j => match parseGlobal j with
    | .ok g => g
    | .error _ => default
  | .error _ => default

def c1 : CanonGlobal := gLine "{\"id\":\"a\",\"schema\":\"global/2.0\",\"household\":{\"id\":\"a\",\"adults\":[{\"age\":45,\"wages\":1000000}]},\"disposals\":[{\"kind\":\"realEstate\",\"proceeds\":100000000,\"cost\":60000000,\"heldMonths\":36,\"acquiredYear\":2019},{\"kind\":\"unlistedShares\",\"proceeds\":20000000,\"cost\":10000000,\"heldMonths\":36}]}"
-- 2025: 15 % of 40 000 000 and of 10 000 000; 2026: the shares only
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (ArGlobal.Capital.cedF.run [] c1 []).map (·.due) == [6000000, 1500000]
#guard (cedF26.run [] c1 []).map (·.due) == [1500000]

end ArGlobal.Y2026.Caba
