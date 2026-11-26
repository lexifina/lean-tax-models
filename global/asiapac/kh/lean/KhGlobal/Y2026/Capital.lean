import KhGlobal.Model
import TaxKernel.Global2.MultiYear

/-! # Cambodia 2026: capital gains tax of individuals (1100, new from 1.1.2026). sixth session; (errata hold settled):
immovable property is NOT taxed in 2026: Prakas 1130 art. 18 (1)-(2) (KPMG Cambodia Jan 2026, PwC Cambodia 2.4.2026) apply the tax to gains on immovable property arising from
1 January 2027 (0 % in 2026) and to the other capital assets (leases, investment assets, goodwill, IP, foreign currency, shares) from 1 January 2026 at 20 %. The immovable-property
rules below (80 % presumed deduction, principal-residence exemption, 2007 scope) apply from 2027 and are kept as definitions.
Prakas 1130 (31.12.2025; research entry 5, OCR of the Khmer scan: B):
* art. 5: 20 % of the capital gain, from 1 January 2026;
* art. 8 (1) immovable property: the taxpayer chooses a presumed deduction of 80 % of the proceeds or the actual documented
  costs (the model takes the lower gain: the Prakas example, 800 m riel sold, gain 160 m, tax 32 m = 4 % of proceeds);
  art. 8 (2) other capital: actual documented costs only;
* art. 6 (1) exempt: principal residence held at least 5 years (`mainHome`, `heldMonths` >= 60); farmland farmed by
  citizens, family succession and first family gift, state/diplomatic/expropriation (no input: listed);
* immovable capital arising from 1 January 2007 only: an acquisition before 2007 (`acquiredYear`) is outside.
Companies are taxed under the CIT (not this family). Vehicles, deposits and pension funds are not capital here. -/

namespace KhGlobal.Y2026
open TaxKernel TaxKernel.Global

def immovable (d : Disposal) : Bool := [AssetKind.home, .realEstate, .land].contains d.kind
def inScope (d : Disposal) : Bool := ![AssetKind.deposits, .pensionFund, .vehicle].contains d.kind
def exempt (d : Disposal) : Bool :=
  (immovable d && d.mainHome && d.heldMonths ≥ 60) || (immovable d && d.acquiredYear != 0 && d.acquiredYear < 2007)
/-- The taxable gain: immovable property the lower of the actual gain and 20 % of the proceeds (art. 8 (1)); other
capital the actual gain (art. 8 (2)). -/
def cgtBase (d : Disposal) : Int :=
  if immovable d then min (pos d.gain) (divR .down (2000 * pos d.proceeds) BP) else pos d.gain

def cgtSt : String := "Prakas 1130 (31.12.2025) art. 5 (20 %), art. 8 (80 % presumed deduction or actual costs for immovable property), art. 6 (1) (exemptions); OCR of the Khmer scan (B)"

def cgtF : Family :=
  { name := "1100 capital gains tax (Prakas 1130)", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      ((g.disposals.zipIdx.filter fun (d, _) => inScope d && !immovable d && !exempt d).map fun (d, k) =>
        charge .pit "Capital gains tax (20 %)" (pos d.gain) (fun _ => cgtBase d) (fun b => divR .down (2000 * b) BP)
          (event := s!"disposal {k + 1}") (level := .central) (statute := cgtSt ++
            (if [AssetKind.listedShares, .unlistedShares, .bonds].contains d.kind then
              "; Read actualPrakas1130art18(3): securities governedbyseparateprovisions. Read Prakas584(29July2026) transfer/reorganisationobligations, whichdoesnotestablishindividualsecurities20%rate/start. Existingpriced20% retained asqualifiedassumption, carried forward, 2026 unverified; separateoperativeinstrumentnotread."
             else "; Read actualofficialPrakas1130articles5/8/18(1):20%actualdocumentedgain onleases/goodwill/IP/foreigncurrencyfrom1January2026; otherclassifications/exemptionspartial."))) }

def cgtFamilies26 : List Family := [cgtF]

def cgtUnsupported26 (g : CanonGlobal) : List String :=
  if g.entity == .company || g.disposals.isEmpty then [] else
  ["capital gains tax:20%actualdocumentedgain onleases/goodwill/IP/foreigncurrencyfrom1January2026readPrakas1130arts5/8/18(1); securitiesart18(3)requiresseparateprovisions. Existingsecurities20%pricedassumption carried forward, 2026 unverified; separateinstrumentnotread. Prakas584transfer/reorganisationobligationsdo notestablishthatindividualrate. Otherclassification/exemptiondetailspartial."]
  ++ (if g.disposals.any (fun d => immovable d) then ["1100 capital gains tax on immovable property: Prakas 1130 art. 18 applies it to gains arising from 1 January 2027 (20 %; 80 % presumed deduction or actual costs): not taxed in 2026 (0 %), nothing charged for the immovable disposals of this line"] else [])

def gd (d : Disposal) : CanonGlobal := { id := "t", household := { id := "t" }, disposals := [d] }
-- immovable property: 0 % in 2026 (the Prakas example, land sold 800 m, cost 300 m, gives 32 m from 2027)
#guard (cgtF.run [] (gd { kind := .land, proceeds := 800000000, cost := 300000000 }) []).map (·.due) == []
#guard (cgtF.run [] (gd { kind := .realEstate, proceeds := 800000000, cost := 700000000 }) []).map (·.due) == []
#guard (cgtUnsupported26 (gd { kind := .land, proceeds := 800000000, cost := 300000000 })).length == 2
#guard (cgtUnsupported26 (gd { kind := .unlistedShares, proceeds := 800000000, cost := 300000000 })).length == 1
-- shares: actual gain only: 20 % x 500 m = 100 m
#guard (cgtF.run [] (gd { kind := .unlistedShares, proceeds := 800000000, cost := 300000000 }) []).map (·.due) == [100000000]
-- a home, mainHome or not: nothing in 2026
#guard (cgtF.run [] (gd { kind := .home, proceeds := 800000000, cost := 300000000, mainHome := true, heldMonths := 59 }) []).map (·.due) == []
-- other capital, a bond: 20 % of the actual gain
#guard (cgtF.run [] (gd { kind := .bonds, proceeds := 800000000, cost := 700000000 }) []).map (·.due) == [20000000]

end KhGlobal.Y2026
