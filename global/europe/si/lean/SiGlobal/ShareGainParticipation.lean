import SiGlobal.CxeConcepts

/-!
ZDDPO-2 25(1)-(3),26(1)-(2), versions applying2025 and2026.
25(1): "50% tega dobička ... najmanj 8% ... najmanj 6 mesecev ...
nepretrgoma za poln delovni čas zaposloval vsaj eno osebo".
26(1): "ne priznajo ... 5% ... dobičkov ... izvzeti iz davčne osnove".
25(2): "Izguba ... se ne prizna v višini 50%".
Official dated sources and original hashes: cover/SG1/SI_GAIN_EVIDENCE.json.
The supplied fiscal profit includes the declared signed share gain/loss.
Qualification facts are explicit certifications; absent facts are unknown.
-/
namespace SiGlobal.ShareGainParticipation
open TaxKernel TaxKernel.Global Lean

def companyJ (g : CanonGlobal) : Json := g.raw.getObjValD "company"
def gain (g : CanonGlobal) : Int := intField (companyJ g) "shareGain" 0
def commonEligible (g : CanonGlobal) : Bool :=
  g.entity == .company && intField (companyJ g) "participationBp" 0 >= 800 &&
  ["siShareGainResidentOrPE", "siShareGainOrdinaryDisposal",
   "siShareGainSixCalendarMonths", "siShareGainContinuousFullTimeEmployee"].all
    (fun key => boolField (companyJ g) key false)
def gainEligible (g : CanonGlobal) : Bool :=
  commonEligible g &&
  boolField (companyJ g) "siShareGainIssuerOutsideExcludedLists" false &&
  boolField (companyJ g) "siShareGainSellerRecaptureResolved" false

/-- Signed reduction of the supplied fiscal profit, at the model's integer unit. -/
def reduction (g : CanonGlobal) : Int :=
  let x := gain g
  if x > 0 && gainEligible g then divR .down (x * 19) 40
  else if x < 0 && commonEligible g then -(divR .down ((-x) * 50) 100)
  else 0
def adjust (g : CanonGlobal) : CanonGlobal :=
  let r := reduction g
  if r == 0 then g else
  let co := (companyJ g).setObjVal! "profit"
    (toJson (intField (companyJ g) "profit" 0 - r))
  { g with company := parseCompany co, raw := g.raw.setObjVal! "company" co }
def wrapFamily (f : Family) : Family :=
  { f with run := fun a g previous =>
      (f.run a (adjust g) previous).map fun c =>
        if reduction g != 0 && c.oecd == .cit && c.bearer == .entity then
          { c with statute := c.statute ++
            "; ZDDPO-2 25(1)-(3),26(1)-(2): explicit ordinary participation facts; 50% gain relief and5% of exempt gain expense add-back; 50% of qualifying loss is not deductible" }
        else c }
def diagnostics (g : CanonGlobal) : List String :=
  if g.entity != .company || gain g == 0 then [] else
  (if (gain g > 0 && !gainEligible g) || (gain g < 0 && !commonEligible g) then
    ["SI share gain/loss: participation, six calendar months, continuous full-time employment, resident/PE and ordinary disposal facts must be explicit; positive-gain issuer-list and seller recapture facts must also be explicit. Relief qualification is unknown where these facts are absent."]
   else []) ++
  ["SI share gain/loss: supplied fiscal profit includes the signed gain/loss. Venture-capital status, bank share exchanges, actual loss vintages and seller termination recapture histories are not computed; no additional special relief is inferred. Fractional tax-base adjustments use the model's integer currency unit."]
def wrap (p : CxeConcepts.P) (m : GlobalModel) : GlobalModel :=
  let ordinary := CxeConcepts.wrap { p with gain := none } m
  { ordinary with
    families := ordinary.families.map wrapFamily
    unsupported := fun a g => ordinary.unsupported a g ++ diagnostics g }
def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap CxeConcepts.params d.base,
           years := d.years.map (wrap CxeConcepts.params26) }
end SiGlobal.ShareGainParticipation
