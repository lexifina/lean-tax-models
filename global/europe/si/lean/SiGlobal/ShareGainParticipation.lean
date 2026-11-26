import SiGlobal.CxeConcepts

/-!
# Slovenia: corporate participation relief on share gains/losses and dividends (2025 and 2026)

national corporate income tax rule.
Official PISRS consolidations of Zakon o davku od dohodkov pravnih oseb (ZDDPO-2):
* 2025: NPB 22 (in force 01.01.2025–31.12.2025), https://pisrs.si/api/rezultat/neuradno-precisceno-besedilo/175784831/details,
  held `loopholes/cover/SG1/sources/si_zddpo_npb22.gz` (SHA256 `4aadf2a979d370fa1d8e7886d58757a1e6e6b68a2dee9c72775b95e1ab52c82a`).
* 2026: NPB 23 (in force from 01.01.2026), https://pisrs.si/api/rezultat/neuradno-precisceno-besedilo/392568894/details,
  held `loopholes/cover/SG1/sources/si_zddpo_npb23.gz` (SHA256 `0149080775813c8862b8cdb8e49c6b5eaa787911db05b7760cd7b7d611ade8b1`).

Operative quotes (identical in NPB 22 and NPB 23):
* 25. člen (1): "Pri določanju davčne osnove zavezanca rezidenta in nerezidenta, ki opravlja dejavnost oziroma posle v poslovni
  enoti ali preko poslovne enote v Sloveniji, ki ustvari dobiček iz odsvojitve lastniških deležev v gospodarskih družbah, zadrugah
  in drugih oblikah organiziranja, se 50% tega dobička izvzame iz davčne osnove zavezanca, če je bil zavezanec, ki ustvari dobiček,
  udeležen v kapitalu oziroma pri upravljanju druge osebe tako, da je imetnik poslovnega deleža, delnic ali glasovalnih pravic v
  višini najmanj 8% in znaša čas trajanja te udeležbe v kapitalu oziroma upravljanju gospodarske družbe, zadruge ali druge oblike
  organiziranja najmanj 6 mesecev in je v tem obdobju nepretrgoma za poln delovni čas zaposloval vsaj eno osebo."
* 25. člen (2): "Izguba iz odsvojitve lastniških deležev iz prvega odstavka tega člena se ne prizna v višini 50%."
* 25. člen (3): "Določbe prvega odstavka tega člena se ne uporabljajo za dobičke iz naložb v lastniške deleže v gospodarske družbe,
  zadruge in druge oblike organiziranja, ki imajo sedež ali kraj dejanskega delovanja poslovodstva v državah ali jurisdikcijah, ki
  so uvrščene na seznam iz drugega odstavka 8.a člena tega zakona."
* 26. člen (1): "... se odhodki, povezani z upravljanjem in financiranjem naložb v kapital gospodarskih družb, zadrug in drugih
  oblik organiziranja, ki omogočajo dohodke, ki se izvzemajo po 24. in 25. členu tega zakona, ne priznajo v znesku, ki je enak 5%
  zneska v davčnem obdobju prejetih dividend in dobičkov, ki so po 24. in 25. členu tega zakona izvzeti iz davčne osnove zavezanca."

Conditions:
* Company taxpayer (resident or Slovenian PE): modelled (`g.entity == .company`), override input flag `siShareGainResidentOrPE` (default true).
* Ordinary share disposal included in fiscal profit: modelled (`shareGain`), override input flag `siShareGainOrdinaryDisposal` (default true).
* Participation >= 8%: modelled (`participationBp >= 800`).
* Holding period >= 6 months: modelled (`participationHeldDays >= 183` when present, or absent as long-held per concept convention; override `siShareGainSixCalendarMonths`).
* At least 1 continuous full-time employee: modelled when `employees` is given (`employees >= 1`); override input flag `siShareGainContinuousFullTimeEmployee` (default true when `employees` is omitted).
* Issuer outside art. 8.a(2) excluded jurisdiction lists (positive gains only, art. 25(3)): input flags `siShareGainIssuerOutsideExcludedLists` (default true) and `!payerPrivilegedRegime`; dynamic publication-date lists not modelled.
* Seller liquidation within 10 years recapture (art. 25(4)-(5)), venture-capital companies (art. 25(6)), bank share exchanges (art. 25(7)-(8)): not modelled (override flag `siShareGainSellerRecaptureResolved` default true).
-/
namespace SiGlobal.ShareGainParticipation
open TaxKernel TaxKernel.Global Lean

def companyJ (g : CanonGlobal) : Json := g.raw.getObjValD "company"
def gain (g : CanonGlobal) : Int := intField (companyJ g) "shareGain" 0

def heldOk (co : Json) : Bool :=
  if CxeConcepts.has co "siShareGainSixCalendarMonths" then
    boolField co "siShareGainSixCalendarMonths" false
  else
    !CxeConcepts.has co "participationHeldDays" || intField co "participationHeldDays" 0 >= 183

def empOk (co : Json) : Bool :=
  if CxeConcepts.has co "siShareGainContinuousFullTimeEmployee" then
    boolField co "siShareGainContinuousFullTimeEmployee" false
  else if CxeConcepts.has co "employees" then
    intField co "employees" 0 >= 1
  else
    true

def commonEligible (g : CanonGlobal) : Bool :=
  let co := companyJ g
  g.entity == .company &&
  intField co "participationBp" 0 >= 800 &&
  heldOk co &&
  empOk co &&
  boolField co "siShareGainResidentOrPE" true &&
  boolField co "siShareGainOrdinaryDisposal" true

def gainEligible (g : CanonGlobal) : Bool :=
  let co := companyJ g
  commonEligible g &&
  boolField co "siShareGainIssuerOutsideExcludedLists" true &&
  !(boolField co "payerPrivilegedRegime" false) &&
  boolField co "siShareGainSellerRecaptureResolved" true

/-- Signed reduction of the supplied fiscal profit, at the model integer unit: 19/40 = 47.5% on qualifying gains, -50% on qualifying losses. -/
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
            "; ZDDPO-2 25. člen (1)-(3), 26. člen (1): 50 % share-gain exemption less 5 % of exempt gain expense add-back (net 47,5 %); 50 % of qualifying share loss non-deductible" }
        else c }

def diagnostics (g : CanonGlobal) : List String :=
  if g.entity != .company || gain g == 0 then [] else
  ["SI share gain/loss (ZDDPO-2 25.-26. člen): continuous full-time employment (where employees count is omitted), art. 8.a(2) listed-jurisdiction dates, art. 25(4) 10-year seller-liquidation recapture, venture-capital (25(6)) and bank-exchange (25(7)-(8)) rules are not separately computed."]

def wrap (p : CxeConcepts.P) (m : GlobalModel) : GlobalModel :=
  let ordinary := CxeConcepts.wrap { p with gain := none, divAlways := true } m
  { ordinary with
    families := ordinary.families.map wrapFamily
    unsupported := fun a g => ordinary.unsupported a g ++ diagnostics g }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap CxeConcepts.params d.base,
           years := d.years.map (wrap CxeConcepts.params26) }

end SiGlobal.ShareGainParticipation
