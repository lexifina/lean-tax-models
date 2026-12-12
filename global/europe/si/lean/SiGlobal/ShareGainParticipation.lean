import SiGlobal.CxeConcepts
import TaxKernel.Keys
import TaxKernel.KeyRead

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

Conditions (updated per Q6 audit 2026-11-26):
* Company taxpayer (resident or Slovenian PE): modelled (`g.entity == .company`), exception flag `siShareGainResidentOrPE` (default true).
* Ordinary share disposal included in fiscal profit: modelled (`shareGain`), exception flag `siShareGainOrdinaryDisposal` (default true).
* Participation >= 8%: modelled (`participationBp >= 800`, required).
* Holding period >= 6 months: modelled (`participationHeldDays >= 183` or `siShareGainSixCalendarMonths == true`; NOT met when absent).
* At least 1 continuous full-time employee: modelled (`employees >= 1` or `siShareGainContinuousFullTimeEmployee == true`; NOT met when absent).
* Exceptions (issuer in art. 8.a(2) listed jurisdiction under art. 25(3); seller liquidation within 10 years under art. 25(4)): exception flags `payerPrivilegedRegime`, `siShareGainIssuerOutsideExcludedLists`, `siShareGainSellerRecaptureResolved`; dynamic publication-date lists, 10-year recapture history, venture-capital (25(6)) and bank share exchanges (25(7)-(8)) not modelled (`unsupported`).
-/
namespace SiGlobal.ShareGainParticipation
open TaxKernel TaxKernel.Global Lean

def companyJ (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name
def gain (g : CanonGlobal) : Int := TaxKernel.K.«shareGain».int (companyJ g) 0

def heldOk (co : Json) : Bool :=
  if TaxKernel.K.«siShareGainSixCalendarMonths».has co then
    TaxKernel.K.«siShareGainSixCalendarMonths».bool co false
  else
    TaxKernel.K.«participationHeldDays».has co && TaxKernel.K.«participationHeldDays».int co 0 >= 183

def empOk (co : Json) : Bool :=
  if TaxKernel.K.«siShareGainContinuousFullTimeEmployee».has co then
    TaxKernel.K.«siShareGainContinuousFullTimeEmployee».bool co false
  else
    TaxKernel.K.«employees».has co && TaxKernel.K.«employees».int co 0 >= 1

def commonEligible (g : CanonGlobal) : Bool :=
  let co := companyJ g
  g.entity == .company &&
  TaxKernel.K.«participationBp».int co 0 >= 800 &&
  heldOk co &&
  empOk co &&
  TaxKernel.K.«siShareGainResidentOrPE».bool co true &&
  TaxKernel.K.«siShareGainOrdinaryDisposal».bool co true

def gainEligible (g : CanonGlobal) : Bool :=
  let co := companyJ g
  commonEligible g &&
  TaxKernel.K.«siShareGainIssuerOutsideExcludedLists».bool co true &&
  !(TaxKernel.K.«payerPrivilegedRegime».bool co false) &&
  TaxKernel.K.«siShareGainSellerRecaptureResolved».bool co true

/-- Signed reduction of the supplied fiscal profit, at the model integer unit: 50% exempt less 5% of exempt gain (net 19/40 = 47.5%) on qualifying gains, -50% on qualifying losses. -/
def reduction (g : CanonGlobal) : Int :=
  let x := gain g
  if x > 0 && gainEligible g then
    let ex50 := divR .down (x * 50) 100
    let addBack5 := divR .down (ex50 * 5) 100
    ex50 - addBack5
  else if x < 0 && commonEligible g then -(divR .down ((-x) * 50) 100)
  else 0

def adjust (g : CanonGlobal) : CanonGlobal :=
  let r := reduction g
  if r == 0 then g else
  let co := (companyJ g).setObjVal! TaxKernel.K.«profit».name
    (toJson (TaxKernel.K.«profit».int (companyJ g) 0 - r))
  { g with company := parseCompany co, raw := g.raw.setObjVal! TaxKernel.K.«company».name co }

def wrapFamily (f : Family) : Family :=
  { f with run := fun a g previous =>
      (f.run a (adjust g) previous).map fun c =>
        if reduction g != 0 && c.oecd == .cit && c.bearer == .entity then
          { c with statute := c.statute ++
            "; ZDDPO-2 25. člen (1)-(3), 26. člen (1): 50 % share-gain exemption less 5 % of exempt gain expense add-back (net 47,5 %); 50 % of qualifying share loss non-deductible" }
        else c }

def diagnostics (g : CanonGlobal) : List String :=
  if g.entity != .company || gain g == 0 then [] else
  (if !commonEligible g then
    ["SI share gain/loss (ZDDPO-2 25. člen (1)): relief requires explicit stake >= 8 % (participationBp >= 800), holding >= 6 months (participationHeldDays >= 183), and >= 1 full-time employee (employees >= 1)."]
   else []) ++
  ["SI share gain/loss (ZDDPO-2 25.-26. člen): continuous full-time employment throughout the holding period, art. 8.a(2) listed-jurisdiction publication dates, art. 25(4) 10-year seller-liquidation recapture, venture-capital (25(6)) and bank-exchange (25(7)-(8)) rules are not separately computed."]

def wrap (p : CxeConcepts.P) (m : GlobalModel) : GlobalModel :=
  let ordinary := CxeConcepts.wrap { p with gain := none, divAlways := true } m
  { ordinary with
    families := ordinary.families.map wrapFamily
    unsupported := fun a g => ordinary.unsupported a g ++ diagnostics g }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap CxeConcepts.params d.base,
           years := d.years.map (wrap CxeConcepts.params26) }

end SiGlobal.ShareGainParticipation
