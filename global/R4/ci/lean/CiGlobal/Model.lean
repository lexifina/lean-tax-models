import CiTax.Legacy
import CiGlobal.Consumption
import CiGlobal.Corporate
import CiGlobal.Other
import CiGlobal.Social
import CiGlobal.Property
import CiGlobal.Capital
import CiGlobal.Transfers
import CiGlobal.Absent

/-! # CI: kernel-2.0 model (generated; families one file each, DESIGN.md §6) -/

namespace CiGlobal
open TaxKernel TaxKernel.Global

/-- CGI 2025/2026 arts. 34(1), 45: "chiffre d'affaires annuel ... excède 500 000 000 de francs" for the real regime; the simplified real regime covers 200 000 001–500 000 000. The input has no turnover or regime-election facts. DGI-linked CGI https://cgici.com/V2025/page-5.html (SHA256 e297ab967de21438bea5740a88b637c960418f472b514d75cedde487f10f8dc9) and https://cgici.com/V2025/page-6.html (SHA256 1929c88ff91c588ee8464b456e8b46b5b2f9ddaf0b486f3cacd2c9751cbbc031); the V2026 counterparts retain the quoted conditions. -/
def selfEmploymentNotes (g : CanonGlobal) : List String :=
  if g.household.adults.any (·.selfEmployment != 0) then
    ["1100 selfEmployment: business tax regime requires annual turnover, prior-year and election facts (CGI arts. 34, 45)"]
  else []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  consumptionNotes g ++ corporateNotes g ++ otherNotes g ++ socialNotes g ++ propertyNotes g ++ capitalNotes g ++ transfersNotes g ++ selfEmploymentNotes g

def model : GlobalModel :=
  { (GlobalModel.ofCountry CiTax.country) with
    families := [vat, excise, corporate, vignette, contribEmployeur, cnpsRetraite, cnpsPfAt, ipfLet, ipfHome, ipfLand, mutImm, irvmDiv, ircInt, mutGratuit], unsupported, absent := absentList,
    notes := ["Côte d'Ivoire 2025 (R4): Code général des Impôts 2025 (DGI online edition at cgici.com/V2025, the CGI link of dgi.gouv.ci; includes the annexe fiscale 2025, loi n° 2024-1109 du 18 déc. 2024)"] }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (CiTax.country.computeWith args c).toJson :=
  conservative_pit model CiTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end CiGlobal
