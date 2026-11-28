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
/- Ordonnance n° 2019-636 arts. 6, 15-16: an independent contributions use
"un revenu forfaitaire déclaré par le travailleur indépendant". Décret n° 2020-308
arts. 4, 6: "fixé à 12% du revenu forfaitaire mensuel déclaré par l'affilié" and
"fixé à 9% de l'assiette constituée par l'écart entre le revenu du travailleur
et le revenu plafond". Arrêté n° 2020-065/MEPS/CAB du 16 juillet 2020 arts. 4-7: "Le revenu plafond
mensuel ... est fixé à cent quatre-vingt mille (180.000) francs CFA".
The CNPS current legal-text index linked these official copies on 26 November 2026.
`selfEmployment` is annual business income, not monthly declaration.
Official CNPS PDFs: https://www.cnps.ci/wp-content/uploads/2020/08/ORDON-N-%C2%A6-2019-636-DU-17-07-2019-TRAVAILLEUR-INDEP.pdf
https://www.cnps.ci/wp-content/uploads/2020/08/Decret-n-%C2%A62020-308-du-4-mars-2020-fixant-les-modalit%C3%A9s-de-fonctionnement-des-r%C3%A9gimes-de-pr%C3%A9voyance-sociale-des-travailleurs-2.pdf
https://www.cnps.ci/wp-content/uploads/2020/08/Arr%C3%AAt%C3%A9-revenu-plancher-RSTI.pdf
Source SHA-256: ordonnance 0a8eaa1b6b94ecc3049672919055f908c0ea4b1715afdaf2685eb7b3a6f6f4f6;
décret c4a41b44f83c001fc11054aafe08ae46a17614530b1ec46d9a246ef72a70b18f;
arrêté b7ec8e5da07c0ded50cd370193d7196902e39022c253913956973a61074cf3f9. -/
def selfEmploymentNotes (g : CanonGlobal) : List String :=
  let workers := g.household.adults.filter (·.selfEmployment != 0)
  let business :=
    if workers.isEmpty then [] else
      ["1100 selfEmployment: business tax regime requires annual turnover, prior-year and election facts (CGI arts. 34, 45)"]
  let social :=
    if !(rstiNeedsFacts g) then [] else
      ["2300 independent social contributions: exact liability needs rstiCategory merchant or artisan, rstiDeclaredMonthlyIncome at least the category floor, and rstiAffiliationMonths 1-12; a booked statutory minimum may be below actual contributions; annual selfEmployment is not the declaration (ordonnance 2019-636 art. 16; décret 2020-308 arts. 4, 6; arrêté n° 2020-065/MEPS/CAB du 16 juillet 2020 arts. 4-7)"]
  business ++ social

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  consumptionNotes g ++ corporateNotes g ++ otherNotes g ++ socialNotes g ++ propertyNotes g ++ capitalNotes g ++ transfersNotes g ++ selfEmploymentNotes g

def model : GlobalModel :=
  { (GlobalModel.ofCountry CiTax.country) with
    families := [vat, excise, corporate, vignette, contribEmployeur, cnpsRetraite, cnpsPfAt, rstiDeclared, ipfLet, ipfHome, ipfLand, mutImm, irvmDiv, ircInt, mutGratuit], unsupported, absent := absentList,
    notes := ["Côte d'Ivoire 2025 (R4): Code général des Impôts 2025 (DGI online edition at cgici.com/V2025, the CGI link of dgi.gouv.ci; includes the annexe fiscale 2025, loi n° 2024-1109 du 18 déc. 2024)"] }

/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : Canon) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (CiTax.country.computeWith args c).toJson :=
  conservative_pit model CiTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end CiGlobal
