import UsGlobal.TableAnchorsCa
import UsGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import UsGlobal.Sub

/-!
# United States 2025 (California, City of Los Angeles): sales tax (5112), federal and California excises (5121)

Sources (`us/law/`): 26 U.S.C. §§ 4081, 5001, 5041, 5051, 5701 (Cornell LII, current US Code; the rates quoted are
unchanged since 2018 or earlier per each section's amendment notes); CDTFA "California City & County Sales & Use Tax
Rates (effective July 1, 2025)" (archived 2025-07-03) and CDTFA "Tax Rates - Special Taxes and Fees" (archived
2024-07-17), official secondary sources for the state rates (grade B).
* **No federal VAT or general sales tax**: Subtitle D of the Internal Revenue Code levies only specific excises.
* **Sales tax, City of Los Angeles 9.750 %** (CDTFA table: state, county, city and district parts together). Food for
  home consumption, prescription medicines, utilities and services are outside or exempt (R&TC §§ 6359, 6369, 6353:
  not read; categories from the structure of the tax on tangible personal property, flagged).
* **Federal**: § 4081 (a) (2) (A) ordinary gasoline "18.3 cents per gallon", aviation gasoline "19.3 cents per gallon", diesel "24.3 cents per gallon", (B) + 0.1 cent
  (LUST); § 5701 (b) (1) cigarettes "$50.33 per thousand"; § 5001 (a) (1) "$13.50 on each proof gallon" (a proof gallon
  is half a gallon of pure alcohol); § 5041 (b) (1) still wine up to 16 % "$1.07 per wine gallon"; § 5051 (a) (1) beer
  "$18 on any barrels … to which clause (i) does not apply" ($16 on a brewer's first 6 million barrels: flagged).
* **California** (CDTFA "Sales Tax Rates for Fuels"): ordinary gasoline $0.596/gallon for 07/2024-06/2025 and
  $0.612/gallon for 07/2025-06/2026; aviation gasoline $0.186 and $0.190; diesel $0.454 and $0.466. The model selects the excise rate by the event date;
  the rate-table periods implement R&TC §§ 7360(d), 60050(c). Cigarettes remain $0.1435/stick ($2.87/pack of 20s);
  beer and wine $0.20, distilled spirits (100 proof or less) $3.30 per wine gallon.
* One US gallon = 3.785411784 litres; a barrel = 31 gallons.

**Customs (gap pass, kernel 2.8.0 `TariffRule`)**: HTSUS column 1 General rates of the representative goods (USITC 2025 Basic Edition, the same in Revision 32), specific duties per litre / kg / barrel (158.987 l), the Special column's Free treatment for USMCA, CAFTA-DR and the bilateral FTAs. The 2025 Chapter 99 duties (IEEPA, reciprocal, s. 232) depend on the entry date: every foreign-origin line carries a grade-C line.
-/

namespace UsGlobal.Consumption
open TaxKernel TaxKernel.Global AmerCommon UsGlobal

def vat : Vat :=
  { name := "Sales tax (Los Angeles)", standard := 975,
    classOf := fun gd => match gd with
      | .food | .medicines | .health | .education | .transport | .financial | .insurance | .rent | .water | .electricity | .gas | .communication | .newspapers | .hotels | .heatingOil => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "CDTFA rate table eff. 2025-07-01: City of Los Angeles 9.750 %"

/-
## California district transactions & use taxes and software/SaaS rules (2025 and 2026)

Sources:
* Cal. Rev. & Tax. Code § 7251.1 (`https://www.cdtfa.ca.gov/lawguides/vol1/tutl/7251-1.html`,
  SHA256 `a3bb4c4ef784daa32ef5a2670e5f15a9fad857b367661c6648478e87379354ad`):
  "The combined rate of all taxes imposed in accordance with this part in any county may not exceed 2 percent."
  (Special statutory exceptions authorize higher combined caps in designated counties/cities, reflected in CDTFA tables.)
* Cal. Rev. & Tax. Code § 7261 (`https://www.cdtfa.ca.gov/lawguides/vol1/tutl/7261.html`,
  SHA256 `c72eb1261be3f60edbb05045f656566be220eb8ada6dab866fcdd757a583ec20`):
  "imposing a tax for the privilege of selling tangible personal property at retail upon every retailer in the
  district at a rate of one-eighth of 1 percent, or a multiple thereof".
* CDTFA "California City & County Sales & Use Tax Rates" eff. July 1, 2025 (held `us/law/cdtfa_rates.txt`,
  SHA256 `d41f63dc9dfff4129097d90580c913ef9f87842286d008ef8fcf7a145a57e090`, includes LA Measure A +0.25% eff. Apr 1, 2025)
  and eff. October 1, 2026 (`https://www.cdtfa.ca.gov/taxes-and-fees/rates.aspx`, fetched 2026-12-04,
  SHA256 `b141d12798d59631491624b0f913cbd620f408701748c12a7ab840e2587dced8`, includes LA County +0.50% eff. Oct 1, 2026;
  combined rates 7.250% to 11.750%).
* Cal. Rev. & Tax. Code § 6010.9 (`https://www.cdtfa.ca.gov/lawguides/vol1/sutr/6010-9.html`,
  SHA256 `97753399ab8b87cdf832f8b73364796e79f65e5a30d4d17d73ba8b83cb00bfea`):
  '"Sale" and "purchase," for the purposes of this part, do not include the design, development, writing, translation,
  fabrication, lease, or transfer for a consideration of title or possession, of a custom computer program'.
* 18 CCR § 1502(f)(1)(D) & (f)(2) (`https://www.cdtfa.ca.gov/lawguides/vol1/sutr/1502.html`,
  SHA256 `191c9bee8c3ba0d0536c0a07799a16c64ea8158268793369e9515d2353f11984`):
  "(D) The sale or lease of a prewritten program is not a taxable transaction if the program is transferred by remote
  telecommunications from the seller's place of business, to or through the purchaser's computer and the purchaser does
  not obtain possession of any tangible personal property, such as storage media, in the transaction."

Conditions:
* Guarded to `g.year == 2025 || g.year == 2026` and `usState == "CA"` on `g.household.raw`.
* District retail sales/use tax fires only when `retailPurchases > 0` in `g.household.raw`.
* Software/SaaS rule fires only when one of `saasPurchase`, `electronicSoftwarePurchase`,
  `customSoftwarePurchase`, or `cannedTangibleSoftwarePurchase` is > 0 in `g.household.raw`.
* Existing `consumption`-basket Los Angeles sales tax lines are untouched.
-/

/-- CDTFA combined sales & use tax rate (parts per 10^8) eff. July 1, 2025; the base for 2026, changed from January 1,
April 1 and October 1, 2026 by `caDistrictRate2026JanDelta`, `caDistrictRate2026AprDelta`, `caDistrictRate2026Delta`. -/
def caDistrictRate2025Lookup (loc : String) : Option Nat :=
  match loc with
  | "adelanto" => some 7750000
  | "agoura hills" => some 9750000
  | "alameda" => some 10750000
  | "alameda county" => some 10250000
  | "albany" => some 10750000
  | "alhambra" => some 10500000
  | "aliso viejo" => some 7750000
  | "alpine county" => some 7250000
  | "alturas" => some 7250000
  | "amador city" => some 8000000
  | "amador county" => some 7750000
  | "american canyon" => some 7750000
  | "anaheim" => some 7750000
  | "anderson" => some 7750000
  | "angels camp" => some 8750000
  | "antioch" => some 9750000
  | "apple valley" => some 8750000
  | "arcadia" => some 10500000
  | "arcata" => some 10250000
  | "arroyo grande" => some 8750000
  | "artesia" => some 10500000
  | "arvin" => some 8250000
  | "atascadero" => some 8750000
  | "atherton" => some 9375000
  | "atwater" => some 8750000
  | "auburn" => some 7250000
  | "avalon" => some 10250000
  | "avenal" => some 8250000
  | "azusa" => some 10750000
  | "bakersfield" => some 8250000
  | "baldwin park" => some 10500000
  | "banning" => some 7750000
  | "barstow" => some 8750000
  | "beaumont" => some 7750000
  | "bell" => some 9750000
  | "bell gardens" => some 10500000
  | "bellflower" => some 10500000
  | "belmont" => some 9875000
  | "belvedere" => some 8250000
  | "benicia" => some 9625000
  | "berkeley" => some 10250000
  | "beverly hills" => some 9750000
  | "big bear lake" => some 7750000
  | "biggs" => some 8250000
  | "bishop" => some 8750000
  | "blue lake" => some 9750000
  | "blythe" => some 8750000
  | "bradbury" => some 9750000
  | "brawley" => some 8750000
  | "brea" => some 7750000
  | "brentwood" => some 8750000
  | "brisbane" => some 9875000
  | "buellton" => some 7750000
  | "buena park" => some 8750000
  | "burbank" => some 10500000
  | "burlingame" => some 9625000
  | "butte county" => some 8250000
  | "calabasas" => some 9750000
  | "calaveras county" => some 8250000
  | "calexico" => some 8250000
  | "california city" => some 8250000
  | "calimesa" => some 7750000
  | "calipatria" => some 7750000
  | "calistoga" => some 7750000
  | "camarillo" => some 7250000
  | "campbell" => some 9875000
  | "canyon lake" => some 7750000
  | "capitola" => some 9250000
  | "carlsbad" => some 7750000
  | "carmel-by-the-sea" => some 9250000
  | "carpinteria" => some 9000000
  | "carson" => some 10500000
  | "cathedral city" => some 9250000
  | "ceres" => some 8375000
  | "cerritos" => some 9750000
  | "chico" => some 9250000
  | "chino" => some 8750000
  | "chino hills" => some 7750000
  | "chowchilla" => some 8750000
  | "chula vista" => some 8750000
  | "citrus heights" => some 7750000
  | "city of commerce" => some 10500000
  | "city of industry" => some 9750000
  | "claremont" => some 9750000
  | "clayton" => some 8750000
  | "clearlake" => some 8750000
  | "cloverdale" => some 10000000
  | "clovis" => some 8975000
  | "coachella" => some 8750000
  | "coalinga" => some 8975000
  | "colfax" => some 7250000
  | "colma" => some 9875000
  | "colton" => some 8750000
  | "colusa" => some 8750000
  | "colusa county" => some 7750000
  | "compton" => some 10750000
  | "concord" => some 9750000
  | "contra costa county" => some 8750000
  | "corcoran" => some 8250000
  | "corning" => some 7750000
  | "corona" => some 8750000
  | "coronado" => some 7750000
  | "corte madera" => some 9000000
  | "costa mesa" => some 7750000
  | "cotati" => some 10250000
  | "covina" => some 10500000
  | "crescent city" => some 8250000
  | "cudahy" => some 10500000
  | "culver city" => some 10500000
  | "cupertino" => some 9125000
  | "cypress" => some 7750000
  | "daly city" => some 9875000
  | "dana point" => some 7750000
  | "danville" => some 8750000
  | "davis" => some 9250000
  | "del mar" => some 8750000
  | "del rey oaks" => some 9250000
  | "delano" => some 8250000
  | "desert hot springs" => some 8750000
  | "diamond bar" => some 9750000
  | "dinuba" => some 8500000
  | "dixon" => some 8375000
  | "dorris" => some 7250000
  | "dos palos" => some 7750000
  | "downey" => some 10500000
  | "duarte" => some 10500000
  | "dublin" => some 10250000
  | "dunsmuir" => some 7750000
  | "east palo alto" => some 9875000
  | "eastvale" => some 7750000
  | "el cajon" => some 8250000
  | "el centro" => some 8250000
  | "el cerrito" => some 10250000
  | "el dorado county" => some 7250000
  | "el monte" => some 10500000
  | "el segundo" => some 9750000
  | "elk grove" => some 8750000
  | "emeryville" => some 10500000
  | "encinitas" => some 7750000
  | "escalon" => some 8750000
  | "escondido" => some 8750000
  | "etna" => some 7250000
  | "eureka" => some 10250000
  | "exeter" => some 8750000
  | "fairfax" => some 9000000
  | "fairfield" => some 8375000
  | "farmersville" => some 8750000
  | "ferndale" => some 9500000
  | "fillmore" => some 7250000
  | "firebaugh" => some 7975000
  | "folsom" => some 7750000
  | "fontana" => some 8750000
  | "fort bragg" => some 9250000
  | "fort jones" => some 7250000
  | "fortuna" => some 9500000
  | "foster city" => some 9375000
  | "fountain valley" => some 8750000
  | "fowler" => some 8975000
  | "fremont" => some 10250000
  | "fresno" => some 8350000
  | "fresno county" => some 7975000
  | "fullerton" => some 7750000
  | "galt" => some 9250000
  | "garden grove" => some 8750000
  | "gardena" => some 10500000
  | "gilroy" => some 9125000
  | "glendale" => some 10500000
  | "glendora" => some 10750000
  | "glenn county" => some 7250000
  | "goleta" => some 8750000
  | "gonzales" => some 8750000
  | "grand terrace" => some 7750000
  | "grass valley" => some 8875000
  | "greenfield" => some 9500000
  | "gridley" => some 8250000
  | "grover beach" => some 8750000
  | "guadalupe" => some 8750000
  | "gustine" => some 8250000
  | "half moon bay" => some 9875000
  | "hanford" => some 8250000
  | "hawaiian gardens" => some 10500000
  | "hawthorne" => some 10500000
  | "hayward" => some 10750000
  | "healdsburg" => some 9750000
  | "hemet" => some 8750000
  | "hercules" => some 9250000
  | "hermosa beach" => some 9750000
  | "hesperia" => some 7750000
  | "hidden hills" => some 9750000
  | "highland" => some 7750000
  | "hillsborough" => some 9375000
  | "hollister" => some 9250000
  | "holtville" => some 7750000
  | "hughson" => some 7875000
  | "humboldt county" => some 8750000
  | "huntington beach" => some 7750000
  | "huntington park" => some 10500000
  | "huron" => some 8975000
  | "imperial" => some 7750000
  | "imperial beach" => some 8750000
  | "imperial county" => some 7750000
  | "indian wells" => some 7750000
  | "indio" => some 8750000
  | "inglewood" => some 10250000
  | "inyo county" => some 7750000
  | "ione" => some 7750000
  | "irvine" => some 7750000
  | "irwindale" => some 10750000
  | "isleton" => some 8750000
  | "jackson" => some 7750000
  | "jurupa valley" => some 7750000
  | "kerman" => some 8975000
  | "king city" => some 8750000
  | "kings county" => some 7250000
  | "kingsburg" => some 8975000
  | "la cañada flintridge" => some 10500000
  | "la habra" => some 8750000
  | "la habra heights" => some 9750000
  | "la mesa" => some 8500000
  | "la mirada" => some 9750000
  | "la palma" => some 8750000
  | "la puente" => some 10250000
  | "la quinta" => some 8750000
  | "la verne" => some 10500000
  | "lafayette" => some 9250000
  | "laguna beach" => some 7750000
  | "laguna hills" => some 7750000
  | "laguna niguel" => some 7750000
  | "laguna woods" => some 7750000
  | "lake county" => some 7250000
  | "lake elsinore" => some 8750000
  | "lake forest" => some 7750000
  | "lakeport" => some 8750000
  | "lakewood" => some 10500000
  | "lancaster" => some 11250000
  | "larkspur" => some 9250000
  | "lassen county" => some 7250000
  | "lathrop" => some 8750000
  | "lawndale" => some 10500000
  | "lemon grove" => some 8750000
  | "lemoore" => some 8250000
  | "lincoln" => some 7250000
  | "lindsay" => some 8750000
  | "live oak" => some 7250000
  | "livermore" => some 10250000
  | "livingston" => some 8750000
  | "lodi" => some 8250000
  | "loma linda" => some 7750000
  | "lomita" => some 10500000
  | "lompoc" => some 8750000
  | "long beach" => some 10500000
  | "loomis" => some 7500000
  | "los alamitos" => some 9250000
  | "los altos" => some 9125000
  | "los altos hills" => some 9125000
  | "los angeles" => some 9750000
  | "los angeles county" => some 9750000
  | "los banos" => some 8750000
  | "los gatos" => some 9250000
  | "loyalton" => some 7250000
  | "lynwood" => some 10750000
  | "madera" => some 8250000
  | "madera county" => some 7750000
  | "malibu" => some 10250000
  | "mammoth lakes" => some 7750000
  | "manhattan beach" => some 10250000
  | "manteca" => some 9000000
  | "maricopa" => some 8250000
  | "marin county" => some 8250000
  | "marina" => some 9250000
  | "mariposa county" => some 8250000
  | "martinez" => some 9750000
  | "marysville" => some 8250000
  | "maywood" => some 9750000
  | "mcfarland" => some 8250000
  | "mendocino county" => some 7875000
  | "mendota" => some 9225000
  | "menifee" => some 8750000
  | "menlo park" => some 9375000
  | "merced" => some 8250000
  | "merced county" => some 7750000
  | "mill valley" => some 9250000
  | "millbrae" => some 9375000
  | "milpitas" => some 9375000
  | "mission viejo" => some 7750000
  | "modesto" => some 8875000
  | "modoc county" => some 7250000
  | "mono county" => some 7250000
  | "monrovia" => some 10500000
  | "montague" => some 7250000
  | "montclair" => some 9000000
  | "monte sereno" => some 9125000
  | "montebello" => some 10500000
  | "monterey" => some 9250000
  | "monterey park" => some 10500000
  | "moorpark" => some 7250000
  | "moraga" => some 9750000
  | "moreno valley" => some 8750000
  | "morgan hill" => some 9125000
  | "morro bay" => some 8750000
  | "mount shasta" => some 7500000
  | "mountain house" => some 7750000
  | "mountain view" => some 9125000
  | "murrieta" => some 8750000
  | "napa" => some 8750000
  | "napa county" => some 7750000
  | "national city" => some 8750000
  | "needles" => some 7750000
  | "nevada city" => some 8875000
  | "nevada county" => some 7500000
  | "newark" => some 10750000
  | "newman" => some 7875000
  | "newport beach" => some 7750000
  | "norco" => some 8750000
  | "norwalk" => some 10500000
  | "novato" => some 9250000
  | "oakdale" => some 8375000
  | "oakland" => some 10250000
  | "oakley" => some 8750000
  | "oceanside" => some 8250000
  | "ojai" => some 7250000
  | "ontario" => some 8750000
  | "orange" => some 7750000
  | "orange county" => some 7750000
  | "orange cove" => some 7975000
  | "orinda" => some 9750000
  | "orland" => some 8250000
  | "oroville" => some 9250000
  | "oxnard" => some 9250000
  | "pacific grove" => some 9250000
  | "pacifica" => some 9875000
  | "palm desert" => some 8750000
  | "palm springs" => some 9250000
  | "palmdale" => some 11250000
  | "palo alto" => some 9125000
  | "palos verdes estates" => some 9750000
  | "paradise" => some 8750000
  | "paramount" => some 10500000
  | "parlier" => some 8975000
  | "pasadena" => some 10500000
  | "paso robles" => some 8750000
  | "patterson" => some 7875000
  | "perris" => some 7750000
  | "petaluma" => some 10250000
  | "pico rivera" => some 10750000
  | "piedmont" => some 10250000
  | "pinole" => some 10250000
  | "pismo beach" => some 8250000
  | "pittsburg" => some 9250000
  | "placentia" => some 8750000
  | "placer county" => some 7250000
  | "placerville" => some 8250000
  | "pleasant hill" => some 9250000
  | "pleasanton" => some 10250000
  | "plumas county" => some 7250000
  | "plymouth" => some 7750000
  | "point arena" => some 9250000
  | "pomona" => some 10500000
  | "port hueneme" => some 8750000
  | "porterville" => some 9250000
  | "portola" => some 7250000
  | "portola valley" => some 9375000
  | "poway" => some 7750000
  | "rancho cordova" => some 8750000
  | "rancho cucamonga" => some 7750000
  | "rancho mirage" => some 7750000
  | "rancho palos verdes" => some 9750000
  | "rancho santa margarita" => some 7750000
  | "red bluff" => some 7500000
  | "redding" => some 7250000
  | "redlands" => some 8750000
  | "redondo beach" => some 9750000
  | "redwood city" => some 9875000
  | "reedley" => some 9225000
  | "rialto" => some 7750000
  | "richmond" => some 9750000
  | "ridgecrest" => some 9250000
  | "rio dell" => some 9500000
  | "rio vista" => some 9125000
  | "ripon" => some 7750000
  | "riverbank" => some 7875000
  | "riverside" => some 8750000
  | "riverside county" => some 7750000
  | "rocklin" => some 7250000
  | "rohnert park" => some 9750000
  | "rolling hills" => some 9750000
  | "rolling hills estates" => some 9750000
  | "rosemead" => some 9750000
  | "roseville" => some 7750000
  | "ross" => some 8250000
  | "sacramento" => some 8750000
  | "sacramento county" => some 7750000
  | "salinas" => some 9250000
  | "san anselmo" => some 9250000
  | "san benito county" => some 8250000
  | "san bernardino" => some 8750000
  | "san bernardino county" => some 7750000
  | "san bruno" => some 9875000
  | "san carlos" => some 9375000
  | "san clemente" => some 7750000
  | "san diego" => some 7750000
  | "san diego county" => some 7750000
  | "san dimas" => some 9750000
  | "san fernando" => some 10500000
  | "san francisco" => some 8625000
  | "san francisco county" => some 8625000
  | "san gabriel" => some 10500000
  | "san jacinto" => some 8750000
  | "san joaquin" => some 7975000
  | "san joaquin county" => some 7750000
  | "san jose" => some 9375000
  | "san juan bautista" => some 9000000
  | "san juan capistrano" => some 7750000
  | "san leandro" => some 10750000
  | "san luis obispo" => some 8750000
  | "san luis obispo county" => some 7250000
  | "san marcos" => some 8750000
  | "san marino" => some 9750000
  | "san mateo" => some 9625000
  | "san mateo county" => some 9375000
  | "san pablo" => some 9500000
  | "san rafael" => some 9250000
  | "san ramon" => some 9750000
  | "sand city" => some 9250000
  | "sanger" => some 8725000
  | "santa ana" => some 9250000
  | "santa barbara" => some 9250000
  | "santa barbara county" => some 7750000
  | "santa clara" => some 9125000
  | "santa clara county" => some 9125000
  | "santa clarita" => some 9750000
  | "santa cruz" => some 9750000
  | "santa fe springs" => some 10750000
  | "santa maria" => some 8750000
  | "santa monica" => some 10750000
  | "santa paula" => some 9250000
  | "santa rosa" => some 10000000
  | "santee" => some 7750000
  | "saratoga" => some 9125000
  | "sausalito" => some 9250000
  | "scotts valley" => some 9750000
  | "seal beach" => some 9250000
  | "seaside" => some 9250000
  | "sebastopol" => some 10250000
  | "selma" => some 8475000
  | "shafter" => some 7250000
  | "shasta county" => some 7250000
  | "shasta lake" => some 7250000
  | "sierra county" => some 7250000
  | "sierra madre" => some 10500000
  | "signal hill" => some 10500000
  | "simi valley" => some 7250000
  | "siskiyou county" => some 7250000
  | "solana beach" => some 8750000
  | "solano county" => some 7375000
  | "soledad" => some 9250000
  | "solvang" => some 8750000
  | "sonoma" => some 10250000
  | "sonoma county" => some 9250000
  | "sonora" => some 8750000
  | "south el monte" => some 10750000
  | "south gate" => some 10750000
  | "south lake tahoe" => some 8750000
  | "south pasadena" => some 10500000
  | "south san francisco" => some 9875000
  | "st. helena" => some 8250000
  | "stanislaus county" => some 7875000
  | "stanton" => some 8750000
  | "stockton" => some 9000000
  | "suisun city" => some 9125000
  | "sunnyvale" => some 9125000
  | "susanville" => some 8250000
  | "sutter county" => some 7250000
  | "sutter creek" => some 8750000
  | "taft" => some 8250000
  | "tehachapi" => some 8250000
  | "tehama" => some 7250000
  | "tehama county" => some 7250000
  | "temecula" => some 8750000
  | "temple city" => some 9750000
  | "thousand oaks" => some 7250000
  | "tiburon" => some 8250000
  | "torrance" => some 10250000
  | "tracy" => some 8250000
  | "trinidad" => some 9500000
  | "trinity county" => some 7250000
  | "truckee" => some 9000000
  | "tulare" => some 8250000
  | "tulare county" => some 7750000
  | "tulelake" => some 7250000
  | "tuolumne county" => some 7250000
  | "turlock" => some 8625000
  | "tustin" => some 7750000
  | "twentynine palms" => some 7750000
  | "ukiah" => some 8875000
  | "union city" => some 10750000
  | "upland" => some 7750000
  | "vacaville" => some 8125000
  | "vallejo" => some 9250000
  | "ventura" => some 7750000
  | "ventura county" => some 7250000
  | "vernon" => some 10500000
  | "victorville" => some 8750000
  | "villa park" => some 7750000
  | "visalia" => some 8500000
  | "vista" => some 8250000
  | "walnut" => some 9750000
  | "walnut creek" => some 9250000
  | "wasco" => some 8250000
  | "waterford" => some 7875000
  | "watsonville" => some 9750000
  | "weed" => some 7500000
  | "west covina" => some 9750000
  | "west hollywood" => some 10500000
  | "west sacramento" => some 9250000
  | "westlake village" => some 9750000
  | "westminster" => some 9250000
  | "westmorland" => some 7750000
  | "wheatland" => some 7750000
  | "whittier" => some 10500000
  | "wildomar" => some 8750000
  | "williams" => some 8250000
  | "willits" => some 9125000
  | "willows" => some 8750000
  | "windsor" => some 9250000
  | "winters" => some 8250000
  | "woodlake" => some 8750000
  | "woodland" => some 8000000
  | "woodside" => some 9375000
  | "yolo county" => some 7250000
  | "yorba linda" => some 7750000
  | "yountville" => some 7750000
  | "yreka" => some 8750000
  | "yuba city" => some 7250000
  | "yucaipa" => some 8750000
  | "yucca valley" => some 8750000
  | "del norte county unincorporated area" => some 8250000
  | "kern county unincorporated area" => some 8250000
  | "monterey county unincorporated area" => some 8750000
  | "santa cruz county unincorporated area" => some 9500000
  | "yuba county unincorporated area" => some 8250000
  | _ => none

/-- CDTFA combined sales & use tax rate changes eff. October 1, 2026 (parts per 10^8). -/
def caDistrictRate2026Delta (loc : String) : Option Nat :=
  match loc with
  | "agoura hills" => some 10250000
  | "alhambra" => some 11000000
  | "arcadia" => some 11000000
  | "artesia" => some 11000000
  | "avalon" => some 10750000
  | "azusa" => some 11250000
  | "baldwin park" => some 11000000
  | "bell" => some 10250000
  | "bell gardens" => some 11250000
  | "bellflower" => some 11000000
  | "beverly hills" => some 10250000
  | "bradbury" => some 10250000
  | "burbank" => some 11000000
  | "calabasas" => some 11250000
  | "campbell" => some 10500000
  | "carson" => some 11000000
  | "cerritos" => some 10250000
  | "city of commerce" => some 11250000
  | "city of industry" => some 10250000
  | "claremont" => some 10250000
  | "compton" => some 11250000
  | "covina" => some 11250000
  | "cudahy" => some 11000000
  | "culver city" => some 11250000
  | "cupertino" => some 9750000
  | "del norte county unincorporated area" => some 8250000
  | "diamond bar" => some 10250000
  | "dos palos" => some 8250000
  | "downey" => some 11000000
  | "duarte" => some 11000000
  | "dunsmuir" => some 8250000
  | "el monte" => some 11000000
  | "el segundo" => some 10750000
  | "gardena" => some 11250000
  | "gilroy" => some 9750000
  | "glendale" => some 11000000
  | "glendora" => some 11250000
  | "hawaiian gardens" => some 11000000
  | "hawthorne" => some 11000000
  | "hermosa beach" => some 10250000
  | "hidden hills" => some 10250000
  | "huntington park" => some 11000000
  | "inglewood" => some 10750000
  | "irwindale" => some 11250000
  | "kern county unincorporated area" => some 8250000
  | "la cañada flintridge" => some 11000000
  | "la habra heights" => some 10250000
  | "la mirada" => some 10250000
  | "la puente" => some 10750000
  | "la verne" => some 11000000
  | "lakewood" => some 11000000
  | "lancaster" => some 11750000
  | "lawndale" => some 11000000
  | "lomita" => some 11000000
  | "long beach" => some 11000000
  | "los altos" => some 9750000
  | "los altos hills" => some 9750000
  | "los angeles" => some 10250000
  | "los angeles county" => some 10250000
  | "los gatos" => some 9875000
  | "lynwood" => some 11250000
  | "malibu" => some 10750000
  | "manhattan beach" => some 10750000
  | "maywood" => some 10250000
  | "mcfarland" => some 9250000
  | "milpitas" => some 10000000
  | "monrovia" => some 11000000
  | "monte sereno" => some 9750000
  | "montebello" => some 11000000
  | "monterey county unincorporated area" => some 8750000
  | "monterey park" => some 11000000
  | "morgan hill" => some 9750000
  | "mountain view" => some 9750000
  | "norwalk" => some 11000000
  | "oakland" => some 10750000
  | "palmdale" => some 11750000
  | "palo alto" => some 9750000
  | "palos verdes estates" => some 10250000
  | "paramount" => some 11000000
  | "pasadena" => some 11000000
  | "perris" => some 8750000
  | "pico rivera" => some 11250000
  | "pomona" => some 11000000
  | "rancho palos verdes" => some 10250000
  | "red bluff" => some 8500000
  | "redondo beach" => some 10250000
  | "rolling hills" => some 10250000
  | "rolling hills estates" => some 10250000
  | "rosemead" => some 10250000
  | "san dimas" => some 10250000
  | "san fernando" => some 11000000
  | "san gabriel" => some 11000000
  | "san jose" => some 10000000
  | "san marino" => some 11250000
  | "santa clara" => some 9750000
  | "santa clara county" => some 9750000
  | "santa clarita" => some 10250000
  | "santa cruz county unincorporated area" => some 9500000
  | "santa fe springs" => some 11500000
  | "santa monica" => some 11250000
  | "saratoga" => some 9750000
  | "sebastopol" => some 10500000
  | "sierra madre" => some 11000000
  | "signal hill" => some 11000000
  | "south el monte" => some 11250000
  | "south gate" => some 11250000
  | "south pasadena" => some 11000000
  | "sunnyvale" => some 9750000
  | "temple city" => some 11000000
  | "torrance" => some 10750000
  | "vernon" => some 11000000
  | "walnut" => some 10250000
  | "west covina" => some 10250000
  | "west hollywood" => some 11000000
  | "westlake village" => some 10250000
  | "whittier" => some 11000000
  | "yuba county unincorporated area" => some 8250000
  | _ => none

private def caTrimStr (s : String) : String :=
  let cs := s.toList.dropWhile Char.isWhitespace
  String.ofList (cs.reverse.dropWhile Char.isWhitespace).reverse

/-- CDTFA rates effective January 1, 2026 that differ from July 1, 2025 (CDTFA rates page, an archived copy
2026-02-14; added 11 Dec 2026, A4: the model had kept the July 2025 rates to September 30, 2026). -/
def caDistrictRate2026JanDelta : List (String × Nat) := [("culver city", 10750000), ("dos palos", 8250000), ("oakland", 10750000), ("sebastopol", 10500000)]

/-- CDTFA rates effective April 1, 2026 (unchanged July 1, 2026) that differ from July 1, 2025 (an archived copy captures
2026-05-18 and 2026-08-18). -/
def caDistrictRate2026AprDelta : List (String × Nat) := [("campbell", 10500000), ("culver city", 10750000), ("cupertino", 9750000), ("dos palos", 8250000), ("dunsmuir", 8250000), ("gilroy", 9750000), ("los altos", 9750000), ("los altos hills", 9750000), ("los gatos", 9875000), ("mcfarland", 9250000), ("milpitas", 10000000), ("monte sereno", 9750000), ("morgan hill", 9750000), ("mountain view", 9750000), ("oakland", 10750000), ("palo alto", 9750000), ("san jose", 10000000), ("santa clara", 9750000), ("santa clara county", 9750000), ("santa fe springs", 11000000), ("saratoga", 9750000), ("sebastopol", 10500000), ("sunnyvale", 9750000)]

def caDistrictRateLookup (year : Int) (saleDate : String) (loc : String) : Option Nat :=
  let key := (caTrimStr loc).toLower
  if year == 2026 && (saleDate == "" || saleDate >= "2026-10-01") then
    match caDistrictRate2026Delta key with
    | some r => some r
    | none => caDistrictRate2025Lookup key
  else if year == 2026 && saleDate >= "2026-04-01" then
    match caDistrictRate2026AprDelta.find? (·.1 == key) with
    | some (_, r) => some r
    | none => caDistrictRate2025Lookup key
  else if year == 2026 && saleDate >= "2026-01-01" then
    match caDistrictRate2026JanDelta.find? (·.1 == key) with
    | some (_, r) => some r
    | none => caDistrictRate2025Lookup key
  else
    caDistrictRate2025Lookup key

-- source: CDTFA "California City and County Sales and Use Tax Rates" pages effective 1 Jul 2025, 1 Jan, 1 Apr, 1 Jul and 1 Oct 2026; files and sha256 in UsGlobal/TableAnchorsCa.lean
-- provenance: statute (expected table parsed from the official source law/cdtfa_rates*.html (5 CDTFA rate pages), sha256 in UsGlobal/TableAnchorsCa.lean; parser the build tools)
#guard UsTableAnchors.expectedCa20250701.all (fun (l, r) => caDistrictRateLookup 2025 "2025-07-01" l == some r)
#guard UsTableAnchors.expectedCa20260101.all (fun (l, r) => caDistrictRateLookup 2026 "2026-01-01" l == some r)
#guard UsTableAnchors.expectedCa20260401.all (fun (l, r) => caDistrictRateLookup 2026 "2026-04-01" l == some r)
#guard UsTableAnchors.expectedCa20260701.all (fun (l, r) => caDistrictRateLookup 2026 "2026-07-01" l == some r)
#guard UsTableAnchors.expectedCa20261001.all (fun (l, r) => caDistrictRateLookup 2026 "2026-10-01" l == some r)

/-- Resolve CA combined sales & use tax rate (parts per 10^8; statewide base 7250000 = 7.250%)
    from city and/or county for tax years 2025 and 2026. -/
def caCombinedSalesRateE8 (year : Int) (saleDate city county : String) : Nat :=
  let cCity := (caTrimStr city).toLower
  let cCounty := (caTrimStr county).toLower
  let fromCity := if cCity != "" then caDistrictRateLookup year saleDate cCity else none
  match fromCity with
  | some r => r
  | none =>
    if cCounty == "" then 7250000
    else
      let c1 := if cCounty.endsWith " county" then cCounty else cCounty ++ " county"
      match caDistrictRateLookup year saleDate c1 with
      | some r => r
      | none =>
        match caDistrictRateLookup year saleDate (c1 ++ " unincorporated area") with
        | some r => r
        | none =>
          match caDistrictRateLookup year saleDate cCounty with
          | some r => r
          | none => 7250000

/-- California statewide + district transactions and use tax charges on `retailPurchases` (2025 and 2026). -/
def caDistrictSalesCharges (g : CanonGlobal) : List Charge :=
  if !(g.year == 2025 || g.year == 2026) then []
  else
  let h := g.household.raw
  if TaxKernel.K.«usState».str h != "CA" then []
  else
  let amt := pos (TaxKernel.K.«retailPurchase».int h)
  if amt <= 0 then []
  else
  let city := TaxKernel.K.«city».str h
  let county := TaxKernel.K.«county».str h
  let saleDate :=
    let d := TaxKernel.K.«saleDate».str h
    if d != "" then d else TaxKernel.K.«date».str h
  let rateE8 : Int := Int.ofNat (caCombinedSalesRateE8 g.year saleDate city county)
  let baseRateE8 : Int := 7250000
  let totalDue := divR .down (amt * rateE8) 100000000
  let baseDue := divR .down (amt * baseRateE8) 100000000
  let distDue := totalDue - baseDue
  let place := if city != "" then city else if county != "" then county else "California"
  let baseStat :=
    "Cal. Rev. & Tax. Code §§ 6051, 6201 (6.00% state sales/use) and §§ 7202-7203 (1.25% uniform Bradley-Burns local)"
  let distStat :=
    "Cal. Rev. & Tax. Code §§ 7251.1, 7261 (district transactions and use taxes; CDTFA rate table "
    ++ (if g.year == 2026 && (saleDate == "" || saleDate >= "2026-10-01") then "eff. 2026-10-01" else "eff. 2025-07-01")
    ++ s!": {place})"
  let cBase := charge .salesTax "California state and uniform local sales and use tax" amt
    (fun _ => amt) (fun _ => baseDue) (level := .state) (statute := baseStat)
  if rateE8 > baseRateE8 then
    let cDist := charge .salesTax "California district transactions and use (sales) tax" amt
      (fun _ => amt) (fun _ => distDue) (level := .local) (statute := distStat)
    [cBase, cDist]
  else
    [cBase]

/-- California computer software and SaaS sales & use tax treatment (2025 and 2026):
    custom software (R&TC § 6010.9; 18 CCR § 1502(f)(2)) and electronically transferred software / SaaS
    (18 CCR § 1502(f)(1)(D)) are exempt ($0); prewritten/canned software delivered on tangible storage
    media (18 CCR § 1502(f)(1)) is taxable at the applicable California combined sales/use tax rate. -/
def caSoftwareSalesCharges (g : CanonGlobal) : List Charge :=
  if !(g.year == 2025 || g.year == 2026) then []
  else
  let h := g.household.raw
  if TaxKernel.K.«usState».str h != "CA" then []
  else
  let saas := pos (TaxKernel.K.«saasPurchase».int h)
  let elec := pos (TaxKernel.K.«electronicSoftwarePurchase».int h)
  let cust := pos (TaxKernel.K.«customSoftwarePurchase».int h)
  let tang := pos (TaxKernel.K.«cannedTangibleSoftwarePurchase».int h)
  let exemptAmt := saas + elec + cust
  let city := TaxKernel.K.«city».str h
  let county := TaxKernel.K.«county».str h
  let saleDate :=
    let d := TaxKernel.K.«saleDate».str h
    if d != "" then d else TaxKernel.K.«date».str h
  let exemptCharges : List Charge :=
    if exemptAmt > 0 then
      [charge .salesTax "California software and SaaS sales and use tax (exempt)" exemptAmt
        (fun _ => 0) (fun _ => 0) (level := .state)
        (statute := "Cal. Rev. & Tax. Code § 6010.9 (custom computer program excluded from sale/purchase); 18 CCR § 1502(f)(1)(D) & (f)(2) (prewritten software transferred by remote telecommunications / SaaS without tangible storage media exempt)")]
    else []
  let tangCharges : List Charge :=
    if tang > 0 then
      let rateE8 : Int := Int.ofNat (caCombinedSalesRateE8 g.year saleDate city county)
      let due := divR .down (tang * rateE8) 100000000
      [charge .salesTax "California canned tangible software sales and use tax" tang
        (fun _ => tang) (fun _ => due) (level := .state)
        (statute := "Cal. Rev. & Tax. Code §§ 6051, 6201, 7251.1, 7261; 18 CCR § 1502(f)(1) (prewritten software transferred on tangible storage media taxable at applicable CA combined sales/use rate)")]
    else []
  exemptCharges ++ tangCharges

/-- Select City of Los Angeles sales tax only for basket lines with that purchase place. -/
def citySalesFamily (f : Family) : Family :=
  { f with run := fun args g prev =>
      let js := match g.raw.getObjValD TaxKernel.K.«consumption».name with
        | .arr a => a.toList
        | _ => []
      let lines := if js.length == g.consumption.length then
        ((g.consumption.zip js).filter fun (_, j) => TaxKernel.K.«salesTaxCity».str j == "Los Angeles").map (·.1)
        else []
      f.run args { g with consumption := lines } prev
        ++ caDistrictSalesCharges g
        ++ caSoftwareSalesCharges g }

def vatF : Family := citySalesFamily (vatFamily "5112 California sales and use tax" vat vatStatute .salesTax .state)

/-- litres per US gallon × 10^9 -/
def galL : Int := 3785411784

/-- General spirits rate: 26 U.S.C. 5001(a)(1), $13.50 per proof gallon;
5002(a)(10)-(11), a US gallon at 50% ABV. Coefficient scales dollars by 10^9, like galL.
Official text: https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleE-chap51-subchapA-partI-subpartA-sec5001.htm -/
def federal : List ExLine :=
  [{ good := .petrol, name := "Federal excise (gasoline)", num := 184000000, den := galL, statute := "26 U.S.C. § 4081 (a) (2) (A) (i), (B): 18.3 + 0.1 cents per gallon" },
   { good := .diesel, name := "Federal excise (diesel)", num := 244000000, den := galL, statute := "26 U.S.C. § 4081 (a) (2) (A) (iii), (B): 24.3 + 0.1 cents per gallon" },
   { good := .cigarettes, name := "Federal excise (cigarettes)", num := 5033, den := 100000, statute := "26 U.S.C. § 5701 (b) (1): $50.33 per thousand" },
   { good := .spirits, name := "Federal excise (distilled spirits)", num := 13500000000, den := galL / 2, pure := true, statute := "26 U.S.C. § 5001 (a) (1): $13.50 per proof gallon" },
   { good := .wine, name := "Federal excise (wine)", num := 1070000000, den := galL, statute := "26 U.S.C. § 5041 (b) (1): $1.07 per wine gallon (up to 16 %)" },
   { good := .beer, name := "Federal excise (beer)", num := 18000000000, den := 31 * galL, statute := "26 U.S.C. § 5051 (a) (1) (A) (ii): $18 per barrel" }]

def california : List ExLine :=
  [{ good := .petrol, name := "California motor vehicle fuel tax", num := 596000000, den := galL, statute := "CDTFA: $0.596 per gallon from July 1, 2024" },
   { good := .diesel, name := "California diesel fuel tax", num := 454000000, den := galL, statute := "CDTFA: $0.454 per gallon from July 1, 2024" },
   { good := .cigarettes, name := "California cigarette tax", num := 1435, den := 10000, statute := "CDTFA: $0.1435 per cigarette" },
   { good := .spirits, name := "California alcoholic beverage tax (spirits)", num := 3300000000, den := galL, statute := "CDTFA: $3.30 per wine gallon (100 proof or less)" },
   { good := .wine, name := "California alcoholic beverage tax (wine)", num := 200000000, den := galL, statute := "CDTFA: $0.20 per wine gallon" },
   { good := .beer, name := "California alcoholic beverage tax (beer)", num := 200000000, den := galL, statute := "CDTFA: $0.20 per wine gallon" }]

def californiaOther : List ExLine := california.filter fun l => l.good != .petrol && l.good != .diesel

/-- California per-gallon motor-fuel excises; CDTFA's dated table sets each window. -/
def caFuel (petrol diesel : Int) (period : String) : List ExLine :=
  [{ good := .petrol, name := "California motor vehicle fuel tax", num := petrol, den := galL,
     statute := s!"Cal. R&TC § 7360(d); CDTFA Sales Tax Rates for Fuels: {period}" },
   { good := .diesel, name := "California diesel fuel tax", num := diesel, den := galL,
     statute := s!"Cal. R&TC § 60050(c); CDTFA Sales Tax Rates for Fuels: {period}" }]

def caFuel2024_25 : List ExLine := caFuel 596000000 454000000 "07/2024-06/2025, gasoline $0.596 and diesel $0.454 per gallon"
def caFuel2025_26 : List ExLine := caFuel 612000000 466000000 "07/2025-06/2026, gasoline $0.612 and diesel $0.466 per gallon"

/-- Ordinary still wine: 26 U.S.C. 5041(a), (b)(1)-(3).
The exact boundaries are not more than 16%, over 16% through 21%, over 21% through 24%.
Above 24% is classified as distilled spirits by 5041(a), at the general 5001(a)(1) rate.
Official text: https://www.govinfo.gov/link/uscode/26/5041?year=2024
No producer credits under 5041(c) or exempt removals are presumed. -/
def federalWine : List ExciseRule :=
  [{ good := .wine, name := "Federal excise (wine)", perUnitNum := 1070000000,
     perUnitDen := galL, maxAbvBp := 1600,
     statute := "26 U.S.C. § 5041 (b) (1): $1.07 per wine gallon (up to 16 %)" },
   { good := .wine, name := "Federal excise (wine)", perUnitNum := 1570000000,
     perUnitDen := galL, minAbvBp := 1600, maxAbvBp := 2100,
     statute := "26 U.S.C. § 5041(b)(2): $1.57 per wine gallon (over 16% through 21%)" },
   { good := .wine, name := "Federal excise (wine)", perUnitNum := 3150000000,
     perUnitDen := galL, minAbvBp := 2100, maxAbvBp := 2400,
     statute := "26 U.S.C. § 5041(b)(3): $3.15 per wine gallon (over 21% through 24%)" },
   { good := .wine, name := "Federal excise (wine classified as distilled spirits)",
     perUnitNum := 13500000000, perUnitDen := galL / 2, onPureAlcohol := true,
     minAbvBp := 2400,
     statute := "26 U.S.C. § 5041(a): wine above 24% classified as distilled spirits; § 5001(a)(1): $13.50 per proof gallon" }]

/-- Federal tobacco classes whose statutory unit is mass, value, or cigar weight rather than a cigarette stick.
The optional shared `exciseGood` classification is projected to these neutral schedule names by
`ExciseConcepts`; the same rules can also be used directly with `good = other` and `sub`. -/
def federalTobaccoClasses : List ExciseRule :=
  [{ good := .other, sub := UsGlobal.UsSub.«pipeTobacco».text, name := "Federal excise (pipe tobacco)",
     perKgNum := 283110000, perKgDen := 45359237,
     statute := "26 U.S.C. § 5701(f): $2.8311 per pound" },
   { good := .other, sub := UsGlobal.UsSub.«rollYourOwnTobacco».text, name := "Federal excise (roll-your-own tobacco)",
     perKgNum := 2478000000, perKgDen := 45359237,
     statute := "26 U.S.C. § 5701(g): $24.78 per pound" },
   { good := .other, sub := UsGlobal.UsSub.«smallCigar».text, name := "Federal excise (small cigars)",
     perUnitNum := 5033, perUnitDen := 100000,
     statute := "26 U.S.C. § 5701(a)(1): cigars not over 3 pounds per thousand, $50.33 per thousand" },
   { good := .other, sub := UsGlobal.UsSub.«largeCigar».text, name := "Federal excise (large cigars, ad valorem)",
     adValoremBp := 5275, maxUnitPrice := 4026, priceDen := 5275,
     statute := "26 U.S.C. § 5701(a)(2): cigars over 3 pounds per thousand, 52.75% of sale price, capped at $0.4026 per cigar" },
   { good := .other, sub := UsGlobal.UsSub.«largeCigar».text, name := "Federal excise (large cigars, statutory cap)",
     perUnitNum := 4026, perUnitDen := 10000, minUnitPrice := 4026, priceDen := 5275,
     statute := "26 U.S.C. § 5701(a)(2): cigars over 3 pounds per thousand, 52.75% of sale price, capped at $0.4026 per cigar" }]

/-- Explicit aviation gasoline needs the separate federal § 4081(a)(2)(A)(ii), (B) rate. -/
def federalAviation : ExLine :=
  { good := .petrol, name := "Federal excise (aviation gasoline)", num := 194000000, den := galL,
    statute := "26 U.S.C. § 4081(a)(2)(A)(ii), (B): aviation gasoline 19.3 cents plus 0.1 cent LUST per gallon" }

/-- Ordinary gasoline excludes the explicitly identified aviation class. -/
def nonAviationGasolineSpends (g : CanonGlobal) : List Spend :=
  let js := (TaxKernel.K.«consumption».arr g.raw).toList
  if js.length == g.consumption.length then
    ((g.consumption.zip js).filter fun (s, j) =>
      !(s.good == .petrol && UsGlobal.UsSub.ofText (TaxKernel.K.«sub».str j) == .«aviationGasoline»)).map (·.1)
  else []

def federalAviationSpends (g : CanonGlobal) : List Spend :=
  let js := (TaxKernel.K.«consumption».arr g.raw).toList
  if js.length == g.consumption.length then
    ((g.consumption.zip js).filter fun (s, j) =>
      s.good == .petrol && UsGlobal.UsSub.ofText (TaxKernel.K.«sub».str j) == .«aviationGasoline»).map (·.1)
  else []

/-- CDTFA's separately published aviation rate for one fiscal period. -/
def caAviationFuel (num : Int) (period : String) : ExLine :=
  { good := .petrol, name := "California aviation gasoline tax", num := num, den := galL,
    statute := s!"Cal. R&TC § 7360(a), (b), (c), (d): subdivisions (b), (c) exclude aviation gasoline; CDTFA Excise Tax Rate for Aviation Gasoline: {period}" }

def caAviation2024_25 : ExLine := caAviationFuel 186000000 "07/2024-06/2025 $0.186 per gallon"
def caAviation2025_26 : ExLine := caAviationFuel 190000000 "07/2025-06/2026 $0.190 per gallon"

/-- A dated state fuel event needs a valid top-level date; an item date cannot select a whole Family.dated version. -/
def californiaFuelDateUnavailable (g : CanonGlobal) : Bool :=
  let d := TaxKernel.K.«date».str g.raw
  (TaxKernel.K.«consumption».arr g.raw).toList.any fun j =>
    TaxKernel.K.«fuelTaxState».str j == "CA" &&
    (["terminalRackRemoval", "refineryRackRemoval", "nonBulkStateEntry"] : List String).contains (TaxKernel.K.«fuelTaxEvent».str j) &&
    ((dateKey? d).isNone || (TaxKernel.K.«date».str j != "" && TaxKernel.K.«date».str j != d))

/-- California fuel levies need a stated in-state taxable event and a matching transaction date. -/
def californiaFuelSpends (g : CanonGlobal) : List Spend :=
  let js := (TaxKernel.K.«consumption».arr g.raw).toList
  let d := TaxKernel.K.«date».str g.raw
  if js.length == g.consumption.length && (dateKey? d).isSome then
    ((g.consumption.zip js).filter fun (s, j) =>
      TaxKernel.K.«fuelTaxState».str j == "CA" &&
      (["terminalRackRemoval", "refineryRackRemoval", "nonBulkStateEntry"] : List String).contains (TaxKernel.K.«fuelTaxEvent».str j) &&
      (TaxKernel.K.«date».str j == "" || TaxKernel.K.«date».str j == d) &&
      !(s.good == .petrol && UsGlobal.UsSub.ofText (TaxKernel.K.«sub».str j) == .«aviationGasoline»)).map (·.1)
  else []

def californiaAviationFuelSpends (g : CanonGlobal) : List Spend :=
  let js := (TaxKernel.K.«consumption».arr g.raw).toList
  let d := TaxKernel.K.«date».str g.raw
  if js.length == g.consumption.length && (dateKey? d).isSome then
    ((g.consumption.zip js).filter fun (s, j) =>
      s.good == .petrol && UsGlobal.UsSub.ofText (TaxKernel.K.«sub».str j) == .«aviationGasoline» &&
      TaxKernel.K.«fuelTaxState».str j == "CA" &&
      (["terminalRackRemoval", "refineryRackRemoval", "nonBulkStateEntry"] : List String).contains (TaxKernel.K.«fuelTaxEvent».str j) &&
      (TaxKernel.K.«date».str j == "" || TaxKernel.K.«date».str j == d)).map (·.1)
  else []

/-- California beer and wine excise needs an actual in-state sale by a statutory seller. -/
def californiaBeerWineSpends (g : CanonGlobal) : List Spend :=
  let js := (TaxKernel.K.«consumption».arr g.raw).toList
  if js.length == g.consumption.length then
    ((g.consumption.zip js).filter fun (_, j) =>
      TaxKernel.K.«alcoholSaleState».str j == "CA" &&
      (["manufacturer", "wineGrower", "importer"] : List String).contains (TaxKernel.K.«alcoholSellerRole».str j)).map (·.1)
  else []

/-- The California spirits line uses the ordinary-rate in-state sale with a named seller. -/
def californiaSpiritsSpends (g : CanonGlobal) : List Spend :=
  let js := (TaxKernel.K.«consumption».arr g.raw).toList
  if js.length == g.consumption.length then
    ((g.consumption.zip js).filter fun (_, j) =>
      TaxKernel.K.«alcoholSaleState».str j == "CA" &&
      (["manufacturer", "distilledSpiritsManufacturerAgent", "brandyManufacturer", "rectifier", "wholesaler"] : List String).contains (TaxKernel.K.«alcoholSellerRole».str j) &&
      0 < TaxKernel.K.«abvBp».int j && TaxKernel.K.«abvBp».int j <= 5000).map (·.1)
  else []

/-- California cigarette distribution requires a stated untaxed event in the state. -/
def californiaCigaretteSpends (g : CanonGlobal) : List Spend :=
  let js := (TaxKernel.K.«consumption».arr g.raw).toList
  if js.length == g.consumption.length then
    ((g.consumption.zip js).filter fun (_, j) =>
      TaxKernel.K.«cigaretteDistributionState».str j == "CA" &&
      (["untaxedSale", "untaxedUse", "untaxedRetailStock"] : List String).contains (TaxKernel.K.«cigaretteDistributionEvent».str j)).map (·.1)
  else []

/-- AS 43.50.090(a)-(b), 43.50.190(a)(3),(b), Alaska state base excise, 2025/2026.
Official held copy read 2026-11-28: https://www.akleg.gov/basis/statutes.asp?media=print&type=fetch&secStart=43.50.010&secEnd=43.50.990
exchange/law/US/ak_as4350.body; SHA256 69b940e55b6a04d975930793e8c4ae2f1474dc22aed3ab4d90299007425a9599.
"38 mills on each cigarette imported or acquired in the state"; "after June 30, 2007, 62 mills";
"in addition to"; "the person who first acquires the cigarettes in this state".
The explicit untaxedSale event denotes a first taxable commercial acquisition, rather than a taxed resale.
Only the base levy is calculated; the scope note leaves other charges and net remittance unresolved. -/
def alaskaCigaretteBase : ExLine :=
  { good := .cigarettes, name := "Alaska cigarette base excise", num := 1, den := 10,
    statute := "Alaska AS 43.50.090(a)-(b), 43.50.190(a)(3),(b): 38 + 62 mills per cigarette after June 30, 2007, unchanged for 2025/2026; first taxable commercial acquisition; base levy before additional charges and remittance adjustments" }

-- AS 43.50.090(d), AS 43.50.190(c): "The tax imposed under (a) of this section does not apply
-- to the first 400 cigarettes personally transported into the state by an individual for that
-- individual's personal consumption during the calendar month." (2025/2026; excess over 400
-- cigarettes = 400,000 milli-cigarettes taxed at 38 + 62 = 100 mills/cigarette in 2026.)
def alaskaCigaretteSpends (g : CanonGlobal) : List Spend :=
  let js := (TaxKernel.K.«consumption».arr g.raw).toList
  let d := TaxKernel.K.«date».str g.raw
  if js.length == g.consumption.length && (g.year == 2025 || g.year == 2026)
      && (dateKey? d).isSome && d.startsWith s!"{g.year}-" then
    ((g.consumption.zip js).filterMap fun (s, j) =>
      let isPersonal := (j.getObjValD TaxKernel.K.«personalImport».name).compress == "true"
      let eventOk := TaxKernel.K.«cigaretteDistributionEvent».str j == "untaxedSale" ||
        (g.year == 2026 && isPersonal &&
          (TaxKernel.K.«cigaretteDistributionEvent».str j == "personalImport" ||
           TaxKernel.K.«cigaretteDistributionEvent».str j == ""))
      let stateOk := TaxKernel.K.«cigaretteDistributionState».str j == "AK" ||
        (g.year == 2026 && isPersonal && TaxKernel.K.«cigaretteDistributionState».str j == "")
      if s.good == .cigarettes && TaxKernel.K.«good».str j == "cigarettes" &&
        TaxKernel.K.«region».str j == "AK" && stateOk && eventOk &&
        (TaxKernel.K.«date».str j == "" || TaxKernel.K.«date».str j == d) &&
        s.quantity >= 0 && s.quantity % 1000 == 0 &&
        TaxKernel.K.«exemption».str j == "" &&
        (j.getObjValD TaxKernel.K.«firstAcquisition».name).compress != "false" &&
        (["previouslyTaxed", "federalExempt", "tribalExempt"] : List String).all
          (fun k => (j.getObjValD k).compress != "true")
      then
        if isPersonal then
          if g.year == 2026 && s.quantity > 400000 then
            some { s with quantity := s.quantity - 400000 }
          else none
        else some s
      else none)
  else []

def alaskaCigaretteScope (g : CanonGlobal) : List String :=
  if ((TaxKernel.K.«consumption».arr g.raw).toList).any (fun j =>
      TaxKernel.K.«good».str j == "cigarettes" &&
      (TaxKernel.K.«region».str j == "AK" || TaxKernel.K.«cigaretteDistributionState».str j == "AK")) then
    ["Alaska cigarette excise (grade C): the base levy requires an explicit untaxedSale first taxable commercial acquisition in Alaska, whole-cigarette quantity and matching date/year. Licensing and approved-product facts are not verified; AS 43.50.200 additional tax, penalties and stamp/remittance adjustments are not computed. Personal imports, exemptions, taxed resales and other events are unresolved; a missing charge is not a zero-liability determination."]
  else []

/-- Alaska state alcoholic beverage excise, AS 43.60.010(a)(3)-(4), 43.60.011,
43.60.020(a)(1),(b), nonindexed rates for 2025 and 2026. Official compiled text read 2026-11-28:
https://www.akleg.gov/basis/statutes.asp?media=print&type=fetch&secStart=43.55.920&secEnd=43.60.050
Held exchange/law/US/ak_as4360_intake.body, SHA256
1e0b1f1403b1baf26866cd2620ddf341dc81b5f43c9a945dce6df7c29ec4868a.
Publisher consolidation/version date not stated; capture/read date identifies the held text.
The manufacturer/Alaska-sale inputs represent the sent ordinary first taxable sale,
with explicit monthlyClassTotal=true for complete monthly class volumes; explicit contrary facts are excluded. -/
def alaskaAlcoholSpends (g : CanonGlobal) (high : Bool) : List Spend :=
  let js := (TaxKernel.K.«consumption».arr g.raw).toList
  let d := TaxKernel.K.«date».str g.raw
  if js.length == g.consumption.length && (g.year == 2025 || g.year == 2026)
      && (dateKey? d).isSome && d.startsWith s!"{g.year}-" then
    ((g.consumption.zip js).filter fun (s, j) =>
      (s.good == .wine || s.good == .spirits) &&
      TaxKernel.K.«region».str j == "AK" && TaxKernel.K.«alcoholSaleState».str j == "AK" &&
      TaxKernel.K.«alcoholSellerRole».str j == "manufacturer" &&
      (TaxKernel.K.«date».str j == "" || TaxKernel.K.«date».str j == d) && s.quantity >= 0 &&
      0 < TaxKernel.K.«abvBp».int j && TaxKernel.K.«abvBp».int j <= 10000 &&
      -- AS43.60.010(a)(3)-(4): "21 percent ... or less" / "more than 21 percent".
      ((TaxKernel.K.«abvBp».int j > 2100) == high) &&
      !([.«cider», .«beer», .«maltBeverage»] : List UsGlobal.UsSub).contains (UsGlobal.UsSub.ofText (TaxKernel.K.«sub».str j)) &&
      TaxKernel.K.«exemption».str j == "" &&
      (j.getObjValD TaxKernel.K.«firstTaxableSale».name).compress != "false" &&
      -- AS43.60.020(a)(1),(b): complete preceding-month class volume must be explicit.
      (j.getObjValD TaxKernel.K.«monthlyClassTotal».name).compress == "true" &&
      -- AS 43.60.011: alcohol consigned to a state-licensed bonded warehouse is exempt until
      -- removed from the warehouse for sale or consignment to retailers.
      (["previouslyTaxed", "bondedMovement", "exempt"] : List String).all
        (fun k => (j.getObjValD k).compress != "true") &&
      ((j.getObjValD TaxKernel.K.«bondedWarehouse».name).compress != "true" ||
        (g.year == 2026 && (j.getObjValD TaxKernel.K.«removedFromWarehouse».name).compress == "true"))).map (·.1)
  else []

/-- AS43.60.020(a)(1),(b): "total number of gallons, including fractional gallons";
"respective total quantities of the classes". Sum before rounding; quantity is millilitres. -/
def alaskaAlcoholCharges (g : CanonGlobal) : List Charge :=
  ([false, true] : List Bool).filterMap fun high =>
    let spends := alaskaAlcoholSpends g high
    if spends.isEmpty then none else
    let qty := spends.foldl (fun total s => total + s.quantity) (0 : Int)
    -- AS43.60.010(a)(3)-(4): "$2.50 a gallon or fraction of a gallon" / "$12.80 a gallon".
    let centsPerGallon : Int := if high then 1280 else 250
    -- AS43.60.010(a)(3): "$2.50 a gallon or fraction of a gallon", after monthly aggregation.
    let cents := if high then divR .halfUp (qty * centsPerGallon * 1000000) galL
      else centsPerGallon * ((qty * 1000000 + galL - 1) / galL)
    let dollars := divR .halfUp cents 100
    some (charge .excise (if high then "Alaska alcoholic beverage excise (above 21% ABV)"
      else "Alaska alcoholic beverage excise (through 21% ABV)") qty id (fun _ => dollars)
      (event := if high then "monthly alcohol class above 21%" else "monthly alcohol class through 21%")
      (level := .state)
      (statute := s!"Alaska AS43.60.010(a)(3)-(4),43.60.011,43.60.020(a)(1),(b): 2025/2026 ordinary manufacturer Alaska first taxable sale, explicitly confirmed total monthly class volume; through21percent gallon-or-fraction units, above21percent proportional gallons; class tax {cents} cents, nearest integer USD shown; other events and qualifications unresolved"))

def alaskaAlcoholScope (g : CanonGlobal) : List String :=
  if ((TaxKernel.K.«consumption».arr g.raw).toList).any (fun j =>
      (["wine", "spirits"] : List String).contains (TaxKernel.K.«good».str j) &&
      (TaxKernel.K.«region».str j == "AK" || TaxKernel.K.«alcoholSaleState».str j == "AK")) then
    ["Alaska alcoholic beverage excise (grade C): only the ordinary first taxable Alaska sale by an identified manufacturer with ABV and matching date/year is calculated. Numeric amounts require monthlyClassTotal:true confirming complete preceding-month volume for each statutory strength class; absent, false or nonboolean confirmation leaves that class unresolved. Confirmed volumes are aggregated before applying the through-21% gallon-or-fraction ceiling or the above-21% gallon rate. No prior tax or bonded movement is assumed from that event contract; explicit contrary facts are excluded. Licensing, buyer and filer identities are not verified; beer/cider, other sellers, consignment, bonded warehouses, exemptions and other events remain unresolved; a missing charge is not a zero-liability determination."]
  else []

def exciseWith (ca : List ExLine) (aviation : ExLine) : Family :=
  { name := "5121 federal and California excises", covers := [.excise],
    run := fun _ g _ => exciseCharges (federal.filter (fun e => e.good != .wine)) (nonAviationGasolineSpends g)
      ++ exciseCharges [federalAviation] (federalAviationSpends g)
      ++ exciseRuleCharges federalWine g
      ++ exciseRuleCharges federalTobaccoClasses g true
      ++ ((exciseCharges (ca.filter fun e => e.good == .petrol || e.good == .diesel) (californiaFuelSpends g)).map fun c => { c with level := .state })
      ++ ((exciseCharges [aviation] (californiaAviationFuelSpends g)).map fun c => { c with level := .state })
      ++ ((exciseCharges (ca.filter fun e => e.good == .wine || e.good == .beer) (californiaBeerWineSpends g)).map fun c => { c with level := .state })
      ++ ((exciseCharges (ca.filter fun e => e.good == .spirits) (californiaSpiritsSpends g)).map fun c => { c with level := .state })
      ++ ((exciseCharges (ca.filter fun e => e.good == .cigarettes) (californiaCigaretteSpends g)).map fun c => { c with level := .state })
      ++ ((exciseCharges [alaskaCigaretteBase] (alaskaCigaretteSpends g)).map fun c => { c with level := .state })
      ++ alaskaAlcoholCharges g }

def exciseF : Family :=
  Family.dated "5121 federal and California excises" [.excise]
    (versions [((TaxKernel.Global.CalDay.ymd 2025 1 1), exciseWith (caFuel2024_25 ++ californiaOther) caAviation2024_25),
               ((TaxKernel.Global.CalDay.ymd 2025 7 1), exciseWith (caFuel2025_26 ++ californiaOther) caAviation2025_26)])

/-! ## 5123 customs import duties (kernel 2.8.0 `TariffRule`; gap pass 2026-11-21) -/

def tariff : TariffRule :=
  { name := "customs duty", country := (TaxKernel.Global.CountryIn.code TaxKernel.Global.Iso3166.US), vatOf := some vat,
    lines := [{ hs := "0207.14", perKgNum := 176, perKgDen := 1000, statute := "0207.14.00 17.6 cents/kg" },
      { hs := "1006.30.10", adValoremBp := 1120, statute := "1006.30.10 11.2 %" },
      { hs := "1006.30.90", perKgNum := 14, perKgDen := 1000, statute := "1006.30.90 1.4 cents/kg" },
      { hs := "2202.10", perUnitNum := 2, perUnitDen := 1000, statute := "2202.10.00 0.2 cents/liter" },
      { hs := "2203.00", statute := "2203.00.00 Free" },
      { hs := "2204.21.50", perUnitNum := 63, perUnitDen := 1000, statute := "2204.21.50 6.3 cents/liter" },
      { hs := "2204.21.80", perUnitNum := 169, perUnitDen := 1000, statute := "2204.21.80 16.9 cents/liter" },
      { hs := "2208.30", statute := "2208.30.30/.60 Free" },
      { hs := "2402.20.80", adValoremBp := 230, perKgNum := 105, perKgDen := 100, statute := "2402.20.80 $1.05/kg + 2.3 %" },
      { hs := "2402.20.90", adValoremBp := 320, perKgNum := 150, perKgDen := 100, statute := "2402.20.90 $1.50/kg + 3.2 %" },
      { hs := "2710.12.15", perUnitNum := 525, perUnitDen := 158987, statute := "2710.12.15 52.5 cents/bbl (158.987 l)" },
      { hs := "2710.19.11", perUnitNum := 105, perUnitDen := 158987, statute := "2710.19.11 10.5 cents/bbl (158.987 l)" },
      { hs := "3004.90", statute := "3004.90.10/.92 Free" },
      { hs := "4901.99", statute := "4901.99.00 Free" },
      { hs := "6109.10", adValoremBp := 1650, statute := "6109.10.00 16.5 %" },
      { hs := "8471.30", statute := "8471.30.01 Free" },
      { hs := "8517.13", statute := "8517.13.00 Free" },
      { hs := "8703.23", adValoremBp := 250, statute := "8703.23.01 2.5 %" },
      { hs := "8703.80", adValoremBp := 250, statute := "8703.80.00 2.5 %" }],
    otherBp := -1,
    preferences := [{ name := "USMCA, CAFTA-DR and the bilateral FTAs (special program indicators S, P, AU, BH, CL, CO, IL, KR, MA, OM, PA, PE, SG)", partners := [TaxKernel.Global.Iso3166.CA, TaxKernel.Global.Iso3166.MX, TaxKernel.Global.Iso3166.AU, TaxKernel.Global.Iso3166.BH, TaxKernel.Global.Iso3166.CL, TaxKernel.Global.Iso3166.CO, TaxKernel.Global.Iso3166.IL, TaxKernel.Global.Iso3166.KR, TaxKernel.Global.Iso3166.MA, TaxKernel.Global.Iso3166.OM, TaxKernel.Global.Iso3166.PA, TaxKernel.Global.Iso3166.PE, TaxKernel.Global.Iso3166.SG, TaxKernel.Global.Iso3166.CR, TaxKernel.Global.Iso3166.DO, TaxKernel.Global.Iso3166.GT, TaxKernel.Global.Iso3166.HN, TaxKernel.Global.Iso3166.NI, TaxKernel.Global.Iso3166.SV], statute := "HTSUS column 1 Special: Free" },
      { name := "US-Jordan FTA (JO)", partners := [TaxKernel.Global.Iso3166.JO], hsExcept := ["2204.21", "2402.20"], statute := "HTSUS column 1 Special: Free (JO)" }],
    mfnIfOriginUnknown := true,
    statute := "Harmonized Tariff Schedule of the United States (19 U.S.C. 1202), 2025 Basic Edition to Revision 32, column 1 General and Special" }

def customsF : Family := customsFamily [tariff] "5123 customs import duties (HTSUS)"

/-- Imported lines whose duty this model cannot settle (grade C lines; the MFN or preferential duty is still shown). -/
def customsFlags (g : CanonGlobal) : List String :=
  (consumptionC g).zipIdx.flatMap fun ((s, x, c), i) =>
    let hs := (c.hsRaw.code?).getD ""
    if !(x.imported || c.origin != TaxKernel.Global.OriginIn.absent) || tariff.isDomestic c || !tariff.takesGood s.good then [] else
    let o := if c.origin == TaxKernel.Global.OriginIn.absent then "not given" else c.origin.text
    let pre := s!"5120 customs duty: line {i + 1} ({s.good.name}), origin {o}, hs {hs}: "
    (if true then [pre ++ "2025 additional duties under HTSUS Chapter 99 (IEEPA: EO 14195 China from 4 Feb 2025, EO 14193/14194 Canada and Mexico from 4 Mar 2025, EO 14257 reciprocal tariffs from 5 Apr 2025; s. 232 automobiles from 3 Apr 2025) depend on the entry date, the origin and the good, and are not computed (grade C)"] else []) ++
    (if (c.origin.isOneOf [TaxKernel.Global.Iso3166.AG, TaxKernel.Global.Iso3166.AW, TaxKernel.Global.Iso3166.BS, TaxKernel.Global.Iso3166.BB, TaxKernel.Global.Iso3166.BZ, TaxKernel.Global.Iso3166.VG, TaxKernel.Global.Iso3166.CW, TaxKernel.Global.Iso3166.DM, TaxKernel.Global.Iso3166.GD, TaxKernel.Global.Iso3166.GY, TaxKernel.Global.Iso3166.HT, TaxKernel.Global.Iso3166.JM, TaxKernel.Global.Iso3166.MS, TaxKernel.Global.Iso3166.KN, TaxKernel.Global.Iso3166.LC, TaxKernel.Global.Iso3166.VC, TaxKernel.Global.Iso3166.TT]) then [pre ++ "a CBERA beneficiary (special indicator E/R) may enter some goods Free; not modelled, MFN booked (grade C)"] else [])

def customsUnknown (g : CanonGlobal) : List String := tariff.unknown g ++ customsFlags g

/-- A one-household line with the given consumption lines (for the guards). -/
def custLine (lines : String) : CanonGlobal :=
  match Lean.Json.parse ("{\"id\":\"h\",\"schema\":\"global/2.0\",\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40}]},\"consumption\":[" ++ lines ++ "]}") with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default

def families : List Family := [vatF, exciseF, customsF]

def absent : List Absent :=
  [{ oecd := .vat, why := "no federal value added or general sales tax: 26 U.S.C. Subtitle D (miscellaneous excise taxes) levies only specific excises; general sales taxes are state and local (5112)" }]

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String := (when (g.consumption.any fun s => s.good == .petrol || s.good == .diesel) "California fuel excise requires an identified California terminal-rack removal, refinery-rack removal or non-bulk state entry; other taxable events and exceptions need further facts (R&TC §§ 7362-7364, 60051-60052); the sales tax on fuel is taken at the general rate" ++ when (g.consumption.any fun s => s.good == .tobaccoOther) "federal and California tax on other tobacco products not modelled" ++ when (g.consumption.any (·.good == .beer)) "federal beer: $18 per barrel taken; the first 6 million barrels of each brewer pay $16 (5051 (a) (1) (A) (i))" ++ when (!g.consumption.isEmpty) "sales tax categories (food, medicines, utilities, services exempt or outside) from the structure of the tax, not from R&TC 6353-6369 read; hotels' transient occupancy tax (city) not modelled" ++ when (g.entity == .company) "a company's sales and use tax on its retail sales is modelled as the basket rule on its supplies") ++ customsUnknown g ++ alaskaCigaretteScope g ++ alaskaAlcoholScope g ++ when (californiaFuelDateUnavailable g) "California fuel date: a valid transaction date at the entity level, matching any item date, is needed to select the state fuel rate (grade C)"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 10975 } == 975
#guard vat.embedded { good := .food, amount := 10975 } == 0
-- 100 gallons of gasoline: federal 18.40 dollars, California 59.60
#guard (federal.head!).duty { good := .petrol, amount := 500, quantity := 378541 } == 18
#guard (caFuel2024_25.head!).duty { good := .petrol, amount := 500, quantity := 378541 } == 59
#guard (caFuel2025_26.head!).duty { good := .petrol, amount := 500, quantity := 378541 } == 61
#guard (caFuel2024_25[1]!).duty { good := .diesel, amount := 500, quantity := 378541 } == 45
#guard (caFuel2025_26[1]!).duty { good := .diesel, amount := 500, quantity := 378541 } == 46
-- 1,000 cigarettes: federal 50.33, California 143.50
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (federal.find? (·.good == .cigarettes)).get!.duty { good := .cigarettes, amount := 900, quantity := 1000000 } == 50
#guard (california.find? (·.good == .cigarettes)).get!.duty { good := .cigarettes, amount := 900, quantity := 1000000 } == 143
-- T-shirts from Viet Nam: 10 975 / 1,0975 = 10 000; / 1,165 = 8 583; 16.5 % = 1 416
#guard (tariff.charges (custLine "{\"good\":\"clothing\",\"amount\":10975,\"hs\":\"6109.10\",\"origin\":\"VN\"}")).map (·.due) == [1416]
-- from Mexico (USMCA, S): Free
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (tariff.charges (custLine "{\"good\":\"clothing\",\"amount\":10975,\"hs\":\"6109.10\",\"origin\":\"MX\"}")).map (·.due) == [0]
-- Chapter 99 flag on every foreign line
#guard (customsUnknown (custLine "{\"good\":\"clothing\",\"amount\":10975,\"hs\":\"6109.10\",\"origin\":\"VN\"}")).length == 1

-- Guards: CA district sales/use rates (2025 and 2026) and software/SaaS
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard caCombinedSalesRateE8 2025 "" "Alhambra" "" == 10500000
#guard caCombinedSalesRateE8 2026 "" "Alhambra" "" == 11000000
#guard caCombinedSalesRateE8 2026 "2026-06-15" "Alhambra" "" == 10500000
#guard caCombinedSalesRateE8 2026 "" "Lancaster" "" == 11750000
#guard caCombinedSalesRateE8 2025 "" "Lancaster" "" == 11250000
#guard caCombinedSalesRateE8 2026 "" "Los Angeles" "" == 10250000
#guard caCombinedSalesRateE8 2026 "" "" "Alpine" == 7250000
#guard divR .down (10000 * 11000000) 100000000 == 1100
#guard divR .down (50000 * 7250000) 100000000 == 3625

end UsGlobal.Consumption
