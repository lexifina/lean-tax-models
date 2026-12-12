import TaxKernel.Global.Master
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Portugal (Azores) 2026 — Reinvested-Profits IRS Tax Credit (`Req46AzoresReinvest`)

## Statutory Basis (Tax Year 2026)
1. **DLR n.º 2/99/A, de 20 de janeiro** (adapted and republished in Annex to **DLR n.º 42/2008/A, de 7 de outubro**,
   DR n.º 194/2008, Série I; consolidated text in force 2026-01-01 as amended by **DLR n.º 27/2025/A**, art. 90.º):
   - **Art. 4.º n.º 2**: Applies to IRS owed by: (a) individuals tax-resident in the Azores; (b) non-residents of
     Portugal on Azores-sourced income not attributable to a permanent establishment outside the Azores.
   - **Art. 4.º n.º 3**: *"Relativamente ao rendimento das categorias referidas nos artigos 4.º e 5.º do CIRS,
     aplica-se o disposto no artigo 6.º do presente diploma."*
     - **Statutory drafting fault**: Art. 4.º(3) retains pre-Lei 30-G/2000 CIRS article references (former Category C
       commercial/industrial in art. 4.º and Category D agricultural in art. 5.º). Under the 2026 CIRS, Category B
       business income is **art. 3.º**, **art. 4.º** merely defines commercial/industrial/agricultural activities, and
       **art. 5.º** is **Category E (investment/capital income)**.
     - `strictCitation = false` (default): purposive reading applying art. 6.º to Category B commercial, industrial,
       and agricultural sole-proprietor profits (CIRS art. 3.º n.º 1 al. a) & art. 4.º), excluding Category B
       professional services (CIRS art. 3.º n.º 1 al. b) / art. 151.º) and Category E capital income (CIRS art. 5.º).
     - `strictCitation = true`: literal reading of the unamended citation to CIRS arts. 4.º and 5.º — Category B
       (art. 3.º) is outside the literal reference, and art. 5.º (Category E) has no commercial/industrial/agricultural
       profits under art. 6.º(1), yielding €0 credit.
   - **Art. 6.º n.º 1** (redação art. 90.º do DLR n.º 27/2025/A, 2026): Credit against IRS coleta, capped at coleta
     (*"até ao limite da mesma"*), for reinvested commercial, industrial, and agricultural profits:
     - `a)` **20 %** (2000 bp) on São Miguel and Terceira, with a **+25 % majoração** (**25 %** / 2500 bp) in the
       municipalities of **Nordeste** and **Povoação** (São Miguel) and **Praia da Vitória** (Terceira);
     - `b)` **30 %** (3000 bp) on **São Jorge**, **Faial**, and **Pico**;
     - `c)` **40 %** (4000 bp) on **Santa Maria**, **Graciosa**, **Flores**, and **Corvo**.
   - **Art. 6.º n.º 2**: Eligible investment is fixed assets directly allocated to operations (*activo fixo
     directamente afecto à exploração*), excluding luxury, superfluous, purely decorative items, and voluntary
     improvements (*bens de luxo, supérfluos, mera decoração e benfeitorias voluntárias*).
   - **Art. 6.º n.º 4**: Eligible strategic sectors are designated annually in the Azores Regional Budget (ORAA).
   - **Art. 6.º n.º 5**: Unused credit amounts may be carried forward for up to **3 subsequent tax years**.
   - **Art. 6.º n.º 6**: Cumulable with national incentives of the same nature.
2. **DLR n.º 27/2025/A (ORAA 2026)**, DR n.º 250/2025, Série I, 2025-12-30, **art. 46.º n.º 1**:
   Lists the 10 eligible strategic sectors for 2026 (`a`–`j`):
   - `a` / `tourism` — tourism promotion & rehabilitation of tourist establishments
   - `b` / `fishing_vessels` — acquisition of new fishing vessels
   - `c` / `rd` — scientific research & experimental development (R&D) of relevant interest
   - `d` / `exports_innovation` — strengthening regional export capacity & innovative tradable goods
   - `e` / `social_support` — business-level social support investments
   - `f` / `waste_renewables_energy` — waste/effluent treatment, renewable energy & energy efficiency
   - `g` / `aquaculture_fish` — aquaculture & fish processing
   - `h` / `ev_passenger` — electric passenger vehicles (light or heavy)
   - `i` / `ev_goods` — electric goods vehicles
   - `j` / `water_storage_200m3` — physical water storage structures (> 200 m³) & distribution on farms

## New Optional Input Key (on `household`, or fallback top-level)
When `"azoresReinvestment"` is absent or `null`, this family emits `[]` (no change to any existing line).
Object `"azoresReinvestment"`:
- `"amount"` (`Int`, €): amount reinvested in qualifying fixed assets in 2026.
- `"island"` (`String`): Azores island name (e.g. `"São Miguel"`, `"Terceira"`, `"Pico"`, `"Corvo"`).
- `"municipality"` (`String`, optional, default `""`): concelho name (`"Nordeste"`, `"Povoação"`, `"Praia da Vitória"`
  trigger the +25 % majoração on their respective islands, giving 25 %).
- `"sector"` (`String`): 2026 ORAA art. 46.º(1) sector letter (`"a"`..`"j"`) or canonical name listed above.
- `"waterStorageM3"` (`Int`, optional): for sector `j`, tank capacity in m³; if provided, must be `> 200`.
- `"businessProfit"` (`Int`, optional): eligible commercial/industrial/agricultural profit cap (€). If omitted,
  defaults to the sum of adults' positive `pt_accountingProfit` (when supplied) or positive `selfEmployment`.
- `"activityType"` (`String`, optional, default `"commercial"`): `"commercial"`, `"industrial"`, `"agricultural"`
  (eligible); `"professional"` or `"capital"` / `"capital_art5"` (ineligible -> €0).
- `"directOperationalUse"` (`Bool`, optional, default `true`): art. 6.º(2) operational allocation condition.
- `"nonEligibleAsset"` (`Bool`, optional, default `false`): art. 6.º(2) exclusion (luxury/superfluous/decor/voluntary).
- `"carryforward"` (`Int`, optional, default `0`): unused art. 6.º credit from prior years (€).
- `"carryforwardYearsAgo"` (`Int`, optional, default `1`): years elapsed since origination (`1..3` under art. 6.º(5)).
- `"azoresNonResidentNoMainlandPE"` (`Bool`, optional, default `false`): art. 4.º(2)(b) non-resident nexus.
- `"strictCitation"` (`Bool`, optional, default `false`): when `true`, applies literal CIRS arts. 4.º/5.º reference.

## Provision Conditions Matrix
- Tax year 2026 only: **modelled** (wired only into `PtGlobal.Y2026.model` + guarded on `year == 2026`).
- Azores tax residence (art. 4.º(2)(a)) or non-resident Azores-sourced without external PE (art. 4.º(2)(b)): **modelled**
  (via household `region` and `azoresNonResidentNoMainlandPE`).
- Commercial/industrial/agricultural Category B income vs professional/capital (art. 4.º(3), art. 6.º(1)): **modelled**
  (via `activityType` and `strictCitation`).
- Island & municipality rates (art. 6.º(1)(a)–(c), art. 90.º DLR 27/2025/A): **modelled**.
- Reinvestment capped at eligible business profits (art. 6.º(1)): **modelled**.
- Fixed asset direct operational use & luxury/decor exclusions (art. 6.º(2)): **input flags**.
- 2026 ORAA strategic sectors a–j incl. >200 m³ water storage (art. 6.º(4), DLR 27/2025/A art. 46.º(1)): **modelled**.
- 3-year carryforward window (art. 6.º(5)): **modelled**.
- Coleta limit (art. 6.º(1)): **modelled** (capped at positive remaining 1100 PIT coleta in `prior`).
- Cumulation with national deductions (art. 6.º(6)): **modelled** (runs after 1.x PIT coleta & national deductions).
- Reinvestment holding/timing verification (e.g. 3-year reinvestment deadline / administrative proof): **not modelled**.
-/

namespace PtGlobal.Y2026.Req46AzoresReinvest
open TaxKernel TaxKernel.Global Lean

private def norm (s : String) : String :=
  let cs := s.toList.dropWhile Char.isWhitespace |>.reverse.dropWhile Char.isWhitespace |>.reverse
  (String.ofList cs).toLower

def isAzoresRegion (r : String) : Bool :=
  ["azores", "açores", "acores", "pt-20", "raa", "região autónoma dos açores",
   "regiao autonoma dos acores"].contains (norm r)

/-- Rate in basis points under DLR 2/99/A art. 6.º n.º 1 (redação art. 90.º do DLR 27/2025/A, 2026).
    Nordeste and Povoação are municipalities on São Miguel; Praia da Vitória is on Terceira. -/
def rateBp (island municipality : String) : Int :=
  let i := norm island
  let m := norm municipality
  if ["são miguel", "sao miguel", "saomiguel", "s. miguel"].contains i then
    if ["nordeste", "povoação", "povoacao"].contains m then 2500 else 2000
  else if i == "terceira" then
    if ["praia da vitória", "praia da vitoria"].contains m then 2500 else 2000
  else if ["são jorge", "sao jorge", "saojorge", "s. jorge", "faial", "pico"].contains i then
    3000
  else if ["santa maria", "santamaria", "graciosa", "flores", "corvo"].contains i then
    4000
  else
    0

/-- Canonical ORAA 2026 (DLR 27/2025/A art. 46.º n.º 1) strategic sector check. -/
def isEligibleSector2026 (sector : String) (waterStorageM3 : Option Int := none) : Bool :=
  match norm sector with
  | "a" | "tourism" | "turismo" => true
  | "b" | "fishing_vessels" | "pesca" | "embarcacoes_pesca" => true
  | "c" | "rd" | "i&d" | "investigacao" => true
  | "d" | "exports_innovation" | "exportacao" | "inovacao" => true
  | "e" | "social_support" | "apoio_social" => true
  | "f" | "waste_renewables_energy" | "residuos" | "renovaveis" | "eficiencia_energetica" => true
  | "g" | "aquaculture_fish" | "aquicultura" => true
  | "h" | "ev_passenger" | "veiculos_eletricos_passageiros" => true
  | "i" | "ev_goods" | "veiculos_eletricos_mercadorias" => true
  | "j" | "water_storage_200m3" | "armazenagem_agua" =>
    match waterStorageM3 with
    | some m3 => m3 > 200
    | none => true
  | _ => false

def isEligibleActivity (activityType : String) : Bool :=
  ["commercial", "industrial", "agricultural", "comercial", "industrial", "agricola", "agrícola"].contains
    (norm activityType)

private def getObj? (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with
  | .ok .null => none
  | .ok v => some v
  | .error _ => none

private def getIntOpt (j : Json) (k : String) : Option Int :=
  match j.getObjVal? k with
  | .ok .null => none
  | .ok v =>
    match v.getInt? with
    | .ok n => some n
    | .error _ => none
  | .error _ => none

private def adultsJson (g : CanonGlobal) : List Json :=
  match g.household.raw.getObjValD TaxKernel.K.«adults».name with
  | .arr xs => xs.toList
  | _ => []

/-- Default eligible business profit when `businessProfit` is not explicitly provided:
    sum of positive `pt_accountingProfit` across adults if any > 0, else sum of positive `selfEmployment`. -/
def defaultBusinessProfit (g : CanonGlobal) : Int :=
  let acc := isum ((adultsJson g).map fun a => pos (TaxKernel.K.«pt_accountingProfit».int a))
  if acc > 0 then acc
  else isum (g.household.adults.map fun a => pos a.selfEmployment)

/-- Pure calculation of the 2026 Azores reinvested-profits IRS credit (€). -/
def computeCredit (isAzoresRes : Bool) (nonResAzoresNoExtPE : Bool) (strictCitation : Bool)
    (activityType : String) (island municipality sector : String) (waterM3 : Option Int)
    (directOp : Bool) (nonEligibleAsset : Bool) (amount businessProfit : Int)
    (carryforward carryforwardYearsAgo : Int) (priorPit : Int) : (Int × Int) :=
  let nexusOk := isAzoresRes || nonResAzoresNoExtPE
  let actOk := !strictCitation && isEligibleActivity activityType
  let sectorOk := isEligibleSector2026 sector waterM3
  let assetOk := directOp && !nonEligibleAsset
  let rate := rateBp island municipality
  let effBase :=
    if nexusOk && actOk && sectorOk && assetOk && rate > 0 then
      min (pos amount) (pos businessProfit)
    else 0
  let currentDed := divR .down (effBase * rate) 10000
  let validCf :=
    if nexusOk && actOk && carryforward > 0 && 1 ≤ carryforwardYearsAgo && carryforwardYearsAgo ≤ 3 then
      carryforward
    else 0
  let applied := min (currentDed + validCf) (pos priorPit)
  (effBase, applied)

def family : Family :=
  { name := "1100 IRS (Açores): dedução por reinvestimento de lucros (DLR 2/99/A art. 4.º n.º 3, art. 6.º)",
    covers := [],
    run := fun _ g prior =>
      if g.entity == .company || g.household.year != 2026 then [] else
      match (getObj? g.household.raw "azoresReinvestment").orElse (fun _ => getObj? g.raw "azoresReinvestment") with
      | none => []
      | some obj =>
        let regionStr :=
          match g.household.str? "region" with
          | some r => r
          | none => TaxKernel.K.«region».str g.raw ""
        let isAzRes := isAzoresRegion regionStr
        let nonResAz := TaxKernel.K.«azoresNonResidentNoMainlandPE».bool obj false
        let strictCit := TaxKernel.K.«strictCitation».bool obj false
        let actType := TaxKernel.K.«activityType».str obj TaxKernel.K.«commercial».name
        let island := TaxKernel.K.«island».str obj ""
        let muni := TaxKernel.K.«municipality».str obj ""
        let sector := TaxKernel.K.«sector».str obj ""
        let waterM3 := getIntOpt obj "waterStorageM3"
        let directOp := TaxKernel.K.«directOperationalUse».bool obj true
        let nonEligAsset := TaxKernel.K.«nonEligibleAsset».bool obj false
        let amount := TaxKernel.K.«amount».int obj 0
        let profit := (getIntOpt obj "businessProfit").getD (defaultBusinessProfit g)
        let cf := TaxKernel.K.«carryforward».int obj 0
        let cfYrs := TaxKernel.K.«carryforwardYearsAgo».int obj 1
        let priorPit := pos (isum ((prior.filter fun c => c.oecd == .pit).map (·.due)))
        let (effBase, applied) :=
          computeCredit isAzRes nonResAz strictCit actType island muni sector waterM3
            directOp nonEligAsset amount profit cf cfYrs priorPit
        let statuteText :=
          if strictCit then
            "DLR 2/99/A (rep. DLR 42/2008/A) art. 4.º n.º 3 (literal CIRS arts. 4.º/5.º citation: Category B art. 3.º omitted; art. 5.º is Category E)"
          else
            "DLR 2/99/A (rep. DLR 42/2008/A, red. DLR 27/2025/A art. 90.º) art. 4.º n.º 2-3, art. 6.º n.º 1-2,4-6; DLR 27/2025/A (ORAA 2026) art. 46.º n.º 1"
        [charge .pit
          "IRS (Açores): dedução por reinvestimento de lucros (DLR 2/99/A art. 4.º n.º 3, art. 6.º)"
          effBase (fun _ => 0) (fun _ => 0)
          (credit := applied) (refundable := true)
          (event := "year") (level := .state)
          (statute := statuteText)] }

-- Unit checks on statutory rates, sectors, caps, carryforward, and drafting fault
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard rateBp "São Miguel" "" == 2000
#guard rateBp "São Miguel" "Nordeste" == 2500
#guard rateBp "São Miguel" "Povoação" == 2500
#guard rateBp "São Miguel" "Praia da Vitória" == 2000
#guard rateBp "Terceira" "" == 2000
#guard rateBp "Terceira" "Praia da Vitória" == 2500
#guard rateBp "Terceira" "Nordeste" == 2000
#guard rateBp "São Jorge" "" == 3000
#guard rateBp "Faial" "" == 3000
#guard rateBp "Pico" "" == 3000
#guard rateBp "Santa Maria" "" == 4000
#guard rateBp "Graciosa" "" == 4000
#guard rateBp "Flores" "" == 4000
#guard rateBp "Corvo" "" == 4000
#guard rateBp "Lisboa" "" == 0

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard isEligibleSector2026 "tourism" == true
#guard isEligibleSector2026 "j" (some 250) == true
#guard isEligibleSector2026 "j" (some 200) == false
#guard isEligibleSector2026 "retail" == false

-- São Miguel €50,000 reinvested, €100,000 profit, €17,392 coleta -> €10,000 credit
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard computeCredit true false false "commercial" "São Miguel" "" "tourism" none true false 50000 100000 0 1 17392 == (50000, 10000)
-- Nordeste majoração (25%): €50,000 -> €12,500
#guard computeCredit true false false "commercial" "São Miguel" "Nordeste" "rd" none true false 50000 100000 0 1 17392 == (50000, 12500)
-- Corvo (40%) on €50,000 = €20,000 capped at coleta €17,392
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard computeCredit true false false "commercial" "Corvo" "" "ev_goods" none true false 50000 100000 0 1 17392 == (50000, 17392)
-- Profit cap: amount €80,000 but businessProfit €30,000 on Pico (30%) -> €9,000
#guard computeCredit true false false "agricultural" "Pico" "" "water_storage_200m3" (some 300) true false 80000 30000 0 1 17392 == (30000, 9000)
-- Art. 6.º(2) luxury asset excluded -> €0
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard computeCredit true false false "commercial" "Pico" "" "tourism" none true true 50000 100000 0 1 17392 == (0, 0)
-- Art. 6.º(5) carryforward valid at 3 years, expired at 4 years
#guard computeCredit true false false "commercial" "São Miguel" "" "tourism" none true false 0 100000 4000 3 17392 == (0, 4000)
#guard computeCredit true false false "commercial" "São Miguel" "" "tourism" none true false 0 100000 4000 4 17392 == (0, 0)
-- Professional services (CIRS art. 3.º(1)(b)) excluded -> €0
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard computeCredit true false false "professional" "São Miguel" "" "tourism" none true false 50000 100000 0 1 17392 == (0, 0)
-- Drafting fault (`strictCitation = true`): literal CIRS arts. 4.º/5.º excludes Category B -> €0
#guard computeCredit true false true "commercial" "São Miguel" "" "tourism" none true false 50000 100000 0 1 17392 == (0, 0)
-- Mainland resident excluded -> €0
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard computeCredit false false false "commercial" "São Miguel" "" "tourism" none true false 50000 100000 0 1 24846 == (0, 0)
-- Art. 4.º(2)(b) non-resident Azores-sourced without external PE -> eligible
#guard computeCredit false true false "commercial" "Faial" "" "fishing_vessels" none true false 40000 100000 0 1 17392 == (40000, 12000)

end PtGlobal.Y2026.Req46AzoresReinvest
