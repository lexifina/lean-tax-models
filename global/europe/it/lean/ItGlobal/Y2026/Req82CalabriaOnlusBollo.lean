import ItGlobal.Other
import TaxKernel.Global2
import TaxKernel.Keys

/-!
# Italy 2026: Regione Calabria — Tassa automobilistica regionale (bollo auto) and ONLUS exemption
(L.R. Calabria 7 agosto 2002, n. 30, artt. 2 e 2-bis; OECD 5200 `useOfGoods`)

Sub-national jurisdiction: Regione Calabria (`IT-78`, regional level `.state`).
Tax year in force: 2026 only (`g.year == 2026`).

## Statutory note on tax classification
L.R. Calabria 30/2002 art. 2-bis governs *tassa automobilistica regionale* (regional motor vehicle tax /
bollo auto, OECD 5200), NOT IRAP. The official legislative catalogue of Consiglio Regionale della Calabria
(`DATAAGGIORNAMENTO="2026-10-12"`) contains no Calabria regional IRAP exemption for ONLUS and no post-2010
amendment to L.R. 30/2002 artt. 2 or 2-bis.

## Official Primary Sources (fetched and verified; SHA-256 hashes recorded)
1. **L.R. Calabria 7 agosto 2002, n. 30** (*Provvedimenti tributari in materia addizionale all'IRPEF e di
   tasse automobilistiche*, testo vigente coordinato con LL.RR. 1/2006, 9/2007, 26/2010, 34/2010;
   catalogue updated `2026-10-12`):
   `https://www.consiglioregionale.calabria.it/bdf/api/BDF?numero=30&anno=2002&tipo=TXT`
   SHA-256: `0bd7bf413e037760d7d8c7b75f54876f33560e9a96d11be17b3deec52a6d49c7`
   - Art. 2, c. 1 (mod. L.R. 1/2006 art. 18 c. 1):
     «Gli importi della tassa automobilistica regionale e della sopratassa annuale regionale, di cui al capo I
     e del titolo III del decreto legislativo 30 dicembre 1992, n. 504, e successive modificazioni, sono aumentati
     del 10 per cento.»
   - Art. 2-bis (inserito da L.R. 26/2010 art. 1 c. 1; c. 1 sostituito da L.R. 34/2010 art. 24 c. 1):
     - c. 1: «Sono esentati dal pagamento della tassa automobilistica regionale le ONLUS che possiedono i
       requisiti di cui all'articolo 10 del D.lgs 4 dicembre 1997, n. 460.»
     - c. 2: «L'esenzione è concessa con decreto del dirigente della struttura tributaria regionale previa
       istanza di ammissione al beneficio.»
     - c. 3: «L'istanza è prodotta alla struttura tributaria regionale con i seguenti allegati: a) la carta di
       circolazione del veicolo; b) il certificato di proprietà; c) l'attestazione di iscrizione all'albo
       indicato nel comma 1.»
     - c. 4: «L'istanza è prodotta secondo modalità determinate con decreto del dirigente generale del
       Dipartimento che sovraintende alla struttura tributaria.»
     - c. 5: «Il beneficio della esenzione è concesso limitatamente ad un singolo veicolo, utilizzato
       esclusivamente per l'attività propria di servizio, di cilindrata non superiore ai 1.200 centimetri cubi
       se alimentato a benzina o a gasolio, ovvero non superiore ai 1.400 centimetri cubi se alimentato ancorché
       non esclusivamente tramite combustibile gassoso ovvero dotato ancorché non esclusivamente di motore
       elettrico.»
     - c. 6: «In deroga al comma 5, il beneficio della esenzione è concesso indipendentemente dal numero e dalla
       cilindrata nel caso di veicoli che, dalla carta di circolazione, risultino adibiti esclusivamente a
       trasporto di natura sanitaria.»
   - Art. 2-ter: «Agli oneri derivanti dalle minori entrate conseguenti l'attuazione dell'articolo 2 bis,
     quantificati in euro 26.000,00 si tiene conto in sede di predisposizione ed approvazione del bilancio 2011.»
2. **L.R. Calabria 29 ottobre 2010, n. 26** (`?numero=26&anno=2010&tipo=TXT`, SHA-256
   `2c4f698f1930b2638ff10b9a2857de2aa2f71f7255e17ac95698b8870135630f`) and **L.R. Calabria 29 dicembre 2010,
   n. 34, art. 24 c. 1** (`?numero=34&anno=2010&tipo=TXT`, SHA-256
   `b5ff6fe69def2ad509b022beca5c9775ae895630093f30f02ce6ea8bbe03918d`): L.R. 26/2010 c. 1 referenced the
   regional register of L.R. 23/2003 art. 26 (abrogated by L.R. 24/2008 art. 15 c. 1, SHA-256
   `d75ceccf5b14df1684077bd6376eadb4cec39b34f7eab315b71dd354d7d47ddd`); L.R. 34/2010 art. 24 c. 1 replaced c. 1
   with D.Lgs. 460/1997 art. 10 without amending c. 3(c).
3. **D.Lgs. 504/1992 art. 24** (Normattiva `vig=2026-07-01`, SHA-256
   `4a70ae782fc37330ebb072d84a6fa0f9265f32da7b23143617f9454ec57632ec`): regional tariff range 90%–110%.
4. **L. 296/2006 art. 1 c. 321** (Normattiva `vig=2026-07-01`, SHA-256
   `92f7508f9c60bca2b7ff59c3a192f44cd2180376be048380738d7d0c74fde562`): national Tabella 2 rates; regional
   percentage increases enacted before L. 296/2006 (including Calabria's +10% in L.R. 30/2002 art. 2 c. 1,
   amended L.R. 1/2006 art. 18 c. 1) are recalculated on Tabella 2.
   Resulting +10% tariff (verified against held official +10% tariffario
   `global/europe/it/law/lazio_tariffario2025_g16786_ocr.txt`, SHA-256
   `9e38b65994baf0d5ec6fccfabd91348ec7d4f0c9f274c9668b26a69ca4de9289`):
   Euro 0: 3.30/4.95; Euro 1: 3.19/4.79; Euro 2: 3.08/4.62; Euro 3: 2.97/4.46; Euro 4/5/6: 2.84/4.26 EUR/kW
   (<=100 / >100 kW); alternative fuel: 2.84 EUR/kW; minimum 21.02 EUR (whole-EUR floor: 21 EUR).
5. **D.Lgs. 117/2017 artt. 102 c. 2(a), 104 c. 2** (Normattiva `vig=2026-07-01`, SHA-256
   `59a8e4313cde76553d0ce1750ef6bf67d1f7183e9d7052acb32974dd7cf2fb5f` and
   `2a9e7fcaf00023c7e13688b29c7aa16c9de3411670a7926e462b1e38c08e8f58`): repeals D.Lgs. 460/1997 artt. 10–29
   from 1 January 2026 (following European Commission authorisation in March 2025).
6. **L. 449/1997 art. 17 c. 5(a)–(b)** (Normattiva `vig=2026-07-01`, SHA-256
   `1b8df4a871f57bbf9ac4205688dd3e5a186068a810873a4e32588726420f694f`), **L. 342/2000 art. 63 c. 1**
   (SHA-256 `fb2859571abe9cec2bbc70aedd54efbbdff36fce2435f9cb8735fe0878f43c9e`), and **D.P.R. 39/1953 art. 20**
   (held official 2026 copy `owners/IT/sources/electric_code_art20_2026.html`, SHA-256
   `ce5fd55955cb0e993a13fcc405a4d370fb314f0f93fdf322769d3bae9f9ef1fc`).

## Provision Conditions Checklist
1. Tax year 2026: **modelled** (`g.year == 2026`).
2. Calabria tax region (`vehicle.region` in `Calabria`, `IT-78`, `IT78`, `Regione Calabria`): **modelled**
   (strictly disjoint from `ItGlobal.Other.representedBolloRegion`, which handles empty/Lazio regions).
3. ONLUS status meeting D.Lgs. 460/1997 art. 10 (art. 2-bis c. 1): **input flag** (`calBolloOnlus` / `isOnlus`,
   default `false`).
4. 2026 statutory repeal of D.Lgs. 460/1997 art. 10 by D.Lgs. 117/2017 artt. 102 c. 2(a), 104 c. 2:
   **input flag** (`calBolloEtsTransitionDenied`, default `false`).
5. Prior application and regional directorate decree (art. 2-bis c. 2): **input flag** (`calBolloDecreeGranted`,
   default `true`).
6. Attachment of certificate of registration in the deleted c. 1 regional register (art. 2-bis c. 3(c),
   unamended by L.R. 34/2010 art. 24 c. 1): **input flag** (`calBolloStrictRegisterProof`, default `false`;
   when `true`, literal impossibility denies exemption and ordinary Calabria bollo applies).
7. Vehicle registration certificate & ownership certificate (art. 2-bis c. 3(a)–(b)): **not modelled**
   (assumed provided when `calBolloDecreeGranted` is `true`).
8. Exclusive own-service use (art. 2-bis c. 5): **input flag** (`calBolloExclusiveService`, default `true`).
9. Displacement ceiling (art. 2-bis c. 5: <= 1,200 cc petrol/diesel; <= 1,400 cc gaseous/electric/hybrid):
   **modelled** via `vehicle.engineCcm` and `vehicle.fuel`.
10. Single-vehicle cap (art. 2-bis c. 5): **modelled** across `vehicleRecords g` in order (first qualifying
    otherwise-taxable non-sanitary Calabria vehicle receives the exemption; subsequent non-sanitary vehicles
    pay ordinary Calabria bollo).
11. Sanitary-transport derogation (art. 2-bis c. 6: exempt regardless of vehicle count or displacement,
    without consuming the c. 5 single-vehicle slot): **input flag** (`calBolloSanitaryTransport`, default `false`).
12. Implementing procedure decree (art. 2-bis c. 4) and FY2011 EUR 26,000 budget estimate (art. 2-ter):
    **not modelled**.
13. Non-car ordinary Calabria vehicle tariffs (motorcycles, commercial vehicles, buses) and professional-use
    exclusion on 30-year historic exemption (L. 342/2000 art. 63 c. 1): **not modelled** (noted in `unsupported`).

## New Optional Input Keys (checked on vehicle JSON, then `company` JSON, then top-level JSON)
* `calBolloOnlus` (Bool, alias `isOnlus`, default `false`): ONLUS qualifying under D.Lgs. 460/1997 art. 10.
* `calBolloEtsTransitionDenied` (Bool, default `false`): whether the 1 Jan 2026 D.Lgs. 117/2017 art. 102 c. 2(a)
  repeal of D.Lgs. 460/1997 art. 10 disqualifies the entity under c. 1.
* `calBolloDecreeGranted` (Bool, default `true`): art. 2-bis c. 2 prior application and regional decree.
* `calBolloStrictRegisterProof` (Bool, default `false`): literal enforcement of art. 2-bis c. 3(c) requiring
  certificate of registration in the register deleted from c. 1 by L.R. 34/2010 art. 24 c. 1.
* `calBolloExclusiveService` (Bool, default `true`): art. 2-bis c. 5 exclusive own-service use.
* `calBolloSanitaryTransport` (Bool, default `false`): art. 2-bis c. 6 exclusive sanitary-transport use
  per registration certificate (derogates from c. 5 count and displacement limits).
-/

namespace ItGlobal.Y2026.Req82CalabriaOnlusBollo
open TaxKernel TaxKernel.Global Lean

def calBolloName : String := "Tassa automobilistica regionale — Calabria (bollo)"

/-- True when `r` explicitly names Regione Calabria (`IT-78`). Never matches empty string, so
`ItGlobal.Other.representedBolloRegion` (Lazio/default) remains completely disjoint. -/
def isCalabriaRegion (r : String) : Bool :=
  ["calabria", "it-78", "it78", "regione calabria"].contains r.trimAscii.toString.toLower

/-- Look up the first matching Boolean key across vehicle, company, and top-level JSON objects. -/
def optBoolCascade (vJson cJson gJson : Json) (keys : List String) (default : Bool) : Bool :=
  let lookup (j : Json) : Option Bool :=
    keys.findSome? (fun k => optBoolField j k)
  match lookup vJson with
  | some b => b
  | none =>
    match lookup cJson with
    | some b => b
    | none =>
      match lookup gJson with
      | some b => b
      | none => default

/-- Company JSON sub-object (or null when absent). -/
def companyJson (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name

/-- Calabria +10% autovetture row helper (L.R. Calabria 30/2002 art. 2 c. 1 on L. 296/2006 art. 1 c. 321 Tabella 2). -/
def calRow (lo hi a b : Int) (st : String) : VehicleTax :=
  { name := calBolloName, kinds := ["car"], fuels := [.petrol, .diesel, .hybrid, .pluginHybrid],
    «when» := [(.euroClass, lo, hi)], parts := [(.engineKw, ItGlobal.Other.p11itKw a b)],
    minAmount := 21, level := .state, statute := st }

/-- Calabria electric car quarter-rate after the 5-year national exemption (L. 449/1997 art. 17 c. 5(b);
L.R. Calabria 30/2002 art. 2 c. 1 +10%: 2.84 / 4 = 0.71 EUR/kW, min 21.02 EUR reported in whole EUR). -/
def calElectricQuarter : VehicleTax :=
  { name := calBolloName, kinds := ["car"], fuels := [.electric],
    «when» := [(.age, 5, VehicleTax.noBound)],
    parts := [(.engineKw, QtyTable.perUnit 71 100)], minAmount := 21, level := .state,
    statute := "L. 449/1997 art. 17 c. 5(b), D.P.R. 39/1953 art. 20; L.R. Calabria 30/2002 art. 2 c. 1 (+10% su Tabella 2 L. 296/2006 art. 1 c. 321): autovettura elettrica oltre il quinquennio, un quarto di 2,84 EUR/kW, minimo 21,02 EUR (intero)" }

/-- Calabria 2026 ordinary regional motor vehicle tariff schedule (+10% over L. 296/2006 Tabella 2). -/
def calVehTaxes : List VehicleTax :=
  [{ name := calBolloName, kinds := ["car"], «when» := [(.age, 29, VehicleTax.noBound)], level := .state,
     statute := "L. 342/2000 art. 63 c. 1; L.R. Calabria 30/2002 art. 2: esenzione dal trentesimo anno dalla costruzione" },
   { name := calBolloName, kinds := ["car"], fuels := [.electric], «when» := [(.age, -1, 4)], level := .state,
     statute := "D.P.R. 39/1953 art. 20; L.R. Calabria 30/2002 art. 2: autoveicoli nuovi a motore elettrico esenti per cinque anni" },
   calElectricQuarter,
   { name := calBolloName, kinds := ["car"], fuels := [.electric, .lpg, .cng, .hydrogen],
     parts := [(.engineKw, QtyTable.perUnit 284 100)], minAmount := 21, level := .state,
     statute := "L. 296/2006 art. 1 c. 321 Tabella 2; L.R. Calabria 30/2002 art. 2 c. 1 (+10%): alimentazione elettrica, GPL, metano o idrogeno, 2,84 EUR/kW" },
   calRow (-1) 0 330 495 "L.R. Calabria 30/2002 art. 2 c. 1 (+10% su Tabella 2 L. 296/2006 art. 1 c. 321): Euro 0, 3,30 EUR/kW fino a 100 kW, 4,95 EUR/kW oltre",
   calRow 0 1 319 479 "L.R. Calabria 30/2002 art. 2 c. 1 (+10% su Tabella 2 L. 296/2006 art. 1 c. 321): Euro 1, 3,19 EUR/kW fino a 100 kW, 4,79 EUR/kW oltre",
   calRow 1 2 308 462 "L.R. Calabria 30/2002 art. 2 c. 1 (+10% su Tabella 2 L. 296/2006 art. 1 c. 321): Euro 2, 3,08 EUR/kW fino a 100 kW, 4,62 EUR/kW oltre",
   calRow 2 3 297 446 "L.R. Calabria 30/2002 art. 2 c. 1 (+10% su Tabella 2 L. 296/2006 art. 1 c. 321): Euro 3, 2,97 EUR/kW fino a 100 kW, 4,46 EUR/kW oltre",
   calRow 3 VehicleTax.noBound 284 426 "L.R. Calabria 30/2002 art. 2 c. 1 (+10% su Tabella 2 L. 296/2006 art. 1 c. 321): Euro 4, 5, 6, 2,84 EUR/kW fino a 100 kW, 4,26 EUR/kW oltre"]

/-- L.R. Calabria 30/2002 art. 2-bis c. 5 displacement ceiling:
- <= 1,200 cc if petrol or diesel (`0 < engineCcm ≤ 1200`);
- <= 1,400 cc if gaseous (LPG/CNG/hydrogen) or electric/hybrid (`engineCcm ≤ 1400` for pure electric;
  `0 < engineCcm ≤ 1400` for gaseous/hybrid). -/
def meetsDisplacementLimit (v : Vehicle) : Bool :=
  match v.fuel with
  | .petrol | .diesel => 0 < v.engineCcm && v.engineCcm ≤ 1200
  | .electric => v.engineCcm ≤ 1400
  | .lpg | .cng | .hybrid | .pluginHybrid | .hydrogen => 0 < v.engineCcm && v.engineCcm ≤ 1400
  | .other | .unknown => false

/-- True when a Calabria exclusive-gas vehicle has a fractional annual period (grade C incomplete). -/
def calGasPeriodIncomplete (g : CanonGlobal) (v : Vehicle) (j : Json) : Bool :=
  isCalabriaRegion v.region && ItGlobal.Other.exclusiveGasEligible v j &&
    0 < v.months && v.months < 12 &&
    ((calVehTaxes.filter (·.computesIn g v)).take 1).any (fun t => !t.parts.isEmpty)

/-- Ordinary Calabria regional bollo charge for a single vehicle `v` (empty if incomplete or unmatched). -/
def ordinaryCalabriaCharge (g : CanonGlobal) (v : Vehicle) (j : Json) (k : Nat) : Option (Charge × Int) :=
  if ItGlobal.Other.electricExpiryYear g v || calGasPeriodIncomplete g v j then none
  else
    match calVehTaxes.find? (·.computesIn g v) with
    | none => none
    | some t =>
      let t :=
        if ItGlobal.Other.exclusiveGasEligible v j && v.months == 12 && !t.parts.isEmpty then
          { t with
            parts := [(.engineKw, QtyTable.perUnit 71 100)],
            statute := "L. 449/1997 art. 17 c. 5(a); L.R. Calabria 30/2002 art. 2 c. 1 (+10% su Tabella 2 L. 296/2006 art. 1 c. 321): omologazione esclusiva GPL/metano conforme direttive UE, un quarto di 2,84 EUR/kW, minimo 21,02 EUR (intero)" }
        else t
      let ch := t.toChargeIn g v k
      some (ch, ch.gross - ch.credit)

/-- Build the zero-EUR exemption charge for L.R. Calabria 30/2002 art. 2-bis. -/
def exemptCharge (v : Vehicle) (k : Nat) (statute : String) : Charge :=
  charge .useOfGoods calBolloName v.engineKw (fun _ => 0) (fun _ => 0)
    (event := s!"vehicle {k + 1} ({v.source})") (level := .state) (statute := statute)

/-- Compute all Calabria 2026 regional bollo charges across `vehicleRecords g`, enforcing the art. 2-bis c. 5
single-vehicle cap and c. 6 sanitary-transport derogation. -/
def charges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let cj := companyJson g
  let step (acc : Bool × List Charge) (item : (Vehicle × Json × String) × Nat) : Bool × List Charge :=
    let ((v, j, _), k) := item
    let (usedSlot, out) := acc
    if !isCalabriaRegion v.region then (usedSlot, out) else
    let isOnlus := optBoolCascade j cj g.raw ["calBolloOnlus", "isOnlus"] false
    let etsDenied := optBoolCascade j cj g.raw ["calBolloEtsTransitionDenied"] false
    let decreeGranted := optBoolCascade j cj g.raw ["calBolloDecreeGranted"] true
    let strictReg := optBoolCascade j cj g.raw ["calBolloStrictRegisterProof"] false
    let exclusiveSvc := optBoolCascade j cj g.raw ["calBolloExclusiveService"] true
    let sanitary := optBoolCascade j cj g.raw ["calBolloSanitaryTransport"] false
    let entityEligible := isOnlus && !etsDenied && decreeGranted && !strictReg
    if entityEligible && sanitary then
      let st := "L.R. Calabria 30/2002 art. 2-bis cc. 1, 2, 6 (L.R. 26/2010 art. 1 c. 1; L.R. 34/2010 art. 24 c. 1): esenzione tassa automobilistica regionale ONLUS per veicoli adibiti esclusivamente a trasporto sanitario, senza limiti di numero o cilindrata"
      (usedSlot, out ++ [exemptCharge v k st])
    else
      match ordinaryCalabriaCharge g v j k with
      | none => (usedSlot, out)
      | some (ordCh, ordAmt) =>
        if ordAmt == 0 then
          -- Already exempt under national rule (30-year historic or 5-year electric): does not consume c. 5 slot.
          (usedSlot, out ++ [ordCh])
        else if entityEligible && exclusiveSvc && !usedSlot && meetsDisplacementLimit v then
          let st := "L.R. Calabria 30/2002 art. 2-bis cc. 1, 2, 5 (L.R. 26/2010 art. 1 c. 1; L.R. 34/2010 art. 24 c. 1): esenzione tassa automobilistica regionale ONLUS, singolo veicolo ad uso esclusivo di servizio entro limite di cilindrata (1.200 cc benzina/gasolio; 1.400 cc gas/elettrico)"
          (true, out ++ [exemptCharge v k st])
        else
          let suffix :=
            if isOnlus && strictReg then
              "; esenzione art. 2-bis negata in applicazione letterale del c. 3 lett. c) (albo regionale soppresso da L.R. 24/2008 art. 15 c. 1 e rimosso dal c. 1 da L.R. 34/2010 art. 24 c. 1)"
            else if isOnlus && etsDenied then
              "; esenzione art. 2-bis negata per abrogazione D.Lgs. 460/1997 art. 10 dal 1.1.2026 (D.Lgs. 117/2017 artt. 102 c. 2 lett. a), 104 c. 2)"
            else ""
          let ch := if suffix.isEmpty then ordCh else { ordCh with statute := ordCh.statute ++ suffix }
          (usedSlot, out ++ [ch])
  ((vehicleRecords g).zipIdx.foldl step (false, [])).2

def family : Family :=
  { name := "5200 Tassa automobilistica regionale — Calabria (L.R. 30/2002 artt. 2, 2-bis)",
    covers := [.useOfGoods],
    run := fun _ g _ => charges g }

def unsupported (g : CanonGlobal) : List String :=
  if g.year != 2026 then [] else
  let calRecs := (vehicleRecords g).filter (fun (v, _, _) => isCalabriaRegion v.region)
  if calRecs.isEmpty then [] else
  let cj := companyJson g
  let anyOnlus := calRecs.any (fun (_, j, _) => optBoolCascade j cj g.raw ["calBolloOnlus", "isOnlus"] false)
  let anyElecExp := calRecs.any (fun (v, _, _) => ItGlobal.Other.electricExpiryYear g v)
  let anyGasFrac := calRecs.any (fun (v, j, _) => calGasPeriodIncomplete g v j)
  let anyUnmatched := calRecs.any (fun (v, j, _) =>
    let sanitary := optBoolCascade j cj g.raw ["calBolloSanitaryTransport"] false
    let isOnlus := optBoolCascade j cj g.raw ["calBolloOnlus", "isOnlus"] false
    let etsDenied := optBoolCascade j cj g.raw ["calBolloEtsTransitionDenied"] false
    let decreeGranted := optBoolCascade j cj g.raw ["calBolloDecreeGranted"] true
    let strictReg := optBoolCascade j cj g.raw ["calBolloStrictRegisterProof"] false
    !(isOnlus && !etsDenied && decreeGranted && !strictReg && sanitary) &&
      !ItGlobal.Other.electricExpiryYear g v && !calGasPeriodIncomplete g v j &&
      !(calVehTaxes.any (·.computesIn g v)))
  ["5200 bollo Calabria 2026 (L.R. 30/2002 artt. 2, 2-bis): Calabria +10% autovetture schedule and ONLUS exemption computed by standalone 2026 family (whole-EUR floor; art. 2-bis c. 4 implementing procedure decree and art. 2-ter FY2011 EUR 26,000 budget estimate not modelled; L. 342/2000 art. 63 c. 1 professional-use exclusion on 30-year historic exemption not modelled)"]
  ++ (if anyOnlus then
    ["5200 bollo Calabria 2026 ONLUS (L.R. 30/2002 art. 2-bis): art. 2-bis c. 3(c) still references the regional register deleted from c. 1 by L.R. 34/2010 art. 24 c. 1 (set calBolloStrictRegisterProof: true for literal denial); D.Lgs. 117/2017 artt. 102 c. 2(a) and 104 c. 2 repeal D.Lgs. 460/1997 art. 10 from 1.1.2026 (set calBolloEtsTransitionDenied: true if disqualifying)"]
    else [])
  ++ (if anyElecExp then
    ["5200 bollo Calabria 2026 electric vehicle: five-year exemption (D.P.R. 39/1953 art. 20) expires in 2026; registration year alone does not establish the first taxable period (no regional amount computed)"]
    else [])
  ++ (if anyGasFrac then
    ["5200 bollo Calabria 2026 exclusive-gas vehicle: fractional annual period not computed (L. 449/1997 art. 17 c. 5(a) annual quarter-rate)"]
    else [])
  ++ (if anyUnmatched then
    ["5200 bollo Calabria 2026: a Calabria vehicle lacks an attribute or belongs to a non-car class outside the modelled autovetture schedule"]
    else [])

/-! ## Statutory boundary guards (2026) -/

private def mkCanon (jsonStr : String) : CanonGlobal :=
  match Lean.Json.parse jsonStr with
  | .ok j => (parseGlobal j).toOption.getD default
  | .error _ => default

private def sumCal (jsonStr : String) : Int :=
  (charges (mkCanon jsonStr)).foldl (fun acc c => acc + (c.gross - c.credit)) 0

-- 1. 75 kW, Euro 6, petrol, 1199 cc, Calabria ONLUS (substantive c. 1): exempt = 0 EUR
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sumCal "{\"schema\":\"global/2.0\",\"id\":\"t1\",\"country\":\"IT\",\"year\":2026,\"entity\":\"company\",\"company\":{\"id\":\"t1\",\"country\":\"IT\",\"year\":2026,\"revenue\":200000,\"profit\":30000,\"calBolloOnlus\":true,\"vehicles\":[{\"kind\":\"car\",\"fuel\":\"petrol\",\"engineKw\":75,\"engineCcm\":1199,\"euroClass\":6,\"firstRegYear\":2022,\"region\":\"Calabria\"}]}}" == 0

-- 2. Same 75 kW 1199 cc car with literal c. 3(c) deleted-register enforcement: 75 * 2.84 = 213 EUR
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sumCal "{\"schema\":\"global/2.0\",\"id\":\"t2\",\"country\":\"IT\",\"year\":2026,\"entity\":\"company\",\"company\":{\"id\":\"t2\",\"country\":\"IT\",\"year\":2026,\"revenue\":200000,\"profit\":30000,\"calBolloOnlus\":true,\"calBolloStrictRegisterProof\":true,\"vehicles\":[{\"kind\":\"car\",\"fuel\":\"petrol\",\"engineKw\":75,\"engineCcm\":1199,\"euroClass\":6,\"firstRegYear\":2022,\"region\":\"Calabria\"}]}}" == 213

-- 3. Petrol 1200 cc (exact boundary) = 0 EUR; petrol 1201 cc (above c. 5 limit) = 213 EUR
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sumCal "{\"schema\":\"global/2.0\",\"id\":\"t3a\",\"country\":\"IT\",\"year\":2026,\"entity\":\"company\",\"company\":{\"id\":\"t3a\",\"country\":\"IT\",\"year\":2026,\"calBolloOnlus\":true,\"vehicles\":[{\"kind\":\"car\",\"fuel\":\"petrol\",\"engineKw\":75,\"engineCcm\":1200,\"euroClass\":6,\"firstRegYear\":2022,\"region\":\"Calabria\"}]}}" == 0
#guard sumCal "{\"schema\":\"global/2.0\",\"id\":\"t3b\",\"country\":\"IT\",\"year\":2026,\"entity\":\"company\",\"company\":{\"id\":\"t3b\",\"country\":\"IT\",\"year\":2026,\"calBolloOnlus\":true,\"vehicles\":[{\"kind\":\"car\",\"fuel\":\"petrol\",\"engineKw\":75,\"engineCcm\":1201,\"euroClass\":6,\"firstRegYear\":2022,\"region\":\"Calabria\"}]}}" == 213

-- 4. LPG 1400 cc (exact c. 5 boundary) = 0 EUR; LPG 1401 cc = 213 EUR (75 * 2.84)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sumCal "{\"schema\":\"global/2.0\",\"id\":\"t4a\",\"country\":\"IT\",\"year\":2026,\"entity\":\"company\",\"company\":{\"id\":\"t4a\",\"country\":\"IT\",\"year\":2026,\"calBolloOnlus\":true,\"vehicles\":[{\"kind\":\"car\",\"fuel\":\"lpg\",\"engineKw\":75,\"engineCcm\":1400,\"euroClass\":6,\"firstRegYear\":2022,\"region\":\"Calabria\"}]}}" == 0
#guard sumCal "{\"schema\":\"global/2.0\",\"id\":\"t4b\",\"country\":\"IT\",\"year\":2026,\"entity\":\"company\",\"company\":{\"id\":\"t4b\",\"country\":\"IT\",\"year\":2026,\"calBolloOnlus\":true,\"vehicles\":[{\"kind\":\"car\",\"fuel\":\"lpg\",\"engineKw\":75,\"engineCcm\":1401,\"euroClass\":6,\"firstRegYear\":2022,\"region\":\"Calabria\"}]}}" == 213

-- 5. Single-vehicle cap (c. 5): two 75 kW 1199 cc petrol cars -> 1st exempt (0), 2nd taxed (213) = 213 EUR total
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sumCal "{\"schema\":\"global/2.0\",\"id\":\"t5\",\"country\":\"IT\",\"year\":2026,\"entity\":\"company\",\"company\":{\"id\":\"t5\",\"country\":\"IT\",\"year\":2026,\"calBolloOnlus\":true,\"vehicles\":[{\"kind\":\"car\",\"fuel\":\"petrol\",\"engineKw\":75,\"engineCcm\":1199,\"euroClass\":6,\"firstRegYear\":2022,\"region\":\"Calabria\"},{\"kind\":\"car\",\"fuel\":\"petrol\",\"engineKw\":75,\"engineCcm\":1199,\"euroClass\":6,\"firstRegYear\":2022,\"region\":\"Calabria\"}]}}" == 213

-- 6. Sanitary-transport derogation (c. 6): 2000 cc sanitary vehicle + 1199 cc service car -> BOTH exempt = 0 EUR
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sumCal "{\"schema\":\"global/2.0\",\"id\":\"t6\",\"country\":\"IT\",\"year\":2026,\"entity\":\"company\",\"company\":{\"id\":\"t6\",\"country\":\"IT\",\"year\":2026,\"calBolloOnlus\":true,\"vehicles\":[{\"kind\":\"car\",\"fuel\":\"diesel\",\"engineKw\":110,\"engineCcm\":2000,\"euroClass\":6,\"firstRegYear\":2022,\"region\":\"Calabria\",\"calBolloSanitaryTransport\":true},{\"kind\":\"car\",\"fuel\":\"petrol\",\"engineKw\":75,\"engineCcm\":1199,\"euroClass\":6,\"firstRegYear\":2022,\"region\":\"Calabria\"}]}}" == 0

-- 7. 2026 D.Lgs. 117/2017 ETS repeal denial: 213 EUR; non-ONLUS Calabria company: 213 EUR; Lazio vehicle: 0 (untouched)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sumCal "{\"schema\":\"global/2.0\",\"id\":\"t7a\",\"country\":\"IT\",\"year\":2026,\"entity\":\"company\",\"company\":{\"id\":\"t7a\",\"country\":\"IT\",\"year\":2026,\"calBolloOnlus\":true,\"calBolloEtsTransitionDenied\":true,\"vehicles\":[{\"kind\":\"car\",\"fuel\":\"petrol\",\"engineKw\":75,\"engineCcm\":1199,\"euroClass\":6,\"firstRegYear\":2022,\"region\":\"Calabria\"}]}}" == 213
#guard sumCal "{\"schema\":\"global/2.0\",\"id\":\"t7b\",\"country\":\"IT\",\"year\":2026,\"entity\":\"company\",\"company\":{\"id\":\"t7b\",\"country\":\"IT\",\"year\":2026,\"vehicles\":[{\"kind\":\"car\",\"fuel\":\"petrol\",\"engineKw\":75,\"engineCcm\":1199,\"euroClass\":6,\"firstRegYear\":2022,\"region\":\"Calabria\"}]}}" == 213
#guard sumCal "{\"schema\":\"global/2.0\",\"id\":\"t7c\",\"country\":\"IT\",\"year\":2026,\"entity\":\"company\",\"company\":{\"id\":\"t7c\",\"country\":\"IT\",\"year\":2026,\"calBolloOnlus\":true,\"vehicles\":[{\"kind\":\"car\",\"fuel\":\"petrol\",\"engineKw\":75,\"engineCcm\":1199,\"euroClass\":6,\"firstRegYear\":2022,\"region\":\"Lazio\"}]}}" == 0

end ItGlobal.Y2026.Req82CalabriaOnlusBollo
