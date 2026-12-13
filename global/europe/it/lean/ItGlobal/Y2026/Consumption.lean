import ItGlobal.Consumption

/-!
# Italy 2026: 5111 IVA, 5121 accise

Sources: `y2026/research/it.json` (italy-law, L. 30 dicembre 2025 n. 199, legge di bilancio 2026, testo vigente,
commit c3e649d92c7a, read in full by keyword).
* **Accise sui carburanti** (D.Lgs. 504/1995 All. I as redetermined by L. 199/2025): benzina and gasolio usato come
  carburante both 672,90 EUR / 1 000 l from 1 January 2026 (2025 from 15.5.2025: 713,40 and 632,40).
* **IVA** (DPR 633/1972 art. 16), **alcole etilico**: L. 199/2025 does
  not amend them (grade B, as the research).
* **Birra**: 2,98 EUR per hl and degree Plato from 1.1.2026 to 31.12.2027 (L. 234/2021 art. 1 c. 986 as amended by
  L. 199/2025; anchored, A1 law fix 2026-12-11; 2024-2025: 2,99).
* **Sigarette**: changed by L. 199/2025 (art. 39-octies c. 3 a) 32,00 EUR, c. 6 minimum 216 EUR / 1 000), but the
  research's minimum does not match the 2025 rule's minimum (90 EUR / 1 000): builder query, grade C for 2026.
-/

namespace ItGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global ItGlobal.Consumption

-- Y2026: L. 199/2025 (legge di bilancio 2026): benzina 672,90 EUR / 1 000 l from 1.1.2026
def petrol : ExciseRule := { petrolFrom with perUnitNum := 67290, validFrom := none, statute := "D.Lgs. 504/1995 All. I as redetermined by L. 199/2025 (benzina 672,90 EUR / 1 000 l from 1.1.2026)" }
-- Y2026: L. 199/2025: gasolio usato come carburante 672,90 EUR / 1 000 l from 1.1.2026
def diesel : ExciseRule := { dieselFrom with perUnitNum := 67290, validFrom := none, statute := "D.Lgs. 504/1995 All. I as redetermined by L. 199/2025 (gasolio carburante 672,90 EUR / 1 000 l from 1.1.2026)" }
/-- L. 234/2021 art. 1 c. 986 as amended by L. 199/2025 (TUA All. I, birra): "e' rideterminata, ... dal 1° gennaio
2026 al 31 dicembre 2027, in euro 2,98 per ettolitro e per grado-Plato" (Normattiva, TUA testo vigente al 2026-12-01,
AGGIORNAMENTO (133); `law/tua504_akn20261201.txt`). In force 1.1.2026 (2024-2025: 2,99). -/
def beer26 : ExciseRule := { beer with perPlatoNum := 298, statute := "D.Lgs. 504/1995 All. I; L. 234/2021 art. 1 c. 986 as amended by L. 199/2025 (2,98 EUR per hl and degree Plato from 1.1.2026 to 31.12.2027)" }
/-- Current2026 TUA39-octies3(a): "per l’anno2026,in32euro per1.000sigarette";
AllI Tabacchi lavorati(c): "sigarette49,23per cento per l’anno2026".
Current2026 AnnexI read through public linked navigation26Nov2026; §39-octies6
overallminimum216 includes retailVAT, and §10 absoluteexcise minimum90 remains.
URLs, exact operative extracts and hashes: audit/PARITY_FIXES/LAW2026.jsonl. -/
def cigarettes26 : ExciseRule :=
  { cigarettes with
    perUnitNum := 3200
    adValoremBp := 4923
    statute := cigarettes.statute ++ "; 2026: c. 3 a) 32,00 EUR / 1 000 (L. 199/2025), c. 10 minimum 90 EUR unchanged" }
/-- ADM2026 datednationaltables: temporary motorfuel rates and explicit statutory
effective dates, page2. Original quotes/hashes are in Y26C/work/IT/official_fuel_periods.json.
Petrol represents ordinary petrol; diesel represents mineral motor gasoil. HVO/biodiesel,
commercial/agricultural refunds, regional measures and other special uses require facts.
Undated annual quantities retain kernel calendar-day apportionment and wholeEUR
component rounding; dated events select their effective period. -/
def fuel26 : List ExciseRule :=
 [
  { petrol with perUnitNum := 67290, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 1 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 3 19), statute := "ADM Aliquote nazionali2026 page2, Aliquote nazionali aggiornamento al 1 gennaio 2026: petrol 672,90EUR per mille litri; effective[2026-01-01,2026-03-19); sourceIT_DATED2026_ARCHIVE_22. TUAAnnexI / measures explicitly cited in authoritytable; normal motorfuel, reliefs separate." },
  { petrol with perUnitNum := 47290, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 3 19), validTo := some (TaxKernel.Global.CalDay.ymd 2026 5 2), statute := "ADM Aliquote nazionali2026 page2, Aliquote nazionali - Aggiornamento al 8 aprile 2026: petrol 472,90EUR per mille litri; effective[2026-03-19,2026-05-02); sourceIT_DATED2026_ARCHIVE_19. TUAAnnexI / measures explicitly cited in authoritytable; normal motorfuel, reliefs separate." },
  { petrol with perUnitNum := 62290, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 5 2), validTo := some (TaxKernel.Global.CalDay.ymd 2026 7 4), statute := "ADM Aliquote nazionali2026 page2, Aliquote nazionali - Aggiornamento 07 giugno 2026.pdf: petrol 622,90EUR per mille litri; effective[2026-05-02,2026-07-04); sourceIT_DATED2026_ARCHIVE_15. TUAAnnexI / measures explicitly cited in authoritytable; normal motorfuel, reliefs separate." },
  { petrol with perUnitNum := 67290, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 7 4), validTo := some (TaxKernel.Global.CalDay.ymd 2027 1 1), statute := "ADM Aliquote nazionali2026 page2, Aliquote nazionali - Aggiornamento al 04 luglio 2026: petrol 672,90EUR per mille litri; effective[2026-07-04,2027-01-01); sourceIT_DATED2026_ARCHIVE_14. TUAAnnexI / measures explicitly cited in authoritytable; normal motorfuel, reliefs separate." },
  { diesel with perUnitNum := 67290, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 1 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 3 19), statute := "ADM Aliquote nazionali2026 page2, Aliquote nazionali aggiornamento al 1 gennaio 2026: diesel 672,90EUR per mille litri; effective[2026-01-01,2026-03-19); sourceIT_DATED2026_ARCHIVE_22. TUAAnnexI / measures explicitly cited in authoritytable; normal motorfuel, reliefs separate." },
  { diesel with perUnitNum := 47290, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 3 19), validTo := some (TaxKernel.Global.CalDay.ymd 2026 5 23), statute := "ADM Aliquote nazionali2026 page2, Aliquote nazionali - Aggiornamento al 11 maggio 2026: diesel 472,90EUR per mille litri; effective[2026-03-19,2026-05-23); sourceIT_DATED2026_ARCHIVE_17. TUAAnnexI / measures explicitly cited in authoritytable; normal motorfuel, reliefs separate." },
  { diesel with perUnitNum := 57290, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 5 23), validTo := some (TaxKernel.Global.CalDay.ymd 2026 6 7), statute := "ADM Aliquote nazionali2026 page2, Aliquote nazionali - Aggiornamento al 23 maggio 2026: diesel 572,90EUR per mille litri; effective[2026-05-23,2026-06-07); sourceIT_DATED2026_ARCHIVE_16. TUAAnnexI / measures explicitly cited in authoritytable; normal motorfuel, reliefs separate." },
  { diesel with perUnitNum := 62290, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 6 7), validTo := some (TaxKernel.Global.CalDay.ymd 2026 7 4), statute := "ADM Aliquote nazionali2026 page2, Aliquote nazionali - Aggiornamento 07 giugno 2026.pdf: diesel 622,90EUR per mille litri; effective[2026-06-07,2026-07-04); sourceIT_DATED2026_ARCHIVE_15. TUAAnnexI / measures explicitly cited in authoritytable; normal motorfuel, reliefs separate." },
  { diesel with perUnitNum := 67290, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 7 4), validTo := some (TaxKernel.Global.CalDay.ymd 2026 7 28), statute := "ADM Aliquote nazionali2026 page2, Aliquote nazionali - Aggiornamento al 04 luglio 2026: diesel 672,90EUR per mille litri; effective[2026-07-04,2026-07-28); sourceIT_DATED2026_ARCHIVE_14. TUAAnnexI / measures explicitly cited in authoritytable; normal motorfuel, reliefs separate." },
  { diesel with perUnitNum := 53290, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 7 28), validTo := some (TaxKernel.Global.CalDay.ymd 2026 9 18), statute := "ADM Aliquote nazionali2026 page2, Aliquote nazionali - Aggiornamento al 11 settembre 2026: diesel 532,90EUR per mille litri; effective[2026-07-28,2026-09-18); sourceIT_DATED2026_ARCHIVE_7. TUAAnnexI / measures explicitly cited in authoritytable; normal motorfuel, reliefs separate." },
  { diesel with perUnitNum := 57290, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 9 18), validTo := some (TaxKernel.Global.CalDay.ymd 2026 9 26), statute := "ADM Aliquote nazionali2026 page2, Aliquote nazionali - Aggiornamento al 18 settembre 2026: diesel 572,90EUR per mille litri; effective[2026-09-18,2026-09-26); sourceIT_DATED2026_ARCHIVE_6. TUAAnnexI / measures explicitly cited in authoritytable; normal motorfuel, reliefs separate." },
  { diesel with perUnitNum := 62290, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 9 26), validTo := some (TaxKernel.Global.CalDay.ymd 2026 10 6), statute := "ADM Aliquote nazionali2026 page2, Aliquote nazionali - Aggiornamento al 26 settembre 2026.pdf: diesel 622,90EUR per mille litri; effective[2026-09-26,2026-10-06); sourceIT_DATED2026_ARCHIVE_5. TUAAnnexI / measures explicitly cited in authoritytable; normal motorfuel, reliefs separate." },
  { diesel with perUnitNum := 67290, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 10 6), validTo := some (TaxKernel.Global.CalDay.ymd 2026 10 28), statute := "ADM Aliquote nazionali2026 page2, Aliquote nazionali – Aggiornamento al 6 ottobre 2026.pdf: diesel 672,90EUR per mille litri; effective[2026-10-06,2026-10-28); sourceIT_DATED2026_ARCHIVE_4. TUAAnnexI / measures explicitly cited in authoritytable; normal motorfuel, reliefs separate." },
  { diesel with perUnitNum := 63290, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 10 28), validTo := some (TaxKernel.Global.CalDay.ymd 2026 11 8), statute := "ADM Aliquote nazionali2026 page2, Aliquote nazionali – Aggiornamento al 28 ottobre 2026: diesel 632,90EUR per mille litri; effective[2026-10-28,2026-11-08); sourceIT_DATED2026_ARCHIVE_3. TUAAnnexI / measures explicitly cited in authoritytable; normal motorfuel, reliefs separate." },
  { diesel with perUnitNum := 67290, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 11 8), validTo := some (TaxKernel.Global.CalDay.ymd 2026 11 10), statute := "ADM Aliquote nazionali2026 page2, Aliquote nazionali – Aggiornamento al 8 novembre 2026: diesel 672,90EUR per mille litri; effective[2026-11-08,2026-11-10); sourceIT_DATED2026_ARCHIVE_2. TUAAnnexI / measures explicitly cited in authoritytable; normal motorfuel, reliefs separate." },
  { diesel with perUnitNum := 63290, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 11 10), validTo := some (TaxKernel.Global.CalDay.ymd 2026 11 24), statute := "ADM Aliquote nazionali2026 page2, Aliquote nazionali – Aggiornamento al 10 novembre 2026: diesel 632,90EUR per mille litri; effective[2026-11-10,2026-11-24); sourceIT_DATED2026_ARCHIVE_1. TUAAnnexI / measures explicitly cited in authoritytable; normal motorfuel, reliefs separate." },
  { diesel with perUnitNum := 67290, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 11 24), validTo := some (TaxKernel.Global.CalDay.ymd 2027 1 1), statute := "ADM Aliquote nazionali2026 page2, 24November2026: diesel 672,90EUR per mille litri; effective[2026-11-24,2027-01-01); sourceIT_DATED2026_NATIONAL_1. TUAAnnexI / measures explicitly cited in authoritytable; normal motorfuel, reliefs separate." }]

def rules : List ExciseRule := fuel26 ++ [cigarettes26, beer26]

/-- TUA39-octies3,6-10 current2026 text: minimum216EUR/1000 includes retailVAT.
Specific32EUR/1000 appears in L199/2025 amendment note(133); AllI2026: "c) sigarette49,23 per cento per l’anno2026"; original2026 annex independently read26Nov2026.
https://www.normattiva.it/uri-res/N2Ls?urn:nir:stato:decreto.legislativo:1995-10-26;504~art39octies!vig=2026-11-22 -/
def cigaretteDue26 (s : Spend) : Int :=
  let q := pos s.quantity
  let p := pos s.amount
  let ordinary := q * 3200 * 122 + p * 4923 * 10000 * 122
  let overall := q * 21600 * 122 - p * 22 * 100000000
  let absolute := q * 9000 * 122
  divR .down (max ordinary (max overall absolute)) (122 * 100000000)

def cigaretteCharges26 (g : CanonGlobal) : List Charge :=
  ((consumptionX g).filter (fun (s, _) => s.good == .cigarettes)).map fun (s, _) =>
    charge .excise cigarettes26.name s.quantity id (fun _ => cigaretteDue26 s)
      (event := "cigarettes") (bearer := .consumer)
      (statute := "TUA39-octies3,6-10 current2026:32EURspecific/1000+49.23%retail;216EURoverallminimum/1000less22/122retailVAT;absolute90EUR/1000; https://www.normattiva.it/uri-res/N2Ls?urn:nir:stato:decreto.legislativo:1995-10-26;504~art39octies!vig=2026-11-22")

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cigaretteDue26 { good := .cigarettes, amount := 100, quantity := 1000000 } == 197
#guard cigaretteDue26 { good := .cigarettes, amount := 400, quantity := 1000000 } == 228

def vatStatute26 : String := vatStatute ++ "; 2026: not amended by L. 199/2025"

set_option linter.unusedVariables false in
def baseFamilies : List Family :=
  [{ name := "5111 IVA, 5121 accise", covers := [.vat, .excise, .excise],
     run := fun args g prev =>
       (if g.consumption.isEmpty then [] else [vat.basketCharge g.consumption vatStatute26])
       ++ (if g.entity == .company && !g.company.sales.isEmpty then [ItGlobal.Consumption.domesticBusinessVat g vatStatute26] else [])
       ++ excise.charges g.consumption
       ++ exciseRuleCharges (rules.filter (fun r => r.good != .cigarettes)) g ++ cigaretteCharges26 g }]

set_option linter.unusedVariables false in
def families : List Family :=
  baseFamilies ++
    [{ name := "5121 Carried heatingoil"
       covers := [.excise]
       run := fun _ g _ =>
         ItGlobal.Consumption.completeExciseCharges
           [{ ItGlobal.Consumption.heatingOil with
              statute := ItGlobal.Consumption.heatingOil.statute ++ "; 2026 rate confirmed: ADM Aliquote di imposta vigenti,1January/19March/24November2026 page2, Oli da gas o gasolio / Uso riscaldamento: €403,21391 per mille litri, DPCM15/01/1999. Ordinary nationally taxed heating gasoil; regional and special-use reliefs require separate facts. https://www.adm.gov.it/portale/aliquote-accisa-nazionali" }] g }]

def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (ItGlobal.Consumption.unsupported args g).filter (fun n => !(n.startsWith "fuel:"))
  ++ (if g.consumption.any (fun x => x.good == .petrol || x.good == .diesel) then
      ["2026 fuel: ordinary petrol/mineral motor diesel at ADM published effective-period rates; release date selects the interval. An undated annual quantity uses calendar-day apportionment with whole-EUR component rounding, which is a reporting convention. HVO/biodiesel, commercial/agricultural reimbursements, regional surcharges, tax suspension and other special uses require separate facts."] else [])


-- 1 000 l: 672,90 EUR both (2025 from 15.5.2025: 713,40 and 632,40)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard petrol.dutyOn { good := .petrol, amount := 1800, quantity := 1000000 } {} == 672
-- cigarettes, 1 000 at 400 EUR: 32,00 + 198,00 = 230 (2025: 227); at 100 EUR: 32 + 49,50 = 81 < 90 (c. 10 binds both years)
#guard cigarettes26.dutyOn { good := .cigarettes, amount := 400, quantity := 1000000 } {} == 228
#guard cigarettes.dutyOn { good := .cigarettes, amount := 400, quantity := 1000000 } {} == 227
#guard cigarettes26.dutyOn { good := .cigarettes, amount := 100, quantity := 1000000 } {} == 90
#guard diesel.dutyOn { good := .diesel, amount := 1700, quantity := 1000000 } {} == 672
#guard petrolFrom.dutyOn { good := .petrol, amount := 1800, quantity := 1000000 } {} == 713
#guard dieselFrom.dutyOn { good := .diesel, amount := 1700, quantity := 1000000 } {} == 632

end ItGlobal.Y2026.Consumption

-- B6 statute tests: begin (euros, 2026 household line read by parseGlobal; expected value by arithmetic from the anchored rate (ItGlobal/Anchors.lean); not the model's output)
section B6Beer
private def b6g (s : String) : TaxKernel.Global.CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
/- D.Lgs. 504/1995 All. I with L. 234/2021 art. 1 c. 986 as amended by L. 199/2025: beer 2,98 EUR per hl and degree Plato
   (2026-2027). 10 000 l (100 hl) at 10 degrees Plato: 100 x 10 x 2,98 = 2 980. -/
-- provenance: statute (L. 234/2021 art. 1 c. 986 (L. 199/2025), via anchor anchor_ItGlobal_Y2026_Consumption_beer26)
#guard ((TaxKernel.Global.exciseRuleCharges ItGlobal.Y2026.Consumption.rules (b6g "{\"id\":\"i\",\"year\":2026,\"household\":{\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"beer\",\"amount\":50000,\"quantity\":10000000,\"platoBp\":1000}]}")).map (·.due)) == [2980]
end B6Beer
-- B6 statute tests: end

-- B9 statute tests: begin (accise 2026 at large quantities, wrong-number detection)
/- B9: the existing 2026 guards use 1 000 cigarettes and no beer or undated fuel at all. D.Lgs. 504/1995 (TUA, law/
tua504_akn20261201.txt) art. 39-octies c. 3 a) "per l'anno 2026, in 32 euro per 1.000 sigarette", Allegato I "c) sigarette
49,23 per cento per l'anno 2026", c. 6 "per l'anno 2026, in 216 euro per 1.000" less the IVA (22/122) in the retail price;
L. 234/2021 art. 1 c. 986 as amended (TUA All. I) beer "dal 1° gennaio 2026 al 31 dicembre 2027, in euro 2,98 per ettolitro e
per grado-Plato"; L. 199/2025 art. 1 (law/l199_2025_art1_italy-law_3249e7d0724a.md) "benzina: euro 672,90 per mille litri",
"gasolio usato come carburante: euro 672,90 per mille litri": 1 000 000 cigarettes at 400 000 EUR -> 32 000 + 196 920 =
228 920; at 100 000 EUR -> 32 000 + 49 230 = 81 230 < 216 000 - 18 032,79 = 197 967,21 -> 197 967; 10 000 hl of beer at
12 °P -> 357 600; 1 234 567 l of petrol or diesel -> 830 740,13 -> 830 740 (EUR, rounded down). -/
-- provenance: statute (TUA art. 39-octies c. 3 a), c. 6, All. I; L. 234/2021 art. 1 c. 986; L. 199/2025 art. 1, law/tua504_akn20261201.txt, law/l199_2025_art1_italy-law_3249e7d0724a.md)
#guard ItGlobal.Y2026.Consumption.cigaretteDue26 { good := .cigarettes, amount := 400000, quantity := 1000000000 } == 228920
#guard ItGlobal.Y2026.Consumption.cigaretteDue26 { good := .cigarettes, amount := 100000, quantity := 1000000000 } == 197967
#guard ItGlobal.Y2026.Consumption.beer26.dutyOn { good := .beer, amount := 1, quantity := 1000000000 } { platoBp := 1200 } == 357600
#guard ItGlobal.Y2026.Consumption.petrol.dutyOn { good := .petrol, amount := 1, quantity := 1234567000 } {} == 830740
#guard ItGlobal.Y2026.Consumption.diesel.dutyOn { good := .diesel, amount := 1, quantity := 1234567000 } {} == 830740
-- B9 statute tests: end
