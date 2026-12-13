import TaxKernel.World
import TaxKernel.WellFormed

-- Copied from the vendored 1.x `SmTax/Params.lean` by y2026/tools/pit_copy.py (namespace SmTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# San Marino 2025: parameters (euro cents inside, whole euros out)

Source: Global law `san-marino/national/acts/imposta-generale-sui-redditi/legge-2013-166` (Legge 166/2013, IGR), the
publisher's current text of 2025-12-22 (current-only record; copy in `../src/`). The 2025 wording is rebuilt as follows:
* art. 148 c. 8: "Fino al 31 dicembre 2025 gli articoli 13, 16, 17, 25, 102, 103 e 104 si applicano nel tenore
  seguente" (files `art-16--2.md`, `art-17--2.md`, `art-25--2.md`, ...): the 2025 detrazioni (art. 16) and tariff rule
  (art. 17).
* Allegato C art. C1 c. 1 (tariff) is the 2013 text (footnote 93: Legge 141/2025 art. 51 changed only c. 2); C1 c. 3 (the
  9 000 € deduction) was abrogated by Legge 141/2025 art. 55 and is read from footnote 93 ("Testo originario"), in force
  in 2025 as the 2026 reform's companion of art. 148 c. 8 (reading R1 in FINDINGS).
* art. 24 c. 4 (2013 text; Legge 141/2025 art. 10 changed only cc. 3, 5, 6), art. 26 (pension abatements).
* art. 14 in its pre-141/2025 wording (footnote: c. 1 a) electronic-payment spending in San Marino, c. 2 cap "differenza
  tra €9.000,00 e l'importo della deduzione di cui all'Allegato C, articolo C1, comma 3"): household input
  `sm_smacSpending` (default 0: an assumption).
-/

namespace SmTax26
open TaxKernel

/-- Allegato C art. C1 c. 1: "sino a €10.000,00 9% da €10.000,01 a €18.000,00 13% ... a €28.000,00 17% ... a
€38.000,00 21% ... a €50.000,00 25% ... a €65.000,00 28% ... a €80.000,00 31% Oltre €80.000,00 35%" (cents). -/
def tariff : Schedule := Schedule.ofList
  [(0, 900), (1000000, 1300), (1800000, 1700), (2800000, 2100), (3800000, 2500), (5000000, 2800), (6500000, 3100), (8000000, 3500)]

-- provenance: property (well-formedness of the parameter record)
theorem tariff_valid : TaxKernel.Schedule.wf tariff = true := by decide

/-- Art. 24 c. 4: employment income "al netto dei contributi previdenziali ed assistenziali obbligatori a carico del
lavoratore dipendente e di un abbattimento forfettario pari al 7% e sino ad un massimo di €2.800,00". -/
def empAbatementRate : Int := 700
def empAbatementCapC : Int := 280000

/-- Art. 26 c. 1: pensions net of "20% per i redditi fino a 13.000,00 euro; 12% ... fino ai 19.500,00 euro; 9% ... fino
ai 26.000,00 euro; 7% oltre i 26.000,00 euro" (a band schedule of the abatement, cents). -/
def pensionAbatement : Schedule := Schedule.ofList [(0, 2000), (1300000, 1200), (1950000, 900), (2600000, 700)]

-- provenance: property (well-formedness of the parameter record)
theorem pensionAbatement_valid : TaxKernel.Schedule.wf pensionAbatement = true := by decide

/-- Allegato C art. C1 c. 3 (2013 text, footnote 93): "si deduce un importo massimo di €9.000,00 ... per la parte
corrispondente al rapporto tra l'ammontare di €40.000,00, diminuito del reddito ..., e l'importo di €31.000,00 ... si
computano le prime quattro cifre decimali". -/
def c3MaxC : Int := 900000
def c3TopC : Int := 4000000
def c3SpanC : Int := 3100000

/-- Art. 14 c. 2 (pre-141/2025): spending deduction up to 9 000 € less the C1 c. 3 deduction. -/
def spendingCapC : Int := 900000

/-- Art. 16 (2025 wording) c. 1: "a) euro 250,00 ... per il coniuge a carico"; "b) euro 250,00 ... per ogni figlio a
carico"; c. 7: "+20 per cento qualora il numero dei familiari a carico superi le due unità"; c. 9: "Per i redditi di
cui agli articoli 24, 25 e 26 di imponibile fino ad euro 15.000,00 ... si detraggono dall'imposta euro 100,00". -/
def spouseCreditC : Int := 25000
def childCreditC : Int := 25000
def familyUplift : Int := 2000
def lowIncomeLimitC : Int := 1500000
def lowIncomeCreditC : Int := 10000

/-- Legge 16 dicembre 2013 n. 166 (IGR, testo coordinato 22.12.2025) art. 16 c. 3:
"Le persone indicate alle lettere a), c), d) ed e) del comma 1 si considerano a carico se hanno redditi lordi propri
per un ammontare non superiore a quello di cui alla pensione sociale nella misura prevista dall'articolo 45, primo
comma della Legge 11 febbraio 1983 n.15 e successive modifiche, se residenti."
Annual limit = 13 monthly instalments (Legge 15/1983; UO Ufficio Tributario IGR circulars).
ISS published monthly pensione sociale: 2025 EUR 611.44 (13 * 611.44 = EUR 7,948.72);
2026 EUR 629.78 (13 * 629.78 = EUR 8,187.14). -/
def spouseDepLimitC : Int := 794872
-- Y2026
def spouseDepLimit26C : Int := 818714

end SmTax26

-- B3 band statute tests: begin (expected values: marginal-band arithmetic on the band starts and rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/igr_166_2013_coord_connote.txt: "1 1. Aliquote e scaglioni di imposta relativi all’imposizione dei redditi delle persone fisiche. Scaglioni di reddito Aliquota d’imposta sino a €10.000,00 9% da €10.000,01 a €18.000,00 13% da €18.000,01 a €28.000,00 17% da €28.000,01 a €38.000,00 21% da €38.000,01 a €50.000,00 25% da €50.000,01 a €65.000,00 28% da €65.000,01 a €80.000,00 31% Oltre €80.000,00 35% 2. Gli scaglioni sono ade", quoted; bands as printed: from 0: 9 %; from 10,000: 13 %; from 18,000: 17 %; from 28,000: 21 %; from 38,000: 25 %; from 50,000: 28 %; from 65,000: 31 %; from 80,000: 35 %; money x100): exact ticks (rate x amount) at each band start - 1, the start, + 1 and 10 % above the top start
#guard SmTax26.tariff.ticks 999999 == 899999100
#guard SmTax26.tariff.ticks 1000000 == 900000000
#guard SmTax26.tariff.ticks 1000001 == 900001300
#guard SmTax26.tariff.ticks 1799999 == 1939998700
#guard SmTax26.tariff.ticks 1800000 == 1940000000
#guard SmTax26.tariff.ticks 1800001 == 1940001700
#guard SmTax26.tariff.ticks 2799999 == 3639998300
#guard SmTax26.tariff.ticks 2800000 == 3640000000
#guard SmTax26.tariff.ticks 2800001 == 3640002100
#guard SmTax26.tariff.ticks 3799999 == 5739997900
#guard SmTax26.tariff.ticks 3800000 == 5740000000
#guard SmTax26.tariff.ticks 3800001 == 5740002500
#guard SmTax26.tariff.ticks 4999999 == 8739997500
#guard SmTax26.tariff.ticks 5000000 == 8740000000
#guard SmTax26.tariff.ticks 5000001 == 8740002800
#guard SmTax26.tariff.ticks 6499999 == 12939997200
#guard SmTax26.tariff.ticks 6500000 == 12940000000
#guard SmTax26.tariff.ticks 6500001 == 12940003100
#guard SmTax26.tariff.ticks 7999999 == 17589996900
#guard SmTax26.tariff.ticks 8000000 == 17590000000
#guard SmTax26.tariff.ticks 8000001 == 17590003500
#guard SmTax26.tariff.ticks 8800000 == 20390000000
-- provenance: statute (law/igr_166_2013_coord_connote.txt: "icolo 24. Art. 26 (Redditi da pensione) 1. I redditi da pensione percepiti da soggetti residenti sono imponibili al netto di un abbattimento forfettario pari a: a) 20% per i redditi fino a 13.000,00 euro; b) 12% per la parte eccedente i 13.000,01 euro fino ai 19.500,00 euro; c) 9% per la parte eccedente i 19.500,01 euro fino ai 26.000,00 euro; d) 7% oltre i 26.000,00 euro. 2. Ai titolari", quoted; bands as printed: from 0: 20 %; from 13,000: 12 %; from 19,500: 9 %; from 26,000: 7 %; money x100): exact ticks (rate x amount) at each band start - 1, the start, + 1 and 10 % above the top start
#guard SmTax26.pensionAbatement.ticks 1299999 == 2599998000
#guard SmTax26.pensionAbatement.ticks 1300000 == 2600000000
#guard SmTax26.pensionAbatement.ticks 1300001 == 2600001200
#guard SmTax26.pensionAbatement.ticks 1949999 == 3379998800
#guard SmTax26.pensionAbatement.ticks 1950000 == 3380000000
#guard SmTax26.pensionAbatement.ticks 1950001 == 3380000900
#guard SmTax26.pensionAbatement.ticks 2599999 == 3964999100
#guard SmTax26.pensionAbatement.ticks 2600000 == 3965000000
#guard SmTax26.pensionAbatement.ticks 2600001 == 3965000700
#guard SmTax26.pensionAbatement.ticks 2860000 == 4147000000
-- B3 band statute tests: end
