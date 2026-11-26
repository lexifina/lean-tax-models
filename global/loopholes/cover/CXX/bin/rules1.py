import os
R = {}
R["europe/it"] = '''-- DOC
**Italy.** D.Lgs. 27 dicembre 2023, n. 209, art. 5 (workers transferring residence from 2024): employment income
contributes to the taxable income at 50 % (40 % with a minor child, comma 2), within EUR 600,000 a year, in the tax
period of transfer and the four following, if not resident in Italy in the three previous tax periods (six or seven
after work for the same group: not modelled; the high qualification and the four-year stay are taken as met).
D.Lgs. 14 settembre 2015, n. 147, art. 16 (transfers 2020-2023): employment income contributes at 30 % for five tax
periods, if not resident in the two previous periods.
-- RULES
def rules (_yr : String) : Rules :=
  { inbound := [
      { name := "Regime agevolato per i lavoratori impatriati (D.Lgs. 209/2023 art. 5)",
        statute := "D.Lgs. 27 dicembre 2023, n. 209, art. 5, commi 1-2: 50 % of employment income within EUR 600,000 exempt (60 % with a minor child), tax period of transfer and the four following; not resident in the three previous tax periods",
        years := 5, minAbsent := 3, arrivalFrom := 2024,
        part := fun w child => mulBp (min w 600000) (if child then 6000 else 5000) },
      { name := "Regime speciale per lavoratori impatriati (D.Lgs. 147/2015 art. 16)",
        statute := "D.Lgs. 14 settembre 2015, n. 147, art. 16, comma 1 (as amended by D.L. 34/2019): employment income contributes at 30 % for five tax periods; not resident in the two previous periods",
        years := 5, minAbsent := 2, arrivalFrom := 2020, arrivalTo := 2023,
        part := fun w _ => mulBp w 7000 }] }
'''
R["europe/fr"] = '''-- DOC
**France.** CGI art. 155 B, I-1: the impatriation premium of a person recruited from abroad is exempt until 31
December of the eighth year after taking up the post, if not resident in France in the five previous calendar years;
the person may opt for a premium of 30 % of the remuneration (forfait), modelled here.
-- RULES
def rules (_yr : String) : Rules :=
  { inbound := [
      { name := "Régime des impatriés (CGI art. 155 B)",
        statute := "CGI art. 155 B, I-1: impatriation premium (option for 30 % of the remuneration) exempt until 31 December of the eighth year after taking up the post; not resident in France in the five previous calendar years",
        years := 9, minAbsent := 5, part := fun w _ => mulBp w 3000 }] }
'''
R["europe/se"] = '''-- DOC
**Sweden.** Inkomstskattelagen (1999:1229) 11 kap. 22 § (Lag 2024:1131): experts, researchers and other key persons
who are not Swedish citizens and were not resident in Sweden in any of the five calendar years before the work began
(stay intended for at most seven years); the conditions are met when the pay exceeds 1.5 times the prisbasbelopp a
month (2025: 58,800 kr; 2026: 59,200 kr), otherwise on Forskarskattenämnden's decision (`inboundRegimeElected`);
23 §: 25 % of the pay is not taxed, for at most seven years. 3 kap. 9 § (six-month rule): pay for employment abroad
is exempt when the stay abroad lasts at least six months (taxed in the state of work: taken as met).
-- RULES
def pbb (yr : String) : Int := if yr == "2026" then 59200 else 58800
def rules (yr : String) : Rules :=
  { inbound := [
      { name := "Skattelättnad för utländska nyckelpersoner (IL 11 kap. 22-23 §§)",
        statute := s!"Inkomstskattelagen 11 kap. 22 § (not a Swedish citizen; not resident in the five previous calendar years; at most seven years; met above 1.5 x prisbasbelopp a month = {pbb yr * 18} kr a year, else on Forskarskattenämndens decision), 23 § (25 % of the pay not taxed)",
        years := 7, minAbsent := 5, election := true, autoAbove := pbb yr * 18, foreignersOnly := true,
        part := fun w _ => mulBp w 2500 }],
    foreignWork := some { name := "Sexmånadersregeln (IL 3 kap. 9 §)",
      statute := "Inkomstskattelagen 3 kap. 9 §: pay for employment abroad exempt when the stay abroad lasts at least six months (taxation in the state of work taken as met)",
      minDays := 183 } }
'''
R["europe/dk"] = '''-- DOC
**Denmark.** Kildeskatteloven § 48 E-F (bekg. 2024-460): a person who becomes liable to tax and was not liable in
Denmark in the 10 years before the employment may choose to be taxed at 27 % of the cash pay, after the 8 %
arbejdsmarkedsbidrag (effective 32.84 %), the pay being left out of the taxable income, for at most 84 months, when the
monthly pay is at least the indexed amount (59,500 kr. at 2010 level: 78,800 kr. in 2025; 65,400 kr. in 2026 after the
2025 amendment lowering it to 63,000 kr. at 2025 level, not read from an official text). Ligningsloven § 33 A: tax on
pay for work abroad is reduced by the part of the Danish tax that falls on it, when the stay abroad lasts at least six
months (modelled as the tax attributable to that pay, proportional to income).
-- RULES
def monthly (yr : String) : Int := if yr == "2026" then 65400 else 78800
def rules (yr : String) : Rules :=
  { inbound := [
      { name := "Forskerskatteordningen (KSL § 48 E-F)",
        statute := s!"Kildeskatteloven § 48 E (not liable to Danish tax in the 10 previous years; pay at least {monthly yr} kr. a month), § 48 F (27 % A-skat after 8 % AM-bidrag, the pay left out of the taxable income; at most 84 months)",
        years := 7, minAbsent := 10, minWages := 12 * monthly yr, election := true, kind := .flat, flatBp := 3284,
        part := fun w _ => w }],
    foreignWork := some { name := "Ligningsloven § 33 A",
      statute := "Ligningsloven § 33 A, stk. 1: Danish tax on pay for work abroad reduced (stay abroad at least six months); modelled as the pay exempt",
      minDays := 183 } }
'''
R["europe/at"] = '''-- DOC
**Austria.** EStG 1988 § 103 Abs. 1a: on application, for persons whose move from abroad serves science or research,
a tax-free amount of 30 % of the income from scientific activity taxed at the scale, for five years from the move;
§ 103 Abs. 2: more than five years must have passed since leaving Austria.
-- RULES
def rules (_yr : String) : Rules :=
  { inbound := [
      { name := "Zuzugsfreibetrag (EStG § 103 Abs. 1a)",
        statute := "EStG 1988 § 103 Abs. 1a (30 % of the income from scientific activity, five years from the move, on application), Abs. 2 (more than five years since leaving Austria)",
        years := 5, minAbsent := 6, election := true, part := fun w _ => mulBp w 3000 }] }
'''
R["R5/cy"] = '''-- DOC
**Cyprus.** Income Tax Law 118(I)/2002 art. 8: (23A) 50 % of the remuneration from a first employment in the Republic
from 1 January 2022, if not resident for at least 15 consecutive years before it, in each year the remuneration
exceeds EUR 55,000, for 17 tax years from the year of first employment; (23) for employment begun before the 2022
amendment: 50 % for 10 years when it exceeds EUR 100,000, not for a person resident in three of the five previous
years; (21A) 20 % of the remuneration or EUR 8,550, whichever is lower, for a first employment from the 2022 amendment
to 2027 after three years employed abroad, for seven tax years from the year after it began; (21) the same for
employment begun in 2012-2022, for five years from the following year.
-- RULES
def rules (_yr : String) : Rules :=
  { inbound := [
      { name := "Exemption of 50 % of remuneration (ITL art. 8 (23A))",
        statute := "Income Tax Law 118(I)/2002 art. 8 (23A): 50 %, first employment from 1 January 2022, not resident 15 consecutive years before, remuneration above EUR 55,000, 17 tax years",
        years := 17, minAbsent := 15, arrivalFrom := 2022, minWages := 55001, part := fun w _ => mulBp w 5000 },
      { name := "Exemption of 50 % of remuneration (ITL art. 8 (23))",
        statute := "Income Tax Law 118(I)/2002 art. 8 (23): 50 % for 10 years when the remuneration exceeds EUR 100,000; not resident in three of the five previous years",
        years := 10, minAbsent := 3, arrivalTo := 2021, minWages := 100001, part := fun w _ => mulBp w 5000 },
      { name := "Exemption of 20 % of remuneration (ITL art. 8 (21A))",
        statute := "Income Tax Law 118(I)/2002 art. 8 (21A): 20 % or EUR 8,550, whichever is lower, seven tax years from the year after a first employment begun from the 2022 amendment to 2027, after three years employed abroad",
        firstYear := 1, years := 8, minAbsent := 3, arrivalFrom := 2022, arrivalTo := 2027, part := fun w _ => min (mulBp w 2000) 8550 },
      { name := "Exemption of 20 % of remuneration (ITL art. 8 (21))",
        statute := "Income Tax Law 118(I)/2002 art. 8 (21): 20 % or EUR 8,550, whichever is lower, five years from the year after an employment begun 2012-2022 by a person resident abroad before it",
        firstYear := 1, years := 6, minAbsent := 1, arrivalFrom := 2012, arrivalTo := 2021, part := fun w _ => min (mulBp w 2000) 8550 }] }
'''
R["europe/pl"] = '''-- DOC
**Poland.** Ustawa o podatku dochodowym od osób fizycznych art. 21 ust. 1 pkt 152 and ust. 39: revenue from employment
of a taxpayer who moved residence to Poland is exempt up to PLN 85,528 a year in four consecutive tax years from the
year of the move, if not resident in Poland in the three calendar years before (citizenship conditions taken as met;
the limit is shared with pkt 148, 153 and 154).
-- RULES
def rules (_yr : String) : Rules :=
  { inbound := [
      { name := "Ulga na powrót (art. 21 ust. 1 pkt 152 PIT)",
        statute := "Ustawa o PIT art. 21 ust. 1 pkt 152, ust. 39: revenue up to PLN 85,528 a year exempt in the four tax years from the year of the move; not resident in the three previous calendar years",
        years := 4, minAbsent := 3, part := fun w _ => min w 85528 }] }
'''
R["europe/pt"] = '''-- DOC
**Portugal.** Estatuto dos Benefícios Fiscais art. 58.º-A (incentivo fiscal à investigação científica e inovação, from
2024): employment income from qualifying activities is taxed at the special rate of 20 % for ten years, for persons not
resident in Portugal in the five previous years, on registration; CIRS art. 16.º (8)-(12) and 72.º (10) (non-habitual
residents, arrivals to 2023): 20 % on income from high value-added activities for ten years, same prior condition.
-- RULES
def rules (_yr : String) : Rules :=
  { inbound := [
      { name := "IFICI (EBF art. 58.º-A)",
        statute := "Estatuto dos Benefícios Fiscais art. 58.º-A: employment income from qualifying activities at 20 % for ten years; not resident in the five previous years; registration",
        years := 10, minAbsent := 5, arrivalFrom := 2024, election := true, kind := .flat, flatBp := 2000, part := fun w _ => w },
      { name := "Residente não habitual (CIRS art. 16.º, 72.º (10))",
        statute := "CIRS art. 16.º (8)-(12), art. 72.º (10): income from high value-added activities at 20 % for ten years; not resident in the five previous years; registration",
        years := 10, minAbsent := 5, arrivalTo := 2023, election := true, kind := .flat, flatBp := 2000, part := fun w _ => w }] }
'''
R["europe/gr"] = '''-- DOC
**Greece.** Κώδικας Φορολογίας Εισοδήματος (ν. 4172/2013) art. 5Γ: 50 % of the income from employment in Greece of a
person who transfers tax residence to Greece is exempt for seven tax years, if not tax resident in Greece in five of
the six years before; on application.
-- RULES
def rules (_yr : String) : Rules :=
  { inbound := [
      { name := "Κίνητρα μεταφοράς φορολογικής κατοικίας (ΚΦΕ άρθρο 5Γ)",
        statute := "ν. 4172/2013 (ΚΦΕ) άρθρο 5Γ: 50 % of employment income exempt for seven tax years; not tax resident in five of the six previous years; on application",
        years := 7, minAbsent := 5, election := true, part := fun w _ => mulBp w 5000 }] }
'''
R["europe/lu"] = '''-- DOC
**Luxembourg.** LIR art. 115, n° 13b (from tax year 2025): 50 % of the gross annual remuneration paid to an impatriate is
exempt, on remuneration of at most EUR 400,000, when the fixed remuneration is at least EUR 75,000 and the person was
neither resident nor living within 150 km of the border in the five tax years before taking up the post, until the end
of the eighth tax year after it (the employer lists the employee).
-- RULES
def rules (_yr : String) : Rules :=
  { inbound := [
      { name := "Exemption des impatriés (L.I.R. art. 115, n° 13b)",
        statute := "L.I.R. art. 115, n° 13b: 50 % of the gross remuneration (at most EUR 400,000) exempt; fixed remuneration at least EUR 75,000; not resident in the five previous tax years; until the end of the eighth tax year after taking up the post",
        years := 9, minAbsent := 5, minWages := 75000, part := fun w _ => mulBp (min w 400000) 5000 }] }
'''
R["europe/ie"] = '''-- DOC
**Ireland.** TCA 1997 s. 825C (Special Assignee Relief Programme): 30 % of the employment income between EUR 100,000 and
EUR 1,000,000 is relieved for five consecutive tax years, for a relevant employee not resident in the State in the
five tax years before arriving in 2023-2025 (Finance Act 2022 s. 8), certified by the employer.
-- RULES
def rules (_yr : String) : Rules :=
  { inbound := [
      { name := "Special Assignee Relief Programme (TCA s. 825C)",
        statute := "TCA 1997 s. 825C: 30 % of employment income between EUR 100,000 and EUR 1,000,000 relieved for five tax years; not resident in the five previous tax years; arrivals to 2025; employer certificate",
        years := 5, minAbsent := 5, arrivalTo := 2025, minWages := 100000, election := true,
        part := fun w _ => mulBp (max 0 (min w 1000000 - 100000)) 3000 }] }
'''
R["europe/nl"] = '''-- DOC
**Netherlands.** Wet op de loonbelasting 1964 art. 31a lid 2 sub e and Uitvoeringsbesluit loonbelasting 1965 art.
10e-10ec (30 %-regeling): for an employee recruited from abroad (living more than 150 km from the Dutch border in 16 of
the 24 months before; modelled as two years of non-residence), the employer may pay 30 % of the wage free of tax for at
most 60 months, on a joint request; the taxable wage must exceed the salary norm (2025: EUR 46,660; 2026: EUR 48,013,
not read from an official text), and the 30 % is taken of at most the WNT maximum (2025: EUR 246,000; 2026: EUR
262,000, not read from an official text).
-- RULES
def norm (yr : String) : Int := if yr == "2026" then 48013 else 46660
def wnt (yr : String) : Int := if yr == "2026" then 262000 else 246000
def rules (yr : String) : Rules :=
  { inbound := [
      { name := "30 %-regeling (Uitvoeringsbesluit LB 1965 art. 10e)",
        statute := s!"Wet LB 1964 art. 31a lid 2 sub e; Uitvoeringsbesluit LB 1965 art. 10e-10ec: 30 % of the wage (of at most EUR {wnt yr}) free for 60 months; taxable wage above EUR {norm yr}; recruited from abroad; joint request",
        years := 5, minAbsent := 2, election := true, minWages := norm yr * 10 / 7,
        part := fun w _ => mulBp (min w (wnt yr)) 3000 }] }
'''
R["asiapac/kr"] = '''-- DOC
**Korea.** 조세특례제한법 제18조의2 (외국인근로자에 대한 과세특례): a foreign worker who begins work in Korea by 31 December
2026 may elect to be taxed at 19 % of the wage income instead of the scale, for 20 years from the start of work
(local income tax 10 % of it: 1.9 %).
-- RULES
def rules (_yr : String) : Rules :=
  { inbound := [
      { name := "외국인근로자 단일세율 과세특례 (조특법 18조의2)",
        statute := "조세특례제한법 제18조의2 제2항: 19 % of the wage income (no deductions or credits), for 20 years from the start of work in Korea, on election; 지방세법 제103조의3: local income tax 10 % of the national tax",
        years := 20, arrivalTo := 2026, election := true, foreignersOnly := true, kind := .flat, flatBp := 2090,
        part := fun w _ => w }] }
'''
X = os.path.expanduser("global/loopholes/cover/CXX/rules")
os.makedirs(X, exist_ok=True)
for k, v in R.items():
    open(os.path.join(X, k.split("/")[1] + ".lean"), "w").write(v)
print(len(R))
