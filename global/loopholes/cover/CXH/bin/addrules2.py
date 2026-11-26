"""Insert extra rules (and disposal rules) into existing specs."""
import re, sys
R = {
 "IT": [
  "  { key := \"employeeShareBenefit\", who := .adult, name := \"Azioni assegnate ai dipendenti\",\n    statute := \"TUIR art. 51 c. 1 e c. 2 lett. g) (azioni offerte alla generalità dei dipendenti esenti fino a 2.065,83 EUR; altrimenti reddito di lavoro dipendente)\",\n    taxable := fun a _ => let x := num a \"employeeShareBenefit\"; if flag a \"employeeShareScheme\" then pos (x - 2065) else x, acts := [.add \"wages\" .income] },"
 ],
 "SE": [
  "  { key := \"employeeShareBenefit\", who := .adult, name := \"Förmån av personaloptioner och aktier\",\n    statute := \"IL 10 kap. 11 §, 11 kap. 1 § (förmånen beskattas som inkomst av tjänst när optionen utnyttjas); 11 a kap. (kvalificerade personaloptioner: ingen förmånsbeskattning)\",\n    taxable := fun a _ => let x := num a \"employeeShareBenefit\"; if flag a \"employeeShareScheme\" then 0 else x, acts := [.add \"wages\" .income] },"
 ],
 "NO": [
  "  { key := \"employeeShareBenefit\", who := .adult, name := \"Fordel ved opsjoner og aksjer i arbeidsforhold\",\n    statute := \"skatteloven § 5-14 (1)-(3) (fordel ved innløsning av opsjon er arbeidsinntekt), § 5-14 (4) (opsjoner i oppstartsselskaper: skattlegges først ved realisasjon)\",\n    taxable := fun a _ => let x := num a \"employeeShareBenefit\"; if flag a \"employeeShareScheme\" then 0 else x, acts := [.add \"wages\" .income] },"
 ],
 "DK": [
  "  { key := \"employeeShareBenefit\", who := .adult, name := \"Aktier og købeoptioner i ansættelsesforhold\",\n    statute := \"ligningsloven § 28 (værdien er personlig indkomst); § 7 P (ordning efter aftale: beskattes først ved afståelse som aktieindkomst)\",\n    taxable := fun a _ => let x := num a \"employeeShareBenefit\"; if flag a \"employeeShareScheme\" then 0 else x, acts := [.add \"wages\" .income] },"
 ],
 "FI": [
  "  { key := \"employeeShareBenefit\", who := .adult, name := \"Työsuhdeoptioiden etu\",\n    statute := \"TVL 66 § (työsuhdeoptiosta saatu etu on ansiotuloa sitä käytettäessä)\",\n    taxable := fun a _ => let x := num a \"employeeShareBenefit\"; x, acts := [.add \"wages\" .pit] },"
 ],
 "PL": [
  "  { key := \"employeeShareBenefit\", who := .adult, name := \"Przychód z akcji w programie motywacyjnym\",\n    statute := \"updof art. 24 ust. 11-12b (program motywacyjny: brak przychodu przy nabyciu, opodatkowanie przy zbyciu); poza programem art. 11 ust. 2a (wartość rynkowa)\",\n    taxable := fun a _ => let x := num a \"employeeShareBenefit\"; if flag a \"employeeShareScheme\" then 0 else x, acts := [.add \"wages\" .income] },"
 ],
 "CZ": [
  "  { key := \"employeeShareBenefit\", who := .adult, name := \"Nepeněžní příjem z podílu zaměstnance\",\n    statute := \"ZDP § 6 odst. 3 (rozdíl mezi cenou obvyklou a cenou zaplacenou je příjmem ze závislé činnosti), § 6 odst. 1\",\n    taxable := fun a _ => let x := num a \"employeeShareBenefit\"; x, acts := [.add \"wages\" .income] },"
 ],
 "PT": [
  "  { key := \"employeeShareBenefit\", who := .adult, name := \"Ganhos de planos de opções e de ações\",\n    statute := \"CIRS art. 2.º n.º 3 b) 5) e art. 24.º n.º 3 (ganhos de opções e de ações atribuídas por virtude do trabalho são rendimentos da categoria A)\",\n    taxable := fun a _ => let x := num a \"employeeShareBenefit\"; x, acts := [.add \"wages\" .pit] },"
 ],
 "CH": [
  "  { key := \"employeeShareBenefit\", who := .adult, name := \"Mitarbeiterbeteiligungen\",\n    statute := \"DBG Art. 17 (1), Art. 17b (geldwerter Vorteil aus Mitarbeiteraktien bei Erwerb, aus gesperrten Optionen bei Ausübung); AHVV Art. 7 Bst. c\",\n    taxable := fun a _ => let x := num a \"employeeShareBenefit\"; x, acts := [.add \"wages\" .income] },",
  "  { key := \"companyCarListPrice\", who := .adult, name := \"Privatanteil Geschäftsfahrzeug\",\n    statute := \"DBG Art. 17 (1); Berufskostenverordnung Art. 5a (Privatanteil 0,9 % des Kaufpreises pro Monat, Arbeitsweg eingeschlossen)\",\n    taxable := fun a _ => bp (num a \"companyCarListPrice\") 1080, acts := [.add \"wages\" .income] },"
 ]
}
D = {}
spec_dir = sys.argv[1]
for cc in sorted(set(R) | set(D)):
    p = f"{spec_dir}/{cc}.lean"
    s = open(p, encoding="utf-8").read()
    if cc in R:
        m = re.search(r": List Rule := \[\n", s)
        add = "".join(r + "\n" for r in R[cc] if r.split('key := "')[1].split('"')[0] + '"' not in s or True)
        s = s[:m.end()] + add + s[m.end():]
    if cc in D:
        if "def disp25 : List DispRule := []" in s:
            s = s.replace("def disp25 : List DispRule := []", "def disp25 : List DispRule := [\n" + D[cc] + " ]")
            s = s.replace("def disp26 : List DispRule := []", "def disp26 : List DispRule := disp25")
        else:
            m = re.search(r"def disp25 : List DispRule := \[\n", s)
            s = s[:m.end()] + D[cc] + ",\n" + s[m.end():]
    open(p, "w", encoding="utf-8", newline="\n").write(s)
    print(cc, end=" ")
