"""Insert extra rules (and disposal rules) into existing specs."""
import re, sys
R = {
 "KR": ['''  { key := "tuitionPaid", who := .household, name := "교육비 세액공제",
    statute := "소득세법 제59조의4 제3항 (교육비의 15 %: 취학 전 아동과 초중고생 1명당 300만원, 대학생 1명당 900만원 한도)",
    taxable := fun h _ => min (num h "tuitionPaid") (9000000 * max 1 (arr h "children").length), acts := [.credit "교육비 세액공제" 1500 (-1) false] },'''],
 "IN": ['''  { key := "tuitionPaid", who := .household, name := "Tuition fees for children",
    statute := "Income-tax Act s. 80C (2) (xvii) (tuition fees for two children within Rs 1.5 lakh) not allowed under the default regime of s. 115BAC (2)",
    taxable := fun h _ => num h "tuitionPaid", acts := [] },''',
  '''  { key := "retirementLumpSum", who := .adult, name := "Lump sum from the National Pension System beyond the exempt 60 %",
    statute := "Income-tax Act s. 10 (12A) (60 % of the amount payable on closure or opting out of the NPS is exempt)",
    taxable := fun a _ => bp (num a "retirementLumpSum") 4000, acts := [.add "pension" .pit] },'''],
 "CN": ['''  { key := "tuitionPaid", who := .household, name := "子女教育专项附加扣除",
    statute := "个人所得税专项附加扣除暂行办法 (国发〔2018〕41号) 第五条; 国发〔2023〕13号 (每个子女每月2 000元定额扣除)",
    taxable := fun h _ => if num h "tuitionPaid" > 0 then 24000 * (arr h "children").length else 0, acts := [.deduct] },'''],
 "MY": ['''  { key := "tuitionPaid", who := .household, name := "Relief for education fees (self)",
    statute := "Income Tax Act 1967 s. 46 (1) (f) (fees for courses at a recognised institution for the taxpayer, up to RM 7,000)",
    taxable := fun h _ => min (num h "tuitionPaid") 7000, acts := [.deduct] },'''],
 "NZ": ['''  { key := "farmIncome", who := .adult, name := "Income from a farming business",
    statute := "Income Tax Act 2007 s. CB 1 (business income), s. DA 1 (deductions); income equalisation scheme (Part EH) not applied",
    taxable := fun a _ => num a "farmIncome", acts := [.add "selfEmployment" .pit] },'''],
 "JP": ['''  { key := "farmIncome", who := .adult, name := "事業所得 (農業)",
    statute := "所得税法 27条 (農業から生ずる所得は事業所得), 37条",
    taxable := fun a _ => num a "farmIncome", acts := [.add "selfEmployment" .income] },'''],
 "IE": ['''  { key := "farmIncome", who := .adult, name := "Profits of farming",
    statute := "TCA 1997 s. 655 (farming is a trade, taxed under Case I of Schedule D); s. 657 (income averaging, an election, not applied)",
    taxable := fun a _ => num a "farmIncome", acts := [.add "selfEmployment" .income] },'''],
 "NL": ['''  { key := "farmIncome", who := .adult, name := "Winst uit landbouwonderneming",
    statute := "Wet IB 2001 art. 3.2, 3.8 (winst uit onderneming), art. 3.12 (landbouwvrijstelling voor waardeveranderingen van landbouwgrond)",
    taxable := fun a _ => num a "farmIncome", acts := [.add "selfEmployment" .pit] },'''],
 "AT": ['''  { key := "farmIncome", who := .adult, name := "Einkünfte aus Land- und Forstwirtschaft",
    statute := "EStG 1988 § 21 (Einkünfte aus Land- und Forstwirtschaft), § 17 (Pauschalierung nach der LuF-PauschVO, nicht angewendet)",
    taxable := fun a _ => num a "farmIncome", acts := [.add "selfEmployment" .pit] },''',
  '''  { key := "investmentLoanInterest", who := .household, name := "Schuldzinsen bei Einkünften aus Kapitalvermögen",
    statute := "EStG 1988 § 20 (2) (Aufwendungen in Zusammenhang mit Kapitaleinkünften zum Sondersteuersatz nicht abzugsfähig)",
    taxable := fun h _ => num h "investmentLoanInterest", acts := [] },'''],
 "IT": ['''  { key := "investmentLoanInterest", who := .household, name := "Interessi passivi su finanziamenti per investimenti",
    statute := "TUIR art. 45 c. 1 (il reddito di capitale è costituito dagli interessi e proventi senza alcuna deduzione)",
    taxable := fun h _ => num h "investmentLoanInterest", acts := [] },''',
  '''  { key := "retirementLumpSum", who := .adult, name := "Prestazione in capitale della previdenza complementare",
    statute := "D.Lgs. 252/2005 art. 11 c. 6 (ritenuta a titolo d'imposta del 15 %, ridotta di 0,30 punti per ogni anno oltre il quindicesimo di partecipazione, fino al 9 %)",
    taxable := fun a _ => bp (num a "retirementLumpSum") (max 900 (1500 - 30 * pos (num a "serviceYears" - 15))),
    acts := [.flat "Ritenuta sulla prestazione in capitale" 10000] },'''],
 "ES": ['''  { key := "investmentLoanInterest", who := .household, name := "Intereses de préstamos para invertir",
    statute := "LIRPF art. 26.1 a) (de los rendimientos del capital mobiliario solo son deducibles los gastos de administración y depósito)",
    taxable := fun h _ => num h "investmentLoanInterest", acts := [] },'''],
 "NO": ['''  { key := "retirementLumpSum", who := .adult, name := "Pensjon utbetalt som engangsbeløp",
    statute := "skatteloven § 5-40 (1) (pensjon og andre ytelser fra pensjonsordning er skattepliktig inntekt), § 12-2 (personinntekt)",
    taxable := fun a _ => num a "retirementLumpSum", acts := [.add "pension" .pit] },'''],
 "SE": ['''  { key := "retirementLumpSum", who := .adult, name := "Engångsbelopp från pensionsförsäkring",
    statute := "IL 10 kap. 5 § och 11 kap. 39 § (pension, även engångsbelopp, är inkomst av tjänst)",
    taxable := fun a _ => num a "retirementLumpSum", acts := [.add "pension" .pit] },'''],
 "MX": ['''  { key := "retirementLumpSum", who := .adult, name := "ISR sobre retiro en una sola exhibición",
    statute := "LISR art. 93 fr. XIII (exentos hasta 90 veces la UMA por cada año de cotización), art. 95",
    taxable := fun a _ => pos (num a "retirementLumpSum" - 90 * 11314 * num a "serviceYears" / 100), acts := [.add "pension" .pit] },'''],
}
D = {
 "MX": '''  { key := "buyerConnected", name := "Operación con parte relacionada",
    statute := "LISR art. 90 penúltimo párrafo (las personas físicas que realicen operaciones con partes relacionadas consideran los precios que hubieran utilizado partes independientes)",
    rw := connectedRw 0 false }''',
 "PE": '''  { key := "buyerConnected", name := "Valor de mercado en transferencias entre partes vinculadas",
    statute := "LIR art. 32 (valor de mercado en ventas y transferencias; la SUNAT ajusta la subvaluación), art. 32-A",
    rw := connectedRw 0 false }''',
 "PL": '''  { key := "buyerConnected", name := "Przychód w wysokości wartości rynkowej",
    statute := "updof art. 19 ust. 3-4 (gdy cena znacznie odbiega od wartości rynkowej bez uzasadnionej przyczyny, przychód określa się według wartości rynkowej), art. 25 (podmioty powiązane)",
    rw := connectedRw 0 false }''',
 "CZ": '''  { key := "buyerConnected", name := "Úprava základu daně u spojených osob",
    statute := "ZDP § 23 odst. 7 (ceny mezi spojenými osobami se upraví na cenu obvyklou)",
    rw := connectedRw 0 false }''',
}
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
