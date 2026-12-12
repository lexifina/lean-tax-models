import json, os
C = os.path.expanduser("global/loopholes/cover/CXV")
V = json.load(open(f"{C}/cxe_verdicts.json"))
V.update({
 "KR:grp": ["fixed", "text", "법인세법 2조 10호의2: 연결지배 is 90 % or more of the shares (2025 and 2026 texts); the rule required 100 %: minStakeBp 10000 -> 9000, both years", "held:asiapac/kr/law/lawgo/법인세법_20250701_267551.txt, 법인세법_20260701.txt"],
 "UA:don": ["fixed", "text", "the 4 % of the prior year's taxable profit is in pp. 140.5.9 (140.5.10 is financial aid to non-payers): citation corrected; rate matches"],
 "CN:hol": ["match", "text", "Regulations art. 87: years 1-3 exempt, 4-6 halved, from the first operating income"],
 "CO:don": ["match", "text", "ET art. 257 (25 % discount) and art. 258 (discounts at most 25 % of the income tax)"],
 "CY:ip": ["match", "text", "art. 9 (1) (l): 80 % of the qualifying profit deemed an expense"],
 "CY:gain": ["match", "text", "art. 8 (22): gains on the disposal of titles exempt"],
 "RO:grp": ["match", "text", "art. 42^1: at least 75 % of the participation titles or votes; one-year holding taken from the provision as known"],
 "RO:rd": ["match", "text", "art. 20 (1) a): additional deduction of 50 % of eligible R&D expenses"],
 "CH:div": ["match", "text", "DBG art. 69: 10 % of capital, 10 % of profit and reserves, or a value of CHF 1 million"],
 "RU:div": ["match", "text", "art. 284 p. 3 pp. 1: at least 50 % held at least 365 calendar days"],
 "PL:ip": ["match", "text", "art. 24d ust. 1: 5 % of the base"],
 "PL:grp": ["match", "text", "art. 1a: PGK (average capital at least PLN 250 000 per company and the 75 % parent holding: the capital condition is not modelled)"],
 "AT:grp": ["match", "text", "KStG s. 9 (4): more than 50 % of capital and votes", "https://www.ris.bka.gv.at/NormDokument.wxe?Abfrage=Bundesnormen&Gesetzesnummer=10004569&Paragraf=9"],
 "NO:grp": ["match", "text", "s. 10-4 (1): more than nine tenths of the shares and votes", "https://lovdata.no/lov/1999-03-26-14/§10-4"],
 "NO:rd": ["match", "text", "s. 16-40: 19 %, cost base at most NOK 25 million", "https://lovdata.no/lov/1999-03-26-14/§16-40"],
 "KE:turn": ["match", "provision-known", "s. 12C: 1.5 % on turnover above KES 1 million to KES 25 million; the Finance Act 2026 (Gazette Supplement 157, 26 June 2026, held) does not amend s. 12C", "held:R4/ke/law/ke_finance_act_2026.pdf.txt"],
 "FI:gain": ["match", "provision-known", "EVL 6 b s.: 10 %, one year; finlex.fi pages are rendered by script, text not read"],
 "FI:grp": ["match", "provision-known", "Act 825/1986 s. 3: 90 %; finlex.fi pages are rendered by script, text not read"]
})
json.dump(V, open(f"{C}/cxe_verdicts.json", "w"), ensure_ascii=False, indent=1)
print(len(V))
