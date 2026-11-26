#!/usr/bin/env python3
"""survey.py: per country (not yet in CXE params, with a profit tax base), keyword hits per concept in held law texts."""
import json, os, re, glob, sys
G = os.path.expanduser("global")
COVER = f"{G}/loopholes/cover"
META = json.load(open(f"{COVER}/data/meta.json"))
PARAMS = json.load(open(f"{COVER}/CXE/params.json"))
PROBE = json.load(open(f"{COVER}/CXE/_probe_fields.json"))
PAT = {
 "don": r"donat|charitab|donaci|doaç|пожертв|благотвор|تبرع|sumbangan|darowizn|adomány|közhasznú|lahjoitu|mécénat|mecenat|libéralit|liberalidad",
 "grp": r"group relief|consolidated (tax|group|return)|grupo fiscal|intégration fiscale|groupe fiscal|csoportos társasági|консолидирован|tax group|fiscal unity|group taxation",
 "gain": r"participation exemption|holding period|participaç|participación|részesedés|participations? (de|in)|substantial shareholding",
 "rd": r"research and development|research & development|scientific research|recherche scientifique|investigación y desarrollo|pesquisa|научн|kutatás|بحث",
 "ip": r"patent box|intellectual property|innovation box|propriété intellectuelle|propiedad intelectual|jogdíj|szellemi",
 "ton": r"tonnage|tonelaje|тоннаж",
 "reit": r"real estate investment trust|\bREIT|investment trust|SOCIMI|placement immobilier|fundo de investimento imobili|ingatlanbefektetési",
 "coop": r"co-?operative society|coopérative|cooperativa|кооператив|szövetkezet",
 "turn": r"turnover tax|presumptive tax|impôt synthétique|régimen simplificado|monotributo|упрощенн|simplified tax|small business tax|regime simplifi",
 "hol": r"tax holiday|pioneer|exonération temporaire|tax exemption period|exemption period",
 "loan": r"loan.{0,40}(shareholder|participator|director)|prêts? .{0,30}associ|préstamos? .{0,30}(socio|accionista)",
 "ring": r"ring.?fenc|each (mining|petroleum) (licen|area|operation)",
}
want = sys.argv[1:] or sorted(c for c in META if c not in PARAMS)
for cc in want:
    pr = PROBE.get(cc, {}).get("2025", {})
    cit = bool(pr.get("base"))
    exe = META[cc]["exe"]; proj = exe.split("/.lake/")[0]; law = os.path.dirname(proj) + "/law"
    files = [f for f in glob.glob(law + "/*.txt") if "pwc_" not in os.path.basename(f) and "tedb" not in f]
    hits = {}
    for f in files:
        try: t = open(f, errors="ignore").read()
        except Exception: continue
        for k, p in PAT.items():
            n = len(re.findall(p, t, re.I))
            if n:
                hits.setdefault(k, []).append(f"{os.path.basename(f)[:28]}:{n}")
    tot = sum(os.path.getsize(f) for f in files)
    print(f"{cc} cit={int(cit)} files={len(files)} kb={tot//1000} " + " | ".join(f"{k}={','.join(v[:3])}" for k, v in hits.items()))
