import json, os, re, glob
G = os.path.expanduser("global")
X = os.path.join(G, "loopholes/cover/CXX")
REGN = {os.path.basename(os.path.dirname(p)): os.path.relpath(os.path.dirname(p), G) for p in glob.glob(os.path.join(G, "*", "*", "lean"))}
changed = []
for f in sorted(glob.glob(os.path.join(X, "logs/acq_*.out"))):
    cc = os.path.basename(f)[4:-4]
    for s in open(f):
        m = re.search(r"acq-old-2025: before (\{.*?\}) after (\{.*\})", s)
        if m and m.group(1) != m.group(2):
            changed.append(cc)
items = []
for cc in changed + ["pt"]:
    exe = [b for b in os.listdir(os.path.join(G, REGN[cc], "lean/.lake/build/bin")) if re.fullmatch(r"[a-z-]+global", b)][0]
    for s in open(os.path.join(X, f"specs/acq_{cc}.extra.jsonl")):
        l = json.loads(s)
        if l["id"] == f"{cc}-acq-old-2025":
            l.pop("cxx")
            if cc == "pt":
                for d in l["disposals"]:
                    d["acquisitionDate"] = "1985-06-01"
            items.append({"cc": cc, "region": REGN[cc], "exe": exe, "concept": "acquisitionDate",
                          "provision": "the model's holding-period rules for gains, counted from acquisitionDate to the date of sale" +
                          {"au": "; ITAA 1997 s. 104-10 (5) (a) (pre-CGT, before 20 September 1985); s. 115-25 (12 months)",
                           "de": "; EStG § 52 Abs. 28 S. 11 (shares acquired before 2009), § 23 Abs. 1 S. 1 Nr. 1 (land, 10 years)",
                           "at": "; EStG 1988 § 124b Z 185 (shares before 2011), § 30 Abs. 4 (land before 1 April 2002)",
                           "pt": "; Decreto-Lei n.º 442-A/88 art. 5.º (assets acquired before 1 January 1989)"}.get(cc, ""),
                          "line": l, "strip": ["acquisitionDate"]})
open(os.path.join(X, "tmp/ev_acq.jsonl"), "w").write("".join(json.dumps(i, ensure_ascii=False) + "\n" for i in items))
rb = sorted(c.upper() for c in changed + ["pt"])
C = {"key": "acquisitionDate", "record": "disposals[]", "type": "date", "class": "disposal-attribute", "substitutes_for": None,
     "unit": "ISO date", "read_by": rb, "subsumes": {"acquired": True, "acquiredDate": True}, "path": "disposals[i].acquisitionDate",
     "description": "the day the asset sold was acquired: the holding period (heldMonths, unless given) and the year acquired are counted from it to the sale's date, so every holding-period rule of the model applies (short- and long-term rates, discounts, exemptions after a holding period); rules keyed to the date itself: AU ITAA 1997 s. 104-10 (5) (a) (before 20 September 1985 disregarded); DE EStG § 52 Abs. 28 S. 11 (shares acquired before 2009, holdings under 1 %); AT EStG 1988 § 124b Z 185 (shares before 2011), § 30 Abs. 4 (land before 1 April 2002: gain 14 % of the proceeds); PT Decreto-Lei 442-A/88 art. 5.º (before 1989)"}
open(os.path.join(X, "tmp/c_acq.jsonl"), "w").write(json.dumps(C, ensure_ascii=False) + "\n")
print(len(rb), rb)
