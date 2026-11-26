"""srcdoc.py <spec.json>: for each {cc, tag, rel, files, error, source, provision, why} append a section to
changes/<cc>.md (from work/diff/<cc>.<tag>.json) and a line to FIXED.jsonl."""
import json, os, sys, datetime
MF = os.path.expanduser("global/loopholes/cover/MF")
now = datetime.datetime.now(datetime.timezone.utc).isoformat()
for s in json.load(open(sys.argv[1])):
    cc = s["cc"]
    d = json.load(open(os.path.join(MF, "work", "diff", f"{cc}.{s['tag']}.json")))
    L = ["", f"## {s['error']}", "", f"Provision: {s['provision']}. Files: {', '.join('`' + s['rel'] + '/lean/' + f + '`' for f in s['files'])}.",
         s.get("why", ""), "",
         f"Test sets, exe before this change vs after (both years): lines {d['total']['lines']}, moved {d['total']['moved']}, "
         f"explained {d['total']['explained']}, unexplained {d['unexplained']}. Moved lines (before -> after):", ""]
    for m in d["moved"][:10]:
        L.append(f"* {m['set']} `{m['id']}`: total {m['total'][0]} -> {m['total'][1]}; " +
                 "; ".join(f"{k.split('|')[0][:40]}|{k.split('|')[1]}: {a} -> {b}" for k, (a, b) in list(m["charges"].items())[:4]) +
                 (f" (also {', '.join(m['other'])})" if m["other"] else ""))
    path = os.path.join(MF, "changes", f"{cc}.md")
    head = "" if os.path.exists(path) else f"# {cc.upper()}: statutory corrections (MF)\n"
    open(path, "a").write(head + "\n".join(L) + "\n")
    with open(os.path.join(MF, "FIXED.jsonl"), "a") as fo:
        fo.write(json.dumps({"error": s["error"], "source": s["source"], "country": cc.upper(), "years": [2025, 2026],
                             "provision": s["provision"], "files": [f"{s['rel']}/lean/{f}" for f in s["files"]],
                             "tests_before": {"sets": len(d["sets"]), "lines": d["total"]["lines"]},
                             "tests_after": {"moved": d["total"]["moved"], "explained": d["total"]["explained"], "unexplained": d["unexplained"]},
                             "outputs_changed": d["total"]["moved"], "note": s.get("note", ""), "at": now}, ensure_ascii=False) + "\n")
    print(cc, d["total"]["moved"], d["unexplained"])
