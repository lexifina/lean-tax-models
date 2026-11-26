#!/usr/bin/env python3
"""fetch.py CC NAME URL: save an official page to cover/CXV/src/<cc>/NAME.{html,txt} (stops on non-200)."""
import sys, os, re, subprocess, html
cc, name, url = sys.argv[1].lower(), sys.argv[2], sys.argv[3]
d = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "src", cc)
os.makedirs(d, exist_ok=True)
h = os.path.join(d, name + ".html")
r = subprocess.run(["curl", "-sL", "-o", h, "-w", "%{http_code}", "-A", "Mozilla/5.0 (statute check)", "--max-time", "60", url],
                   capture_output=True, text=True)
code = r.stdout.strip()
if code != "200":
    print("HTTP", code, url); os.remove(h) if os.path.exists(h) else None; sys.exit(1)
raw = open(h, "rb").read()
if raw[:4] == b"%PDF":
    os.rename(h, h[:-5] + ".pdf"); subprocess.run(["pdftotext", "-layout", h[:-5] + ".pdf", os.path.join(d, name + ".txt")])
else:
    t = raw.decode("utf-8", errors="replace")
    t = re.sub(r"(?is)<(script|style)[^>]*>.*?</\1>", " ", t)
    t = re.sub(r"(?i)<br\s*/?>|</p>|</div>|</tr>|</li>|</h\d>", "\n", t)
    t = html.unescape(re.sub(r"<[^>]+>", " ", t))
    t = re.sub(r"[ \t\r\f\v]+", " ", t); t = re.sub(r"\n\s*\n+", "\n", t)
    open(os.path.join(d, name + ".txt"), "w", encoding="utf-8").write(t)
with open(os.path.join(d, "SOURCES.tsv"), "a") as f:
    f.write(f"{name}\t{url}\n")
print("OK", code, len(raw), name)
