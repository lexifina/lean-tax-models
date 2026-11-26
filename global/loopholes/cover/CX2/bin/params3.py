#!/usr/bin/env python3
"""CX2: SE and DK dividend participation exemption by listing (same statutes as the gains rule)."""
import json, os, fcntl
CXE = os.path.expanduser("global/loopholes/cover/CXE")
path = f"{CXE}/params.json"
lk = open(path + ".lock", "w"); fcntl.flock(lk, fcntl.LOCK_EX)
P = json.load(open(path))
P["SE"]["div"] = {"tiers": [[0, -1, 0, 10000]], "listedTiers": [[1000, -1, 365, 10000]], "unlistedTiers": [[0, -1, 0, 10000]],
  "statute": "IL 24 kap. 32-33 §§ and 35 § (dividends on näringsbetingade andelar not taxed: an unlisted share held as a capital asset at any stake, a listed share with at least 10 % of the votes), 40 § (dividend on a listed share taxed if the share is disposed of within one year: held one year taken as the condition); the business-related holding of 33 § 3 not modelled"}
P["DK"]["div"] = {"tiers": [[1000, -1, 0, 10000]], "listedTiers": [[1000, -1, 0, 10000]], "unlistedTiers": [[0, -1, 0, 10000]],
  "statute": "SEL § 13 stk. 1 nr. 2 (dividends on datterselskabsaktier and koncernselskabsaktier, ABL §§ 4 A-4 B: at least 10 %) and nr. 3 (dividends on skattefri porteføljeaktier, ABL § 4 C: not admitted to trading, below 10 %) not included"}
tmp = path + ".tmp"; json.dump(P, open(tmp, "w"), indent=1, ensure_ascii=False); os.replace(tmp, path)
print("params: SE DK div")
