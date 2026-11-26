#!/usr/bin/env python3
"""CX2 item 1: statute fixes in cover/CXE/params.json (US 2026 floor, FR 40 % tier, NL FBI property condition,
SE/DK listing). Run under flock cover/CXE/params.json.lock; backup in cover/CX2/backup/params.json.orig."""
import json, os, fcntl
CXE = os.path.expanduser("global/loopholes/cover/CXE")
path = f"{CXE}/params.json"
lk = open(path + ".lock", "w")
fcntl.flock(lk, fcntl.LOCK_EX)
P = json.load(open(path))

us_don = dict(P["US"]["don"])
P["US"].setdefault("y2026", {})["don"] = {
    "capProfitBp": 1000, "floorProfitBp": 100,
    "statute": "IRC § 170 (b) (2) (A) as amended by P.L. 119-21 § 70426 (corporations: contributions allowed only to "
               "the extent they exceed 1 % and do not exceed 10 % of taxable income before the deduction; taxable years "
               "beginning after 31 December 2025)"}

fr = P["FR"]["don"]
fr.update({"creditTiers": [[2000000, 6000], [-1, 4000]], "creditBaseCapTurnoverBp": 50, "creditBaseCapAbs": 20000,
           "statute": "CGI art. 238 bis 1 et 2 (réduction d'impôt de 60 % de la fraction des versements jusqu'à EUR 2 "
                      "millions et 40 % au-delà; versements retenus dans la limite de EUR 20 000 ou 5 pour mille du "
                      "chiffre d'affaires lorsque ce montant est plus élevé; dons non déduits; the 60 % rate kept above "
                      "EUR 2 million for bodies giving free meals, care or housing to persons in difficulty and the "
                      "five-year carry-forward of the excess are not modelled)"})

nl = P["NL"]["reit"]
nl.update({"noDomesticProperty": True,
           "statute": "Wet Vpb 1969 art. 28 (fiscale beleggingsinstelling: tarief 0 %; lid 2 onderdeel a: het lichaam "
                      "belegt niet in in Nederland gelegen onroerende zaken (art. 17a onderdeel a), from 1 January 2025; "
                      "onderdeel c: de voor uitdeling beschikbare winst binnen acht maanden uitgedeeld)"})

se = P["SE"]["gain"]
se.update({"listedTiers": [[1000, -1, 365, 10000]], "unlistedTiers": [[0, -1, 0, 10000]],
           "statute": "IL 25 a kap. 5-6 §§ with 24 kap. 32-33 §§ (näringsbetingade andelar held as capital assets: an "
                      "unlisted share at any stake, a listed share with at least 10 % of the votes; the gain on a listed "
                      "share is exempt only if it was näringsbetingad for one year before the sale; gains exempt; the "
                      "business-related holding of 33 § 3 not modelled)"})

dk = P["DK"]["gain"]
dk.update({"listedTiers": [[1000, -1, 0, 10000]], "unlistedTiers": [[0, -1, 0, 10000]],
           "statute": "ABL § 8 (1) with § 4 A (datterselskabsaktier: at least 10 %) and § 4 C (skattefri "
                      "porteføljeaktier: shares not admitted to trading on a regulated market or a multilateral trading "
                      "facility, held below 10 %); gains exempt (the 85 % listed-holdings test of § 4 C (4) not modelled)"})

tmp = path + ".tmp"
json.dump(P, open(tmp, "w"), indent=1, ensure_ascii=False)
os.replace(tmp, path)
print("params updated: US FR NL SE DK")
