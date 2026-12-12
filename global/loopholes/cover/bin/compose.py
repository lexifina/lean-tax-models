#!/usr/bin/env python3
"""cover composer: scenarios of several entities, countries and years (format cover/2) -> tax totals.

    python3 cover/bin/compose.py [--year 2026] [--jobs 4] [--lines] [--explain] < scenarios.jsonl > totals.jsonl

Each entity becomes one kernel `--global` line on its country's exe (the line's "year" picks the 2025 model or the
2026 key). Entity treatment comes from data/entity_treatment.json, overridden by data/requests.jsonl; flows between
entities follow data/flow_rules.json; cross-border flows take withholding from the source model, else data/wht.json,
capped by treaties, and relief from data/relief.json. Residence of companies and individuals: data/residence.json.
Usage and examples: cover/bin/README.md. Library use:

    sys.path.insert(0, "<cover>/bin"); import compose
    outs = compose.compose_all([scenario, ...], year=2026)
"""
import os, sys, json, subprocess, copy, argparse, re, fcntl
import collections, threading, select, atexit      # ENG40: live executables (off unless asked for)
import concurrent.futures as cf

VERSION = "cover-compose 2.2"
H = os.path.expanduser("~/cmp20")
G = f"{H}/global"
COVER = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA = f"{COVER}/data"
REGIONS = ["europe", "americas", "R4", "R5", "asiapac"]
FXFILE = os.path.join(os.path.dirname(COVER), "arbitrage", "loopB", "fx.json")
ALIAS = {"GB": "UK", "HK": "CN-HK", "MO": "CN-MO", "EL": "GR"}
ISO = {"UK": "GB", "CN-HK": "HK", "CN-MO": "MO"}
EU = {"AT", "BE", "BG", "HR", "CY", "CZ", "DK", "EE", "FI", "FR", "DE", "GR", "HU", "IE", "IT", "LV", "LT", "LU",
      "MT", "NL", "PL", "PT", "RO", "SK", "SI", "ES", "SE"}
EEA = EU | {"IS", "LI", "NO"}
CANON_KEYS = {"id", "year", "adults", "married", "children", "interest", "dividends", "capitalGains", "rentalIncome",
              "charitable", "pensionContributions", "cohabiting"}
TOP_LISTS = {"incomes", "assets", "disposals", "transfers", "purchases", "consumption", "property", "flows",
             "incomePayers", "importedGoods", "localGoods", "fxRates", "localRates", "date", "documents",
             "securitiesTrades", "gambling", "netWealth", "company"}
ENTITY_SKIP = {"id", "kind", "owners", "company", "incomes", "country", "treatment", "incorporatedIn", "managedIn",
               "incorporated", "principalPurpose", "beneficialOwner", "substance", "viewedAs", "peProfit"}
SCEN_STRUCT = {"id", "country", "year", "years", "household", "entities", "flows", "schema"}
FLOW_STRUCT = {"id", "from", "to", "kind", "amount", "asset", "person", "recipient"}
REC_LISTS = ("incomes", "disposals", "transfers", "purchases", "assets", "consumption")
# keys set on a source-country line by the composer itself (translation of the adult's residence)
SOURCE_SET = {"wages", "selfEmployment", "pension", "resident", "taxResident", "residenceCountry"}


# ---------------------------------------------------------------------------------------------- input registry
ENG44_EXTRA = {}     # ENG44: record -> {key: {"type", "readers"}} for the typed facts stated in this call


# ---------------------------------------------------------------------------------------------- ENG48: no waste
import pickle as _pickle
_ATOMS = frozenset((str, int, float, bool, type(None)))


class _NotTree(Exception):
    pass


def _dc_tree(v, seen):
    t = type(v)
    if t is dict:
        i = id(v)
        if i in seen:
            raise _NotTree()
        seen.add(i)
        out = {}
        for k, x in v.items():
            if type(k) is not str:
                raise _NotTree()
            out[k] = x if type(x) in _ATOMS else _dc_tree(x, seen)
        return out
    if t is list:
        i = id(v)
        if i in seen:
            raise _NotTree()
        seen.add(i)
        return [x if type(x) in _ATOMS else _dc_tree(x, seen) for x in v]
    raise _NotTree()


def _dc(v):
    """ENG48: copy.deepcopy for a tree of dicts (string keys) and lists with atomic leaves; anything else (another
    type, an object reached twice, a cycle) is handed to copy.deepcopy, so the result is always deepcopy's"""
    if type(v) in _ATOMS:
        return v
    try:
        return _dc_tree(v, set())
    except (_NotTree, RecursionError):
        return copy.deepcopy(v)


_REG_C = {}


def _reg_cached(path):
    """ENG48: the registry parsed once per state of the file (path, mtime, size, inode). Reg is only read."""
    try:
        st = os.stat(path)
        k = (path, st.st_mtime_ns, st.st_size, st.st_ino)
    except OSError:
        return Reg(path)
    r = _REG_C.get(k)
    if r is None:
        r = Reg(path)
        _REG_C.clear()
        _REG_C[k] = r
    return r


_DATA_C = {}


def _data_sig():
    sig = []
    with os.scandir(DATA) as it:
        for e in it:
            n = e.name
            if n.endswith((".json", ".jsonl")) and n not in ("meta.json", "probes.json"):
                st = e.stat()
                sig.append((n, st.st_mtime_ns, st.st_size, st.st_ino))
    sig.sort()
    return (tuple(sorted(PASS_OFF)), tuple(sig))


def data():
    """ENG48: the tables parsed once per state of the table files and of PASS_OFF; every call still gets its own
    objects (the parsed result is kept pickled and unpickled per call)"""
    try:
        k = _data_sig()
    except OSError:
        return _data_full()
    b = _DATA_C.get(k)
    if b is None:
        d = _data_full()
        try:
            b = _pickle.dumps(d, _pickle.HIGHEST_PROTOCOL)
        except Exception:
            return d
        _DATA_C.clear()
        _DATA_C[k] = b
        return d
    return _pickle.loads(b)


_MM = None      # ENG48: meta() entries of the _compose_core call in progress (None outside a call)


def meta(cc):
    mm = _MM
    if mm is None:
        return _meta_full(cc)
    try:
        return mm[cc]
    except KeyError:
        m = mm[cc] = _meta_full(cc)
        return m
    except TypeError:
        return _meta_full(cc)


class Reg:
    """the input registry (registry/inputs.jsonl), read fresh on every compose_all call: which keys each record has,
    their type, who reads them and the older keys a concept key replaces. Pass-through of scenario values to the
    kernel lines is driven by it: a key registered for a record reaches the record of the line built from it."""

    def __init__(self, path):
        self.rec = {}            # record -> {top-level key: {"types", "read_by", "by", "subsumes"}}
        self._subs = {}          # ENG48: record -> [(concept key, old key, value)]
        self.flow_asset = set()  # keys of a flow's `asset` read by the composer
        self.readers = {}        # ENG3: key -> models that read it (also rows that extend a key, which name no record)
        for r in _jsonl(path):
            rec, key = r.get("record"), str(r.get("key") or "")
            if key:
                self.readers.setdefault(key.split(".")[0].split("<")[0], set()).update(r.get("read_by") or [])
            if not rec or not key:
                continue
            top = key.split(".")[0].split("<")[0]
            if rec == "flow" and key.startswith("asset."):
                self.flow_asset.add(key.split(".")[1])
            e = self.rec.setdefault(rec, {}).setdefault(top, {"types": set(), "read_by": set(), "by": set(),
                                                              "subsumes": {}, "concept": False})
            if r.get("type"):
                e["types"].add(r["type"])
            e["read_by"] |= set(r.get("read_by") or [])
            if r.get("by"):
                e["by"].add(r["by"])
            if isinstance(r.get("subsumes"), dict):
                e["subsumes"].update(r["subsumes"])
            e["concept"] = e["concept"] or bool(r.get("concept"))
        fl = set(self.rec.get("flow", {}))
        self.flow_skip = FLOW_STRUCT | fl
        sc = self.rec.get("scenario", {})
        # scenario keys a model or the kernel reads (not those only the composer reads)
        self.scen_pass = {k for k, e in sc.items() if e["read_by"] - {"composer"}} - SCEN_STRUCT
        # an adult's residence: the composer's residence inputs, the cross-border and time concepts read on the
        # adult (all relative to the country of residence) and the keys they replace
        ad = self.rec.get("adult", {})
        res = {k for k, e in ad.items() if e["read_by"] == {"composer"}} | SOURCE_SET
        for k, e in ad.items():
            if e["concept"] and "CXX" in e["by"]:
                res.add(k)
                res |= set(e["subsumes"])
        self.residence_keys = res
        # ENG44: the typed facts of the scenarios being composed (empty unless a scenario states `typedFacts`)
        for rec44, keys44 in ENG44_EXTRA.items():
            for k44, e44 in keys44.items():
                if k44 not in self.rec.get(rec44, {}):
                    self.rec.setdefault(rec44, {})[k44] = {"types": {e44["type"]}, "read_by": set(e44["readers"]),
                                                           "by": {"ENG44"}, "subsumes": {}, "concept": False}
                self.readers.setdefault(k44, set()).update(e44["readers"])

    def has(self, rec, k):
        return k in self.rec.get(rec, {})

    def amount(self, rec, k):
        return "amount" in self.rec.get(rec, {}).get(k, {}).get("types", ())

    def attrs(self, rec, srcs):
        """the values of `srcs` (pairs (dict, is_flow)) registered for record `rec`, for a record the composer builds
        from a flow; a composer key of the flow (or of its asset) that a concept key of `rec` replaces is translated
        into the concept key (asset `acquired` -> disposals `acquisitionDate`)"""
        keys = self.rec.get(rec, {})
        out = {}
        for s, is_flow in srcs:
            if not isinstance(s, dict):
                continue
            for k, v in s.items():
                if (is_flow and k in self.flow_skip) or k not in keys or k.startswith("_"):
                    continue
                out.setdefault(k, _dc(v))
        subs = self._subs.get(rec)
        if subs is None:
            subs = self._subs[rec] = [(c, old, val) for c, e in keys.items() for old, val in e["subsumes"].items()]
        for c, old, val in subs:
            for s, is_flow in srcs:
                if not isinstance(s, dict) or old not in s or c in out:
                    continue
                if old not in (self.rec.get("flow", {}) if is_flow else self.flow_asset):
                    continue
                out[c] = _dc(s[old]) if val is True else val
        return out


REG = None          # the registry of the current compose_all call
PASS_OFF = {x13.strip() for x13 in os.environ.get("COVER_PASS_OFF", "").split(",") if x13.strip()}
# ^ ENG13: read at import too (was set() until main ran).  COVER_PASS_OFF: pass-through groups switched off (compat checks only; "all" = composer 2.1)


def off(group):
    return "all" in PASS_OFF or group in PASS_OFF


def law_as_of(sc):
    """the date the composer's dated rules are read on: `lawAsOf` (which also goes to every line); else the day
    before `lawBefore`; else 31 December before the year of `law: "pre-<year>"` (these two date the composer's
    rules only); None when the scenario gives none"""
    if sc.get("lawAsOf"):
        return str(sc["lawAsOf"])[:10]
    lb = sc.get("lawBefore")
    law = str(sc.get("law") or "")
    if not lb and law.startswith("pre-") and law[4:8].isdigit():
        lb = f"{law[4:8]}-01-01"
    if lb:
        import datetime
        return (datetime.date.fromisoformat(str(lb)[:10]) - datetime.timedelta(days=1)).isoformat()
    return None


def cc_norm(cc):
    cc = str(cc or "").upper()
    return ALIAS.get(cc, cc)


def iso(cc):
    return ISO.get(cc, cc)


def _load(p, d):
    try:
        with open(p) as f:
            return json.load(f)
    except Exception:
        return d


def _jsonl(p):
    out = []
    try:
        with open(p) as f:
            for l in f:
                l = l.strip()
                if l:
                    try:
                        out.append(json.loads(l))
                    except Exception:
                        pass
    except Exception:
        pass
    return out


FX = _load(FXFILE, {})


def _data_full():
    """the data files, read fresh on every compose_all call (requests apply as soon as they are appended)"""
    d = {k: _load(f"{DATA}/{f}.json", {}) for k, f in
         [("treat", "entity_treatment"), ("rules", "flow_rules"), ("wht", "wht"), ("relief", "relief"),
          ("res", "residence"), ("nocit", "no_cit"), ("vatp", "vat_place"), ("x", "xrules")]}
    d["twht"] = _load(f"{DATA}/treaty_wht.json", {})     # ENG2 patch 1: per-pair treaty caps
    if off("eng8t") and os.path.exists(f"{DATA}/treaty_wht.preENG8.json"):      # ENG8: the table before its rebuild
        d["twht"] = _load(f"{DATA}/treaty_wht.preENG8.json", {})
        for v8 in d["wht"].values():
            for e8 in ((v8.get("treaties") or {}).values() if isinstance(v8, dict) else []):
                for x8 in (e8 if isinstance(e8, list) else [e8]):
                    if isinstance(x8, dict) and isinstance(x8.get("eng8tBefore"), dict):
                        for k8, b8 in x8["eng8tBefore"].items():
                            if b8 is None:
                                x8.pop(k8, None)
                            else:
                                x8[k8] = b8
    d["epc"] = _load(f"{DATA}/employer_pension_caps.json", {})
    d["ilr"] = _load(f"{DATA}/interest_limits.json", {})  # ENG2 patch 2: interest limitation parameters
    d["cfc2"] = _load(f"{DATA}/cfc_rules.json", {})       # ENG2 patch 3: CFC parameters
    d["cx"] = _load(f"{DATA}/company_exit.json", {})      # ENG2 patch 5: company exit charge
    d["grp"] = _load(f"{DATA}/group_relief.json", {})     # ENG3 patch 6: group and consortium relief
    d["loss"] = _load(f"{DATA}/loss_rules.json", {})      # ENG4 patch 1: losses across years
    d["imp"] = _load(f"{DATA}/imputation.json", {})       # ENG4 patch 1: imputation and franking credits
    if off("eng3v"):      # ENG3: the rows as they were before the statute verifiers' corrections
        for tab in (d["ilr"].get("rules") or {}, d["cfc2"].get("rules") or {}, d["cx"].get("rules") or {},
                    d["x"].get("cfc") or {}):
            for rs in tab.values():
                for r in (rs if isinstance(rs, list) else [rs]):
                    if isinstance(r, dict) and isinstance(r.get("eng3Before"), dict):
                        for k, v in r["eng3Before"].items():
                            if v is None:
                                r.pop(k, None)
                            else:
                                r[k] = v
    if off("eng4v"):      # ENG4 patch 3: xrules.json individual sections before the verifiers' corrections
        for sec in ("exitOnMove", "inheritanceNexus", "successorBasis", "donationInKind", "royaltyIndividual"):
            for rs in (d["x"].get(sec) or {}).values():
                for r in (rs if isinstance(rs, list) else [rs]):
                    if isinstance(r, dict) and isinstance(r.get("eng4Before"), dict):
                        for k, v in r["eng4Before"].items():
                            if v is None:
                                r.pop(k, None)
                            else:
                                r[k] = v
    if off("eng7v"):      # ENG7: the tables as they were before ENG7 applied the statute verifiers' verdicts
        tabs7 = [d["ilr"].get("rules") or {}, d["cfc2"].get("rules") or {}, d["cx"].get("rules") or {},
                 d["x"].get("cfc") or {}]
        tabs7 += [d["x"].get(sec) or {} for sec in ("exitOnMove", "inheritanceNexus", "successorBasis",
                                                    "donationInKind", "royaltyIndividual", "interestLimitation")]
        for tab in tabs7:
            for cc7, rs in list(tab.items()):
                if isinstance(rs, list):
                    rs[:] = [r for r in rs if not (isinstance(r, dict) and r.get("addedBy") == "eng7v")]
                for r in (rs if isinstance(rs, list) else [rs]):
                    if isinstance(r, dict) and isinstance(r.get("eng7Before"), dict):
                        for k, v in r["eng7Before"].items():
                            if v is None:
                                r.pop(k, None)
                            else:
                                r[k] = v
        for cc7 in [c7 for c7, rs in (d["ilr"].get("rules") or {}).items() if rs == []]:
            d["ilr"]["rules"].pop(cc7)
    for sw8 in ("eng8p", "eng8v"):      # ENG8: rows added or changed by ENG8 (pension limits; statute verdicts)
        if not off(sw8):
            continue
        if sw8 == "eng8p":
            tabs8 = [d["epc"].get("generalLimits") or {}]
        else:
            tabs8 = [d["ilr"].get("rules") or {}, d["cfc2"].get("rules") or {}, d["cx"].get("rules") or {},
                     d["x"].get("cfc") or {}]
            tabs8 += [d["x"].get(sec) or {} for sec in ("exitOnMove", "inheritanceNexus", "successorBasis",
                                                        "donationInKind", "royaltyIndividual", "interestLimitation")]
        for tab in tabs8:
            for cc8, rs in list(tab.items()):
                if isinstance(rs, list):
                    n8 = len(rs)
                    rs[:] = [r for r in rs if not (isinstance(r, dict) and r.get("addedBy") == sw8)]
                    if n8 and not rs:
                        tab.pop(cc8)
                        continue
                for r in (rs if isinstance(rs, list) else [rs]):
                    if isinstance(r, dict) and isinstance(r.get(sw8 + "Before"), dict):
                        for k, v in r[sw8 + "Before"].items():
                            if v is None:
                                r.pop(k, None)
                            else:
                                r[k] = v
    for sw9, tabs9 in (("eng9p", [d["epc"].get("generalLimits") or {}]), ("eng9t", [d["twht"].get("rows") or {}]),
                       ("eng9o", [d["ilr"].get("rules") or {}])):      # ENG9: rows added or changed by ENG9
        if not off(sw9):
            continue
        for tab in tabs9:
            for cc9, rs in list(tab.items()):
                if isinstance(rs, dict):
                    if rs.get("addedBy") == sw9:
                        tab.pop(cc9)
                        continue
                    rl9 = [rs]
                elif isinstance(rs, list):
                    n9 = len(rs)
                    rs[:] = [r for r in rs if not (isinstance(r, dict) and r.get("addedBy") == sw9)]
                    if n9 and not rs:
                        tab.pop(cc9)
                        continue
                    rl9 = rs
                else:
                    rl9 = []
                for r in rl9:
                    if isinstance(r, dict) and isinstance(r.get(sw9 + "Before"), dict):
                        for k, v in r[sw9 + "Before"].items():
                            if v is None:
                                r.pop(k, None)
                            else:
                                r[k] = v
    if off("eng14r"):      # ENG14: corrections of treaty rows of earlier builders (ENG14/treaty_corrections.jsonl)
        for r14 in (d["twht"].get("rows") or {}).values():
            for q14, v14 in (r14.get("eng14Corrected") or {}).items():
                if v14 is None:
                    r14.pop(q14, None)
                else:
                    r14[q14] = v14
    if off("eng14e") or off("eng14l"):      # ENG14: rows tabled by ENG14; rows that need the ledger key exceptLocal
        xe14 = d["x"].get("exitOnMove") or {}
        for k14 in [k for k, r in xe14.items() if isinstance(r, dict) and (
                (off("eng14e") and r.get("addedBy") == "eng14") or
                (off("eng14l") and any((r.get(s14) or {}).get("exceptLocal") for s14 in ("departure", "arrival"))))]:
            xe14.pop(k14)
    if off("eng14e"):
        cx14 = (d.get("cx") or {}).get("rules") or {}
        for k14 in list(cx14):
            cx14[k14] = [r for r in cx14[k14] if not (isinstance(r, dict) and r.get("addedBy") == "eng14")]
            if not cx14[k14]:
                cx14.pop(k14)
        pd14 = d["x"].get("privilegedDividend") or {}
        for k14 in [k for k, r in pd14.items() if isinstance(r, dict) and r.get("addedBy") == "eng14"]:
            pd14.pop(k14)
    if off("eng20r"):      # ENG20: rows tabled by ENG20 (addedBy "eng20": relief.json dividendExcludedCredit)
        rl20 = d.get("relief") or {}
        for k20 in list(rl20):
            e20 = rl20[k20].get("dividendExcludedCredit") if isinstance(rl20[k20], dict) else None
            if isinstance(e20, dict) and e20.get("addedBy") == "eng20":
                rl20[k20] = {a20: b20 for a20, b20 in rl20[k20].items() if a20 != "dividendExcludedCredit"}
                if not rl20[k20]:
                    rl20.pop(k20)
    if off("eng22r"):      # ENG22: rows tabled by ENG22 (addedBy "eng22": interest_limits, cfc_rules, group_relief)
        for tab22 in (d["ilr"].get("rules") or {}, d["cfc2"].get("rules") or {}, d["grp"].get("rules") or {}):
            for cc22 in list(tab22):
                if isinstance(tab22[cc22], list):
                    tab22[cc22][:] = [r for r in tab22[cc22] if not (isinstance(r, dict) and r.get("addedBy") == "eng22")]
                    if not tab22[cc22]:
                        tab22.pop(cc22)
    if off("eng23r"):      # ENG23: rows tabled by ENG23 (addedBy "eng23": interest_limits, cfc_rules, group_relief)
        for tab23 in (d["ilr"].get("rules") or {}, d["cfc2"].get("rules") or {}, d["grp"].get("rules") or {}):
            for cc23 in list(tab23):
                if isinstance(tab23[cc23], list):
                    tab23[cc23][:] = [r for r in tab23[cc23] if not (isinstance(r, dict) and r.get("addedBy") == "eng23")]
                    if not tab23[cc23]:
                        tab23.pop(cc23)
    if off("eng24r"):      # ENG24: rows tabled by ENG24 (addedBy "eng24": cfc_rules, group_relief)
        for tab24 in (d["cfc2"].get("rules") or {}, d["grp"].get("rules") or {}):
            for cc24 in list(tab24):
                if isinstance(tab24[cc24], list):
                    tab24[cc24][:] = [r for r in tab24[cc24] if not (isinstance(r, dict) and r.get("addedBy") == "eng24")]
                    if not tab24[cc24]:
                        tab24.pop(cc24)
    if off("eng44r"):      # ENG44: rows tabled by ENG44 (addedBy "eng44": interest_limits GT; cfc_rules AD, EC, MU)
        for tab44 in (d["ilr"].get("rules") or {}, d["cfc2"].get("rules") or {}, d["grp"].get("rules") or {}):
            for cc44 in list(tab44):
                if isinstance(tab44[cc44], list):
                    tab44[cc44][:] = [r for r in tab44[cc44] if not (isinstance(r, dict) and r.get("addedBy") == "eng44")]
                    if not tab44[cc44]:
                        tab44.pop(cc44)
    if off("eng45r"):      # ENG45: rows tabled by ENG45 (addedBy "eng45": loss_rules SL, ZW, GD, BN, PY, TO, MC, SM)
        tab45 = d["loss"].get("rules") or {}
        for cc45 in list(tab45):
            if isinstance(tab45[cc45], list):
                tab45[cc45][:] = [r for r in tab45[cc45] if not (isinstance(r, dict) and r.get("addedBy") == "eng45")]
                if not tab45[cc45]:
                    tab45.pop(cc45)
    if off("eng26r"):      # ENG26: rows tabled by ENG26 (addedBy "eng26": interest_limits BF, cfc_rules SK)
        for tab26 in (d["ilr"].get("rules") or {}, d["cfc2"].get("rules") or {}, d["grp"].get("rules") or {}):
            for cc26 in list(tab26):
                if isinstance(tab26[cc26], list):
                    tab26[cc26][:] = [r for r in tab26[cc26] if not (isinstance(r, dict) and r.get("addedBy") == "eng26")]
                    if not tab26[cc26]:
                        tab26.pop(cc26)
    if off("eng33c"):      # ENG33: a row whose only sanction is the charge (deductionKept) is not read as a denial
        tab33c = d["ilr"].get("rules") or {}
        for cc33 in list(tab33c):
            if isinstance(tab33c[cc33], list):
                tab33c[cc33][:] = [r for r in tab33c[cc33] if not (isinstance(r, dict) and isinstance(
                    r.get("chargeOnDenied"), dict) and r["chargeOnDenied"].get("deductionKept"))]
                if not tab33c[cc33]:
                    tab33c.pop(cc33)
    if off("eng34r"):      # ENG34: rows tabled by ENG34 (addedBy "eng34": company_exit SE; group_relief PT, TW)
        for tab34 in ((d.get("cx") or {}).get("rules") or {}, d["grp"].get("rules") or {}):
            for cc34 in list(tab34):
                if isinstance(tab34[cc34], list):
                    tab34[cc34][:] = [r for r in tab34[cc34] if not (isinstance(r, dict) and r.get("addedBy") == "eng34")]
                    if not tab34[cc34]:
                        tab34.pop(cc34)
    if off("eng33r"):      # ENG33: rows tabled by ENG33 (addedBy "eng33": interest_limits, company_exit, group_relief)
        for tab33 in (d["ilr"].get("rules") or {}, (d.get("cx") or {}).get("rules") or {}, d["grp"].get("rules") or {}):
            for cc33 in list(tab33):
                if isinstance(tab33[cc33], list):
                    tab33[cc33][:] = [r for r in tab33[cc33] if not (isinstance(r, dict) and r.get("addedBy") == "eng33")]
                    if not tab33[cc33]:
                        tab33.pop(cc33)
    if off("eng31r"):      # ENG31: rows tabled by ENG31 (addedBy "eng31": group_relief IS, BB, AD, MX)
        tab31 = d["grp"].get("rules") or {}
        for cc31 in list(tab31):
            if isinstance(tab31[cc31], list):
                tab31[cc31][:] = [r for r in tab31[cc31] if not (isinstance(r, dict) and r.get("addedBy") == "eng31")]
                if not tab31[cc31]:
                    tab31.pop(cc31)
    if off("eng25r"):      # ENG25: rows tabled by ENG25 (addedBy "eng25": interest_limits, cfc_rules, group_relief)
        for tab25 in (d["ilr"].get("rules") or {}, d["cfc2"].get("rules") or {}, d["grp"].get("rules") or {}):
            for cc25 in list(tab25):
                if isinstance(tab25[cc25], list):
                    tab25[cc25][:] = [r for r in tab25[cc25] if not (isinstance(r, dict) and r.get("addedBy") == "eng25")]
                    if not tab25[cc25]:
                        tab25.pop(cc25)
    if off("eng13e"):      # ENG13: exit rows tabled by ENG13 (xrules exitOnMove, company_exit.json)
        xe13 = d["x"].get("exitOnMove") or {}
        for k13 in [k for k, r in xe13.items() if isinstance(r, dict) and r.get("addedBy") == "eng13"]:
            xe13.pop(k13)
        cx13 = (d.get("cx") or {}).get("rules") or {}
        for k13 in list(cx13):
            cx13[k13] = [r for r in cx13[k13] if not (isinstance(r, dict) and r.get("addedBy") == "eng13")]
            if not cx13[k13]:
                cx13.pop(k13)
    if off("eng10t"):      # ENG10: treaty rows and kinds loaded from the collectors' xt6+ records (load_treaty10.py)
        tw10 = d["twht"].get("rows") or {}
        for k10, r10 in list(tw10.items()):
            if isinstance(r10, dict):
                if r10.get("addedBy") == "eng10t":
                    tw10.pop(k10)
                else:
                    for q10 in r10.get("eng10tAdded") or []:
                        r10.pop(q10, None)
    if off("eng43t"):      # ENG43: reload 52, new pairs (eng43Added) and new kinds (eng43Kinds) from quoted records
        tw43 = d["twht"].get("rows") or {}
        for k43, r43 in list(tw43.items()):
            if isinstance(r43, dict):
                if r43.get("eng43Added"):
                    tw43.pop(k43)
                else:
                    for q43 in r43.get("eng43Kinds") or []:
                        r43.pop(q43, None)
    for r in _jsonl(f"{DATA}/requests.jsonl"):
        cc, kind, t = cc_norm(r.get("cc") or r.get("country")), r.get("kind"), r.get("treatment")
        if cc and kind and t in ("opaque", "transparent", "exempt", "model", "pe"):
            d["treat"].setdefault(cc, {})[kind] = t
        if cc and kind and r.get("entityKind"):
            d["treat"].setdefault("entityKindAs", {}).setdefault(cc, {})[kind] = r["entityKind"]
    return d


# ---------------------------------------------------------------------------------------------- exes and meta
def exes():
    out = {}
    for r in REGIONS:
        d = f"{G}/{r}"
        if not os.path.isdir(d):
            continue
        for sub in sorted(os.listdir(d)):
            if not re.fullmatch(r"[a-z]{2}(-[a-z]{2})?", sub):
                continue
            b = f"{d}/{sub}/lean/.lake/build/bin/{sub.replace('-', '')}global"
            if os.path.isfile(b) and os.access(b, os.X_OK):
                out[sub.upper()] = b
    return out


_EXES = None
_META = None
META_FILE = f"{DATA}/meta.json"
PROBE_FILE = f"{DATA}/probes.json"
LOCK = f"{DATA}/.cache.lock"
_CD = os.environ.get("COVER_CACHE_DIR")      # ENG4 patch 4: a private cache folder for this run
if _CD:
    _CD = os.path.abspath(os.path.expanduser(_CD))
    os.makedirs(_CD, exist_ok=True)
    for _f in ("meta.json", "probes.json"):
        if not os.path.exists(f"{_CD}/{_f}") and os.path.exists(f"{DATA}/{_f}"):
            with open(f"{DATA}/{_f}") as _a, open(f"{_CD}/{_f}", "w") as _b:
                _b.write(_a.read())
    META_FILE, PROBE_FILE, LOCK = f"{_CD}/meta.json", f"{_CD}/probes.json", f"{_CD}/.cache.lock"


def _save_merge(path, upd):
    """merge `upd` into a shared JSON cache under a lock (several reviewers run the composer at once)"""
    if os.environ.get("COVER_CACHE_READONLY"):      # ENG2 patch 6: comparisons with scratch exes leave the caches alone
        return
    try:
        with open(LOCK, "a") as lk:
            fcntl.flock(lk, fcntl.LOCK_EX)
            cur = _load(path, {})
            cur.update(upd)
            tmp = f"{path}.{os.getpid()}.tmp"
            with open(tmp, "w") as f:
                json.dump(cur, f, indent=0, sort_keys=True)
            os.replace(tmp, path)
    except Exception:
        pass


def exe_of(cc):
    global _EXES
    if _EXES is None:
        _EXES = exes()
    return _EXES.get(cc_norm(cc))


def _hh(Y, W, **kw):
    h = {"year": Y, "adults": [{"age": 45, "wages": W, "selfEmployment": 0, "pension": 0}], "married": False,
         "children": [], "interest": 0, "dividends": 0, "capitalGains": 0, "rentalIncome": 0, "charitable": 0,
         "pensionContributions": 0}
    h.update(kw)
    return h


# The currency of a country's scenario lines where it is not the one the executable's base (2025) model reports.
# Bulgaria adopted the euro on 1 January 2026 (Council Regulation (EU) 2025/1407 of 8 July 2025; ЗВЕРБ чл. 12-13:
# 1 EUR = 1,95583 BGN): Bulgarian amounts of a scenario are in EUR, like those of every other euro-area country.
LINE_CURRENCY = {"BG": "EUR"}


def _meta_full(cc):
    """{exe, mtime, years, currency, fx} for a country (cached in data/meta.json, refreshed when the exe changes)"""
    global _META
    cc = cc_norm(cc)
    if _META is None:
        _META = _load(META_FILE, {})
    exe = exe_of(cc)
    if not exe:
        return None
    mt = int(os.path.getmtime(exe))
    m = _META.get(cc)
    if m and m.get("exe") == exe and m.get("mtime") == mt and m.get("currency") and \
            m.get("currency") == LINE_CURRENCY.get(cc, m.get("currency")):
        return m
    # ENG40: the same executable under another path (a frozen tree, a bundle: same file name, same mtime) is not
    # probed again; the entry is what the probe would give: this path, the cached years and currency, and the rate
    # of the currency table now loaded. Kept in memory only (the cache file keeps its own path).
    if m and m.get("mtime") == mt and m.get("currency") and "yearsError" not in m and m.get("years") and \
            os.path.basename(str(m.get("exe") or "")) == os.path.basename(exe):
        _c40 = LINE_CURRENCY.get(cc, m["currency"])
        m = {"exe": exe, "mtime": mt, "years": list(m["years"]), "currency": _c40, "fx": FX.get(_c40 or "")}
        _META[cc] = m
        return m
    m = {"exe": exe, "mtime": mt, "years": [2025], "currency": None}
    try:
        r = subprocess.run([exe, "--global", "--years"], stdin=subprocess.DEVNULL, capture_output=True, text=True,
                           timeout=120)
        y = json.loads(r.stdout.splitlines()[0])
        m["years"] = sorted(int(v) for v in y.get("years", [2025]))
    except Exception as ex:
        m["yearsError"] = str(ex)[:120]
    for args in (["--global", "--version"], ["--version"]):
        try:
            r = subprocess.run([exe, *args], stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=60)
            m["currency"] = json.loads(r.stdout.splitlines()[0]).get("currency")
            if m["currency"]:
                break
        except Exception:
            pass
    if not m.get("currency"):
        o = run_exe(exe, [{"id": "v", "schema": "global/2.0", "entity": "household", "year": m["years"][-1],
                           "household": _hh(m["years"][-1], 1000)}])[0]
        m["currency"] = o.get("currency")
    if m.get("currency"):
        m["currency"] = LINE_CURRENCY.get(cc, m["currency"])
    m["fx"] = FX.get(m.get("currency") or "")
    _META[cc] = m
    _save_merge(META_FILE, {cc: m})
    return m


def year_key(cc, Y):
    m = meta(cc)
    ys = (m or {}).get("years") or [2025]
    if Y in ys:
        return Y, None
    lower = [y for y in ys if y <= Y]
    k = max(lower) if lower else min(ys)
    return k, f"{cc}: no {Y} key; the {k} key was used"


_NOCIT = None


def cur_of(cc):
    """the currency of a country's lines (its model's; data/no_cit.json's for a jurisdiction without a model)"""
    global _NOCIT
    m = meta(cc) if cc else None
    if m and m.get("currency"):
        return m["currency"]
    if _NOCIT is None:
        _NOCIT = _load(f"{DATA}/no_cit.json", {})
    e = _NOCIT.get(cc_norm(cc or ""))
    if isinstance(e, list):
        e = e[0] if e else None
    return (e or {}).get("currency") if isinstance(e, dict) else None


def cv(x, from_cc, to_cc):
    """convert an amount between two countries' currencies at the 2025 average rates (fx.json, units per USD)"""
    a, b = cur_of(from_cc), cur_of(to_cc)
    if not a or not b or a == b or not FX.get(a) or not FX.get(b):
        return int(x)
    return int(round(x / FX[a] * FX[b]))


def to_usd(cc, x, cur=None):
    fx = FX.get(cur) if cur else (meta(cc) or {}).get("fx")
    return round(x / fx, 2) if fx else None


def ref_wage(cc):
    try:
        sys.path.insert(0, f"{H}/tests/tools")
        import ft_common as F
        return int(float(F.scale_of(cc_norm(cc))))
    except Exception:
        fx = (meta(cc) or {}).get("fx") or 1.0
        return int(50000 * fx)


# ---------------------------------------------------------------------------------------------- running exes

# MF (2026-11-25): a year key that computes in another currency than the country's lines. Bulgaria adopted the euro
# on 1. 1. 2026 (ЗВЕРБ чл. 12-13: 1 EUR = 1,95583 BGN). Since 2 Dec 2026 every BG amount of a scenario (and
# data/meta.json) is in EUR (LINE_CURRENCY above), which is what the BG 2026 key computes in; the 2025 key still
# computes in lev. At the exe boundary each 2025 BG line's amounts (registry type "amount", plus the kernel's money
# fields) are converted to lev at the fixed rate and the output's amounts back to EUR.
KEY_CURRENCY = {("/europe/bg/lean/", 2025): (1 / 1.95583, "EUR")}
_AMT_KEYS = None


def _amount_keys():
    global _AMT_KEYS
    if _AMT_KEYS is None:
        ks = set()
        try:
            for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "registry", "inputs.jsonl")):
                j = json.loads(l)
                if j.get("type") == "amount":
                    ks.add(str(j.get("key", "")).split(".")[-1])
        except Exception:
            pass
        ks |= {"wages", "selfEmployment", "pension", "interest", "dividends", "capitalGains", "rentalIncome",
               "charitable", "pensionContributions", "amount", "value", "assessed", "proceeds", "cost", "costs",
               "price", "turnover", "profit", "payroll", "annualValue", "debt", "homeValue", "businessValue"}
        _AMT_KEYS = ks
    return _AMT_KEYS


def _scale_in(o, f):
    if isinstance(o, dict):
        r = {}
        for k, v in o.items():
            if k == "prior" and isinstance(v, list):
                r[k] = [[int(round(p[0] / f))] + list(p[1:]) if isinstance(p, list) and p else p for p in v]
            elif k in _amount_keys() and isinstance(v, (int, float)) and not isinstance(v, bool):
                r[k] = int(round(v / f))
            else:
                r[k] = _scale_in(v, f)
        return r
    if isinstance(o, list):
        return [_scale_in(x, f) for x in o]
    return o


_OUT_MONEY = ("base", "relieved", "gross", "credit", "due", "total", "net", "benefits", "tax")


def _scale_out(o, f):
    if not isinstance(o, dict):
        return o
    r = dict(o)
    for k in ("total", "net", "gross", "benefits"):
        if isinstance(r.get(k), (int, float)) and not isinstance(r.get(k), bool):
            r[k] = int(round(r[k] * f))
    for k in ("byOecd", "borne"):
        if isinstance(r.get(k), dict):
            r[k] = {a: (int(round(b * f)) if isinstance(b, (int, float)) and not isinstance(b, bool) else b) for a, b in r[k].items()}
    if isinstance(r.get("taxes"), list):
        r["taxes"] = [{a: (int(round(b * f)) if a in _OUT_MONEY and isinstance(b, (int, float)) and not isinstance(b, bool) else b)
                       for a, b in t.items()} if isinstance(t, dict) else t for t in r["taxes"]]
    r["keyCurrencyFactor"] = f
    r["keyCurrency"] = r.get("currency")
    return r


def _key_factor(exe, line):
    y = line.get("year") or (line.get("household") or {}).get("year") if isinstance(line, dict) else None
    for (frag, yy), f in KEY_CURRENCY.items():
        if frag in exe and y == yy:
            return f
    return None


def _scale_out_cur(o, fc):
    r = _scale_out(o, fc[0])
    r["currency"] = fc[1]
    return r


def run_exe(exe, lines, timeout=1800):
    """run kernel lines through one exe; one output per line (a line the exe rejects gets {"error"})"""
    if not lines:
        return []
    facs = [_key_factor(exe, l) for l in lines]
    if any(facs):
        outs = run_exe_plain(exe, [_scale_in(l, f[0]) if f else l for l, f in zip(lines, facs)], timeout)
        return [_scale_out_cur(o, f) if f and "error" not in o else o for o, f in zip(outs, facs)]
    return run_exe_plain(exe, lines, timeout)


_EXE_HANDLE = None      # ENG40: callable(exe, [line dict]) -> [output dict] in order, or None (= start the exe as before)


def set_exe_handle(fn):
    """ENG40: give the composer a persistent executable handle: fn(exe, lines) -> one output dict per line, in order,
    or None when it cannot answer (the composer then starts the executable as it always did). None switches it off.
    Returns the handle that was set before."""
    global _EXE_HANDLE
    old, _EXE_HANDLE = _EXE_HANDLE, fn
    return old


class LivePool:
    """ENG40: up to `cap` model executables kept alive (`stdbuf -oL exe --global`), fed all lines of a call in one
    write, one reply read per line. Anything unusual (a missing or split reply, an idle wait over `idle` seconds, a
    dead process) gives None, and the caller starts the executable the old way, so outputs are those of the old path."""

    def __init__(self, cap=16, idle=30.0):
        self.cap, self.idle = max(1, int(cap)), float(idle)
        self.p, self.busy, self.lock = collections.OrderedDict(), set(), threading.Lock()
        self.starts = self.calls = self.nlines = self.fallbacks = 0
        atexit.register(self.close)

    def _stop(self, p):
        for f in (p.stdin, p.stdout):
            try:
                f.close()
            except Exception:
                pass
        try:
            p.kill()
            p.wait(timeout=5)
        except Exception:
            pass

    def close(self):
        with self.lock:
            ps, self.p = list(self.p.values()), collections.OrderedDict()
        for p in ps:
            self._stop(p)

    def __call__(self, exe, lines):
        with self.lock:
            if exe in self.busy:
                return None
            self.busy.add(exe)
            p = self.p.pop(exe, None)
        ok = False
        try:
            if p is not None and p.poll() is not None:
                self._stop(p)
                p = None
            if p is None:
                p = subprocess.Popen(["stdbuf", "-oL", exe, "--global"], stdin=subprocess.PIPE,
                                     stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, bufsize=0)
                os.set_blocking(p.stdin.fileno(), False)
                self.starts += 1
            self.calls += 1
            self.nlines += len(lines)
            outs = self._talk(p, "".join(json.dumps(l) + "\n" for l in lines).encode(), len(lines))
            ok = outs is not None
            return outs
        except Exception:
            return None
        finally:
            old = []
            with self.lock:
                self.busy.discard(exe)
                if ok:
                    self.p[exe] = p
                    while len(self.p) > self.cap:
                        old.append(self.p.popitem(last=False)[1])
                else:
                    self.fallbacks += 1
            if not ok and p is not None:
                self._stop(p)
            for q in old:
                self._stop(q)

    def _talk(self, p, data, n):
        fi, fo = p.stdin.fileno(), p.stdout.fileno()
        buf, raw, pos = b"", [], 0
        while len(raw) < n:
            r, w, _ = select.select([fo], [fi] if pos < len(data) else [], [], self.idle)
            if not r and not w:
                return None
            if w:
                try:
                    pos += os.write(fi, data[pos:pos + 65536])
                except BlockingIOError:
                    pass
            if r:
                ch = os.read(fo, 1 << 16)
                if not ch:
                    return None
                buf += ch
                *full, buf = buf.split(b"\n")
                raw += [x for x in full if x.strip()]
        if len(raw) != n or buf.strip() or pos < len(data):
            return None
        outs = []
        for x in raw:
            s = x.decode()
            if len([y for y in s.splitlines() if y.strip()]) != 1:      # the old path would count it as several
                return None
            try:
                outs.append(json.loads(s))
            except Exception:
                outs.append({"error": "unparseable output"})
        return outs


def live(cap=16, idle=30.0):
    """ENG40: keep up to `cap` executables alive in this process (also: environment COVER_LIVE=<cap>)"""
    pool = LivePool(cap, idle)
    set_exe_handle(pool)
    return pool


def run_exe_plain(exe, lines, timeout=1800):
    if not lines:
        return []
    if _EXE_HANDLE is not None:
        try:
            outs = _EXE_HANDLE(exe, lines)
        except Exception:
            outs = None
        if outs is not None and len(outs) == len(lines) and all(isinstance(o, dict) for o in outs):
            return outs
    inp = "".join(json.dumps(l) + "\n" for l in lines)
    err = ""
    outs = []
    try:
        r = subprocess.run([exe, "--global"], input=inp, capture_output=True, text=True, timeout=timeout)
        for l in r.stdout.splitlines():
            if l.strip():
                try:
                    outs.append(json.loads(l))
                except Exception:
                    outs.append({"error": "unparseable output"})
        err = r.stderr[-200:]
    except Exception as ex:
        err = str(ex)[:200]
    if len(outs) == len(lines):
        return outs
    if len(lines) == 1:
        return [{"error": f"exe gave {len(outs)} outputs: {err}"}]
    return [o for l in lines for o in run_exe_plain(exe, [l], timeout)]


def run_batches(batches, jobs=4):
    """batches: {exe: [line]} -> {line id: output}; at most `jobs` exes at once (the build server is shared)"""
    res = {}

    def one(item):
        exe, ls = item
        return ls, run_exe(exe, ls)
    with cf.ThreadPoolExecutor(max(1, jobs)) as ex:
        for ls, outs in ex.map(one, list(batches.items())):
            for l, o in zip(ls, outs):
                res[l["id"]] = o
    return res


# ---------------------------------------------------------------------------------------------- probes
if os.environ.get("COVER_LIVE", "").isdigit() and int(os.environ["COVER_LIVE"]) > 0:      # ENG40
    live(int(os.environ["COVER_LIVE"]))

_PROBES = None


def _sig(o):
    return (o.get("total"), json.dumps(o.get("byOecd"), sort_keys=True),
            sorted((t.get("oecd"), t.get("tax"), t.get("due")) for t in o.get("taxes", []) or []))


def _itax(o, names=None):
    """income tax on the entity itself (1100/1200, bearer entity): what a foreign tax credit is set against;
    `names`: only the charges whose tax name starts with one of them (relief.json creditAgainst)"""
    return sum(int(t.get("due", 0)) for t in o.get("taxes", []) or []
               if t.get("oecd") in ("1100", "1200") and t.get("bearer", "entity") == "entity" and
               (not names or any(str(t.get("tax", "")).startswith(x) for x in names)))


def probe(cc, Y, what):
    """does the model read an input? 'inc:<kind>' (incomes record), 'incf:<kind>' (foreign incomes record),
    'credit:<kind>' (foreign record's withheld reduces the tax), 'disp' (a disposals record). Cached per exe build."""
    global _PROBES
    cc = cc_norm(cc)
    m = meta(cc)
    if not m:
        return False
    Y = year_key(cc, Y)[0]     # F3: a year without its own key is run on another key: ask that key
    if _PROBES is None:
        _PROBES = _load(PROBE_FILE, {})
    key = f"{cc}|{Y}|{what}|{m['mtime']}"
    if key in _PROBES:
        return _PROBES[key]
    W = ref_wage(cc)
    base = {"id": "p0", "schema": "global/2.0", "entity": "household", "year": Y, "household": _hh(Y, W)}
    lines = [base]
    if what.startswith(("inc:", "incf:", "credit:")):
        kind = what.split(":", 1)[1]
        f = not what.startswith("inc:")
        lines.append(dict(base, id="p1", incomes=[{"kind": kind, "amount": W, "person": 0, "foreign": f,
                                                   "withheld": 0}]))
        if what.startswith("credit:"):
            lines.append(dict(base, id="p2", incomes=[{"kind": kind, "amount": W, "person": 0, "foreign": True,
                                                       "withheld": W // 10}]))
    elif what == "disp":
        lines.append(dict(base, id="p1", disposals=[{"kind": "other", "proceeds": 2 * W, "cost": W,
                                                     "heldMonths": 30, "person": 0}]))
    elif what.startswith("disp:"):
        # F4: a model may read disposals of some kinds only (CN: unlisted shares and land; RU: priced classes); the
        # record is used when the model reacts to a record of this kind or to the generic one
        lines.append(dict(base, id="p1", disposals=[{"kind": what.split(":", 1)[1], "proceeds": 2 * W, "cost": W,
                                                     "heldMonths": 30, "person": 0}]))
    outs = run_exe(m["exe"], lines)
    if any("error" in o for o in outs):
        v = False
    elif what.startswith("credit:"):
        v = _sig(outs[0]) != _sig(outs[1]) and _itax(outs[2]) < _itax(outs[1])
    else:
        v = _sig(outs[0]) != _sig(outs[1])
    if what.startswith("disp:") and not v:
        v = probe(cc, Y, "disp")
    _PROBES[key] = v
    _save_merge(PROBE_FILE, {key: v})
    return v


# ---------------------------------------------------------------------------------------------- rules and data
def law_date(sc, Y, default):
    """the date the composer's dated rules are read on: 'lawAsOf'; else the day before 'lawBefore' (or 'law':
    'pre-<year>', meaning before 1 January of that year) when the scenario gives one; else `default`"""
    if off("scenario"):
        return law_as_of({k: sc.get(k) for k in ("lawBefore", "law")}) or default
    return law_as_of(sc) or default


def in_window(e, date):
    return (not e.get("from") or e["from"] <= date) and (not e.get("until") or date <= e["until"])


def treatment(D, cc, kind):
    if kind == "household":
        return "household"
    t = (D["treat"].get(cc) or {}).get(kind) or (D["treat"].get("*") or {}).get(kind)
    if t in ("opaque", "transparent", "exempt", "model", "pe"):
        return t
    return {"company": "opaque", "captive": "opaque", "branch": "pe", "partnership": "transparent",
            "llp": "transparent"}.get(kind, "model")


def rule(D, cc, kind, side):
    """flow rule: the country override, else the default (data/flow_rules.json)"""
    R = D["rules"]
    o = ((R.get("countries") or {}).get(cc) or {}).get(kind, {})
    d = (R.get("kinds") or {}).get(kind, {})
    return o.get(side, d.get(side))


PAYKIND = {"dividend": "dividend", "distribution": "dividend", "interest": "interest", "royalty": "royalty",
           "rent": "rent", "managementFee": "services", "commission": "services", "services": "services",
           "premium": "other", "buyback": "dividend", "liquidation": "dividend", "pensionContribution": "pension",
           "other": "other", "profitShare": "other"}
SOURCE_RUN_KINDS = {"salary", "bonus"}        # taxed by the source country on a non-resident's return
# A transparent entity's payment to one of its own partners for work (and, where the statute says so, for a loan or
# for letting an asset) is that partner's share of the profit, allocated to the partner ahead of the others: not a
# salary, fee or rent of the partner (a partner is not an employee of the firm). Default: kinds for work. DE: EStG
# s. 15 (1) sentence 1 no. 2 (payments for services, loans and letting of assets); AT: EStG 1988 s. 23 no. 2 (same).
# UK: ITTOIA 2005 s. 850 (the firm's profit shared among the partners); US: IRC s. 707 (c) (guaranteed payments,
# income from the partnership's business; payments under s. 707 (a), such as rent, keep their character).
PARTNER_WORK = {"salary", "bonus", "commission", "managementFee", "services", "premium", "profitShare"}
PARTNER_ALL = {"DE": PARTNER_WORK | {"interest", "rent", "royalty"}, "AT": PARTNER_WORK | {"interest", "rent", "royalty"}}


# ---- ENG41: an instrument two states classify differently (flow field `kindIn`: {"<CC>": "interest"|"dividend"}).
# The payer's state reads its own label (deduction, withholding), the recipient's state its own (character of the
# income). A state's label is honoured only if data/classification.json has a row for that state that allows it;
# without the field, or with PASS_OFF "eng41", the old path runs. Anti-hybrid rules: data/xrules.json `antihybrid`
# first, else the row's `antiHybrid` (same keys: deny, include, dividendDeductedTaxed, statute).
_ENG41 = {"mt": None, "d": {}}
ENG41_LABELS = ("interest", "dividend")


def _eng41_table():
    p = f"{DATA}/classification.json"
    try:
        m = os.path.getmtime(p)
    except OSError:
        return {}
    if _ENG41["mt"] != m:
        _ENG41["d"], _ENG41["mt"] = (_load(p, {}).get("countries") or {}), m
    return _ENG41["d"]


def _eng41_ah(cc, date=None):
    r = (_eng41_table().get(cc) or {}).get("antiHybrid") or {}
    if date and r.get("from") and str(date)[:10] < str(r["from"]) and not off("eng42"):
        return None                             # ENG42: the row's rule had not commenced
    return r if r.get("statute") and not r.get("notModelled") else None


def _eng42_test_ok(row, lab, base, f):
    """ENG42: would the state give label `lab` to an instrument whose legal form is `base`? True unless the row
    states a test (`test.form` = "legal": the legal form only; `test.<label>If`: facts the flow must carry)"""
    t = row.get("test") or {}
    if t.get("form") == "legal":
        return lab == base
    cond = t.get(lab + "If")
    if cond is not None:
        facts = f.get("facts") or {}
        return all(facts.get(c) is True for c in cond)
    return True


def _eng41_labels(f, P, R, kind, i, notes):
    """(payer state's label, recipient state's label) or (None, None): the old single label"""
    kx = f.get("kindIn")
    if off("eng41") or not isinstance(kx, dict) or P is None or R is None or P.cc == R.cc or \
            kind not in ("interest", "dividend", "distribution") or f.get("character") or \
            f.get("deductible") is not None or P.treat not in ("opaque", "model") or \
            R.treat not in ("opaque", "model"):
        if isinstance(kx, dict) and not off("eng41"):
            notes.append(f"flow {i}: kindIn not applied (needs two companies in two states, kind interest or "
                         f"dividend, no character or deductible given)")
        return None, None
    T, out = _eng41_table(), []
    if not off("eng42"):
        # ENG42: the field is refused whole unless the payer's state, the recipient's state and every state it names
        # have a row; and a label is refused where the state's row states a test the instrument does not meet
        base = "dividend" if kind == "distribution" else kind
        norow = sorted({c for c in [cc_norm(k) for k in kx] + [P.cc, R.cc] if not (T.get(c) or {}).get("instrument")})
        if norow:
            notes.append(f"flow {i}: kindIn refused: no row in classification.json for {', '.join(norow)} "
                         f"(single label kept)")
            return None, None
        for n in (P, R):
            lab = kx.get(n.cc, kx.get(iso(n.cc)))
            row = T[n.cc]["instrument"]
            if lab is not None and lab != base and not _eng42_test_ok(row, lab, base, f):
                notes.append(f"flow {i}: kindIn refused: {n.cc} would not label this instrument {lab} "
                             f"({str((row.get('test') or {}).get('statute'))[:110]})")
                return None, None
    for n in (P, R):
        lab = kx.get(n.cc, kx.get(iso(n.cc)))
        row = (T.get(n.cc) or {}).get("instrument") or {}
        if lab is None:
            lab = kind
        elif lab not in ENG41_LABELS or lab not in (row.get("labels") or []):
            notes.append(f"flow {i}: kindIn {n.cc}={lab} not applied: no row in classification.json allows it")
            lab = kind
        out.append(lab)
    if out[0] == out[1]:
        if out[0] == kind:
            return None, None
    notes.append(f"flow {i}: classified per state: {P.cc} (payer) {out[0]}, {R.cc} (recipient) {out[1]}")
    for n in (P, R):
        ah = (T.get(n.cc) or {}).get("antiHybrid") or {}
        if ah.get("notModelled"):
            notes.append(f"flow {i}: anti-hybrid rule not modelled: {n.cc}")
        if not off("eng42") and ah.get("fromNote"):
            notes.append(f"flow {i}: commencement date not held: {n.cc} ({str(ah['fromNote'])[:90]})")
        if not off("eng42") and n is P and ah.get("payerSideNotHeld"):
            notes.append(f"flow {i}: payer-side anti-hybrid provision not held: {n.cc} "
                         f"({str(ah['payerSideNotHeld'])[:90]})")
    return out[0], out[1]


def treaty(D, src, res, date, rate_kind=None):
    """the treaty entry between src (source) and res (residence) in force on `date`, or None"""
    W = D["wht"]
    for a, b in ((src, res), (res, src)):
        t = (((W.get(a) or {}).get("treaties") or {}).get(b))
        if t is None:
            continue
        ts = t if isinstance(t, list) else [t]
        for e in ts:
            # A rate-only record documents this withholding cap, not the other treaty articles.
            if in_window(e, date) and (a == src or not e.get("asymmetric")) and \
                    (not e.get("ratesOnly") or rate_kind in e):
                return e
    return None


def treaty_benefit_ok(t, recip):
    """treaty entitlement tests on the recipient entity: principal purpose test, limitation on benefits, beneficial
    ownership (inputs on the entity: principalPurpose, substance {expenditure, employees}, beneficialOwner)"""
    if not t:
        return False, None
    r = recip or {}
    if r.get("beneficialOwner") is False:
        return False, "recipient is not the beneficial owner"
    if t.get("ppt") and r.get("principalPurpose"):
        return False, f"principal purpose test ({t.get('ppt') if isinstance(t.get('ppt'), str) else 'treaty'})"
    lob = t.get("lob")
    if lob:
        sub = r.get("substance") or {}
        if "expenditureMin" in lob and int(sub.get("expenditure", 0)) < int(lob["expenditureMin"]) and \
                not sub.get("listed"):
            return False, f"limitation on benefits: expenditure below {lob['expenditureMin']} ({lob.get('statute', '')})"
        if "employeesMin" in lob and int(sub.get("employees", 0)) < int(lob["employeesMin"]):
            return False, f"limitation on benefits: employees below {lob['employeesMin']}"
    return True, None


def directive_cap(src, res, kind, to_company, stake_bp, date):
    if to_company and src in EU and res in EU and src != res:
        if kind == "dividend" and stake_bp >= 1000:
            return 0, "Directive 2011/96/EU art. 5 (parent holding >= 10 %)"
        if kind in ("interest", "royalty") and stake_bp >= 2500:
            return 0, "Directive 2003/49/EC art. 1 (associated companies, >= 25 %)"
    if to_company and {src, res} <= ({"CH"} | EU) and "CH" in (src, res) and src != res:
        if kind == "dividend" and stake_bp >= 2500:
            return 0, "EU-CH Agreement (2015) art. 9 (1) (parent holding >= 25 %, two years)"
        if kind in ("interest", "royalty") and stake_bp >= 2500:
            return 0, "EU-CH Agreement (2015) art. 9 (2) (associated companies >= 25 %)"
    return None, None


def twht_cap(D, src, res, kind, to_company, stake_bp, recip, in_wht, held=None, date=None):
    """ENG2 patch 1/1b: the cap of data/treaty_wht.json for the ordered pair or the reverse pair (reciprocal
    reading), a row from an authority's consolidated table before one from an unconsolidated treaty text; or the
    business-profits default for services; (None, None) when the table says nothing"""
    T = D.get("twht") or {}
    rows = T.get("rows") or {}
    k = "services" if kind in ("services", "other") else kind
    cands = [(rows.get(f"{src}>{res}"), False), (rows.get(f"{res}>{src}"), True)]
    cands = [(r, rev) for r, rev in cands if r is not None and not (
        rev and (r.get("oneWay") is True or (isinstance(r.get("oneWay"), list) and k in r["oneWay"] and
                                             not off("eng3t"))))]
    if date and not off("eng15y"):
        # ENG15 (eng15y): a row with a year split (eng10YearSplit) is read with the values of the payment's year
        y15, c15 = str(date)[:4], []
        for r15, rev15 in cands:
            sp15 = r15.get("eng10YearSplit")
            if isinstance(sp15, dict) and any(isinstance(v15, dict) and y15 in v15 for v15 in sp15.values()):
                r15 = dict(r15)
                for k15, v15 in sp15.items():
                    if isinstance(v15, dict) and y15 in v15:
                        if v15[y15] is None:
                            r15.pop(k15, None)
                        else:
                            r15[k15] = v15[y15]
            c15.append((r15, rev15))
        cands = c15
    if not cands and not in_wht:
        return None, None
    if (recip or {}).get("beneficialOwner") is False:
        return None, f"treaty {src}-{res} not available: recipient is not the beneficial owner"
    if not off("eng15p") and (recip or {}).get("principalPurpose"):
        # ENG15 (eng15p): a row that records the treaty's principal-purpose article denies the cap, as treaty_benefit_ok does
        pp15 = [r.get("ppt") for r, _ in cands if r.get("ppt")]
        if pp15:
            return None, (f"treaty {src}-{res} not available: principal purpose test "
                          f"({pp15[0] if isinstance(pp15[0], str) else 'treaty'})")
    cls16 = None
    if not off("eng16c"):
        # ENG16 (eng16c): a class of payment stated by the case selects the pair's class cap (rows' key `classes`)
        tf16 = (recip or {}).get("treatyFacts")
        cls16 = tf16.get("treatyClass") if isinstance(tf16, dict) else None
        if isinstance(cls16, str) and cls16:
            hv16 = [(r, rev) for r, rev in cands
                    if isinstance(((r.get("classes") or {}).get(k) or {}).get(cls16), int)]
            hv16.sort(key=lambda x: (bool(x[0].get("uncons")), x[1]))
            if hv16:
                r16, rev16 = hv16[0]
                return int(r16["classes"][k][cls16]), (
                    f"treaty {src}-{res} class {cls16} ({'reciprocal reading of ' + res + ' table; ' if rev16 else ''}"
                    f"owners' class records, treaty_wht.json)")
        else:
            cls16 = None
    have = [(r, rev) for r, rev in cands if r.get(k) is not None]
    have.sort(key=lambda x: (bool(x[0].get("uncons")), x[1]))
    if not have and k == "services" and cls16 == "technicalServiceRoyalty" and not off("eng17t"):
        # ENG17 (eng17t): the case states that the treaty's royalty article covers the fees: the row's royalty cap
        hv17 = [(r, rev) for r, rev in cands if isinstance(r.get("royalty"), int)]
        hv17.sort(key=lambda x: (bool(x[0].get("uncons")), x[1]))
        if hv17:
            r17, rev17 = hv17[0]
            return int(r17["royalty"]), (
                f"treaty {src}-{res}: fees for technical services under the royalty article, as the case states "
                f"({'reciprocal reading of ' + res + ' table; ' if rev17 else ''}royalty cap, treaty_wht.json)")
    if not have:
        if k == "services":
            sd = T.get("servicesDefault") or {}
            if sd.get("enabled") and iso(src) not in sd.get("exceptStates", []) and \
                    iso(res) not in sd.get("exceptStates", []):
                return 0, (f"treaty {src}-{res}: no fees article tabled, business profits (Model art. 7 (1)): "
                           f"no source tax")
        return None, None
    row, rev = have[0]
    cap = row.get(k)
    if isinstance(cap, dict):
        c = cap.get("portfolio")
        if to_company:
            for t13 in cap.get("tiers") or []:
                st, bp = t13[0], t13[1]
                cd13 = t13[2] if len(t13) > 2 and isinstance(t13[2], dict) else None
                if cd13 and not off("eng13c"):
                    # ENG13 (eng13c): a tier with a holding period or a strictly-above test; a holding period
                    # that the payment does not state is taken as met
                    if cd13.get("strictlyAbove") and stake_bp <= int(st):
                        continue
                    if cd13.get("minHeldDays") and held is not None and int(held) < int(cd13["minHeldDays"]):
                        continue
                elif cd13 and cd13.get("eng13new"):
                    continue
                if cd13 and (cd13.get("requires") or cd13.get("eng14new") or cd13.get("requiresStated")):
                    # ENG14 (eng14t): a tier with a condition that is not a holding period (subject to tax, the
                    # profits' own taxation, who owns the recipient ...): a fact of `treatyFacts` on the payment or
                    # the recipient; not stated = met, stated false = the tier is not granted
                    if off("eng14t"):
                        if cd13.get("eng14new"):
                            continue
                    else:
                        tf14 = (recip or {}).get("treatyFacts")
                        tf14 = tf14 if isinstance(tf14, dict) else {}
                        if any(tf14.get(q14) is False for q14 in cd13.get("requires") or []):
                            continue
                        if any(tf14.get(q14) is not True for q14 in cd13.get("requiresStated") or []):
                            continue      # patch 2: a qualification that must be stated (an amount invested)
                if stake_bp >= int(st) and (c is None or int(bp) < c):
                    c = int(bp)
            if (recip or {}).get("treatyConditionsMet") is True and not off("eng3t"):
                # ENG3: tiers with a requirement beyond the holding (e.g. an amount invested), stated as met
                for t_ in cap.get("conditionalTiers") or []:
                    if stake_bp >= int(t_[0]) and (c is None or int(t_[1]) < c):
                        c = int(t_[1])
        cap = c
    if cap is None:
        return None, None
    srcs = T.get("sources") or []
    u = next((srcs[x].get("url") for x in (row.get("src") or []) if 0 <= x < len(srcs)), "treaty_wht.json")
    return int(cap), (f"treaty {src}-{res} ({'class ' + cls16 + ' not tabled for the pair, general cap; ' if cls16 else ''}"
                      f"{'reciprocal reading of ' + res + ' table; ' if rev else ''}"
                      f"{'treaty text not consolidated with later protocols; ' if row.get('uncons') else ''}{u})")


def _eng5_fee_cap(D, src, res, kind, to_company, date, recip, facts):
    if off("eng5t") or kind not in ("services", "other") or not (facts or {}).get("treatyServiceScopeConfirmed"):
        return None
    rs = ((D.get("twht") or {}).get("feeRules") or {}).get(f"{src}>{res}")
    if not rs:
        return None
    rs = [r for r in rs if in_window(r, date)]
    if len(rs) != 1:
        raise ValueError("unverified treaty service year or overlapping treatments")
    r = rs[0]
    if facts.get("treatyServiceScopeConfirmed") is not True or not to_company or facts.get("treatyServiceCategory") not in r["categories"]:
        raise ValueError("unverified treaty service category or recipient scope")
    if (recip or {}).get("treatyConditionsMet") is not True or facts.get("serviceArmLengthConfirmed") is not True:
        raise ValueError("unverified treaty service entitlement or measured arm-length amount")
    if (recip or {}).get("beneficialOwner") is False:
        return None, "treaty service entitlement unavailable: recipient is not the beneficial owner"
    pe = facts.get("serviceConnectedToSourcePE")
    if pe not in (True, False) or type(pe) is not bool:
        raise ValueError("unverified treaty service connection to source permanent establishment")
    if pe:
        return None, f"{r['provision']}: source permanent establishment connection; ordinary source taxation"
    if src == "BR" and facts.get("sourceContractRegistrationConfirmed") is not True:
        raise ValueError("unverified source contract registration for treaty service payment")
    v = facts.get("treatyServiceVotingStakeBp")
    if type(v) is not int or not 0 <= v <= 10000:
        raise ValueError("unverified measured direct and indirect voting holding")
    if v >= int(r["maxExclusiveVotingBp"]):
        return None, f"{r['provision']}: voting holding removes the rate ceiling; ordinary source taxation"
    return int(r["rateBp"]), f"{r['provision']} ({r['source']['url']})"


def treaty_cap(D, src, res, kind, to_company, stake_bp, date, recip=None, directives=True, fee_facts=None,
               held=None):
    """the treaty (or EU directive) cap in bp on source tax, None when none applies
    (ENG2 patch 4: directives=False leaves the EU directives and the EU-CH agreement out)"""
    c, why = directive_cap(src, res, kind, to_company, stake_bp, date) if directives else (None, None)
    if c is not None:
        return c, why
    scoped = _eng5_fee_cap(D, src, res, kind, to_company, date, recip, fee_facts)
    if scoped is not None:
        return scoped
    t = treaty(D, src, res, date, rate_kind=kind)
    if t is not None and not off("eng19c") and not off("eng16c") and not off("eng2t"):
        # ENG19 (eng19c): a class of payment stated by the case (treatyFacts.treatyClass) selects the pair's class cap
        # (treaty_wht.json rows' key `classes`) ALSO when the base table (wht.json) holds a general rate for the pair.
        # Before, twht_cap was asked only when the base table had no rate of the kind, so the class caps of every pair
        # of the base table (all United States pairs among them) were never read. No class stated: unchanged.
        tf19 = (recip or {}).get("treatyFacts")
        cls19 = tf19.get("treatyClass") if isinstance(tf19, dict) else None
        tk19 = t.get(kind) if t.get(kind) is not None else (t.get("other") if kind in ("services", "other") else None)
        if isinstance(cls19, str) and cls19 and tk19 is not None:
            c19, w19 = twht_cap(D, src, res, kind, to_company, stake_bp, recip, True, held=held, date=date)
            if c19 is not None and w19 and f" class {cls19} (" in w19:
                ok19, why19 = treaty_benefit_ok(t, recip)
                if not ok19:
                    return None, f"treaty {src}-{res} not available: {why19}"
                return c19, w19
    if not off("eng2t"):
        # ENG2 patch 1: a pair or a kind that wht.json does not table is read from data/treaty_wht.json
        tk = None if t is None else (t.get(kind) if t.get(kind) is not None else
                                     (t.get("other") if kind in ("services", "other") else None))
        if tk is None:
            c2, w2 = twht_cap(D, src, res, kind, to_company, stake_bp, recip, t is not None, held=held, date=date)
            if c2 is not None or w2:
                return c2, w2
    if t is None:
        return None, None
    ok, why = treaty_benefit_ok(t, recip)
    if not ok:
        return None, f"treaty {src}-{res} not available: {why}"
    cap = t.get(kind)
    if cap is None and kind in ("services", "other"):
        cap = t.get("other")
    if isinstance(cap, dict):
        q = cap.get("qualifying")
        if cap.get("exemptStakeBp") is not None and to_company and stake_bp >= int(cap["exemptStakeBp"]):
            cap = cap.get("exempt", 0)
        elif q is not None and to_company and stake_bp >= int(cap.get("minStakeBp", 1000)):
            cap = q
        else:
            cap = cap.get("portfolio", cap.get("rate"))
    if cap is None:
        return None, None
    return int(cap), f"treaty {src}-{res} ({t.get('source', 'wht.json')})"


def domestic_wht(D, src, kind, to_company):
    s = D["wht"].get(src) or {}
    dom = (s.get("domestic") or {}).get(kind)
    if isinstance(dom, dict):
        dom = dom.get("company" if to_company else "individual", dom.get("rate"))
    if dom is None:
        return None, None
    return int(dom), f"{src} domestic withholding on {kind} {int(dom) / 100:g} % ({s.get('source', 'wht.json')})"


def treaty_exists(D, src, res, date):
    """XB-02: is there any treaty between the two states on `date`: a record of wht.json (a rates-only record too:
    it documents a cap of a treaty that exists) or a row of treaty_wht.json for the pair in either direction"""
    for a, b in ((src, res), (res, src)):
        t = (((D["wht"].get(a) or {}).get("treaties") or {}).get(b))
        for e in (t if isinstance(t, list) else [t] if t is not None else []):
            if not isinstance(e, dict) or in_window(e, date):
                return True
        if f"{a}>{b}" in ((D.get("twht") or {}).get("rows") or {}):
            return True
    return False


def relief_method(D, res, who, kind, fr, date):
    """credit | exemption | none | remittance, from data/relief.json (conditions: minStakeBp, sources, notSources,
    lowTaxBelowBp, from/until; 'else' when not met)"""
    R = D["relief"]
    cands = [((R.get(res) or {}).get(who) or {}).get(kind), ((R.get(res) or {}).get(who) or {}).get("*"),
             ((R.get("*") or {}).get(who) or {}).get(kind), ((R.get("*") or {}).get(who) or {}).get("*")]
    for c in cands:
        if c is None:
            continue
        while isinstance(c, list):
            c = next((e for e in c if in_window(e, date)), None)
            if c is None:
                break
        if c is None:
            continue
        if isinstance(c, dict) and "noTreaty" in c and "treaty" in fr and fr.get("src") and not off("xb02") and                 not treaty_exists(D, fr["src"], res, date):
            # XB-02 (2 Dec 2026): the rule of a residence state for an item from a state it has no treaty with
            # (only for flows that carry the treaty fact; items without it keep the main rule)
            c = c["noTreaty"]
        if isinstance(c, str):
            return c, None
        if c.get("method") == "remittance":
            fr["_remitRule"] = c.get("rule", "anyYear")
        ok = True
        if "minStakeBp" in c and int(fr.get("stakeBp", 0)) < int(c["minStakeBp"]):
            ok = False
        if "sources" in c and iso(fr.get("src")) not in c["sources"] and fr.get("src") not in c["sources"]:
            ok = False
        if "notSources" in c and (iso(fr.get("src")) in c["notSources"] or fr.get("src") in c["notSources"]):
            ok = False
        if c.get("treatyOnly") and not fr.get("treaty"):
            ok = False
        if not in_window(c, date):
            ok = False
        if ok and c.get("minHeldDays") is not None and not off("eng11d"):
            hd11 = (fr.get("pf") or {}).get("days")      # ENG11: a stated holding shorter than the statute's period
            if hd11 is not None and int(hd11) < int(c["minHeldDays"]):
                ok = False
        m = c.get("method", "credit") if ok else c.get("else", "credit")
        if not ok and isinstance(c.get("elseExemptRatio"), list) and not off("eng4d"):
            fr["_partExempt"] = c["elseExemptRatio"]      # ENG4 patch 6: part of the item is exempt
        elif ok and m == "exemption" and isinstance(c.get("exemptRatio"), list) and not off("eng11d"):
            # ENG11: the statute exempts a share of the item only (e.g. 95 %): the item stays on the line, the rest
            # is taxed as income (company_line, as for elseExemptRatio)
            fr["_partExempt"] = c["exemptRatio"]
            m = c.get("taxedPartMethod", "none")
        else:
            fr.pop("_partExempt", None)
        if m == "exemption" and c.get("modelDecides") and not off("eng3m") and fr.get("_modelTrigger"):
            # ENG3: the country model applies the statute's conditions to the item itself (holding period, tax at
            # source ...): the item stays on the line and the foreign tax is credited against what the model leaves
            m = "credit"
        return m, c.get("statute")
    return "credit", None


# ---------------------------------------------------------------------------------------------- residence
def company_rule(D, c, date, inc_date=None):
    rules = ((D["res"].get(c) or {}).get("company")) or [{"test": ["incorporation", "management"]}]
    for e in rules:
        if not in_window(e, date):
            continue
        if e.get("incorporatedBefore") and not (inc_date and inc_date < e["incorporatedBefore"]):
            continue
        return e
    return {"test": ["incorporation", "management"]}


def company_residence(D, inc, man, date, inc_date=None):
    """countries whose company-residence test the entity meets: incorporation and/or place of management
    (data/residence.json[cc].company: list of {from, until, incorporatedBefore, test: [incorporation, management]})"""
    out = []
    for c in dict.fromkeys([inc, man]):
        r = company_rule(D, c, date, inc_date)
        t = r.get("test", [])
        if ("incorporation" in t and inc == c) or ("management" in t and man == c):
            out.append((c, r.get("statute")))
    return out


def tie_breaker(D, a, b, date):
    t = treaty(D, a, b, date)
    if not t:
        return None
    return t.get("tieBreaker", "management")


def _eng11_tie(D, a, r, date, p, notes):
    """ENG11 (eng11tb): an adult resident in two states under their own tests. Where a treaty between the two is
    tabled (wht.json treaties or a treaty_wht.json row), the order of art. 4 (2) of the OECD Model is applied with
    the facts the scenario has: permanent home (`home`), habitual abode (more `days`), nationality. The centre of
    vital interests cannot be stated in a scenario. Undecided, more than two states, or no treaty tabled: the adult
    stays resident in each and the result is FLAGGED."""
    who = f"adult{p + 1}"
    if len(r) != 2:
        notes.append(f"FLAG dualResidenceUndecided: {who} is resident in {', '.join(r)} under their own tests: "
                     f"taxed as a resident in each")
        return r
    x, y = r
    rows = (D.get("twht") or {}).get("rows") or {}
    if not (treaty(D, x, y, date) or treaty(D, y, x, date) or rows.get(f"{x}>{y}") or rows.get(f"{y}>{x}")):
        notes.append(f"FLAG dualResidenceNoTreaty: {who} is resident in {x} and {y} under their own tests and no "
                     f"treaty between them is tabled: taxed as a resident in both")
        return r
    days = {cc_norm(k): int(v) for k, v in (a.get("days") or {}).items()}
    home = cc_norm(a["home"]) if a.get("home") else None
    nat = cc_norm(a["nationality"]) if a.get("nationality") else None
    win = how = None
    if home in r:
        win, how = home, "permanent home"
    elif days.get(x, 0) != days.get(y, 0):
        win = x if days.get(x, 0) > days.get(y, 0) else y
        how = "habitual abode (more days of presence; no permanent home stated)"
    elif nat in r:
        win, how = nat, "nationality"
    if win is None:
        notes.append(f"FLAG dualResidenceUndecided: {who} is resident in {x} and {y} under their own tests; the "
                     f"treaty tie-breaker is not decided by home, days or nationality (mutual agreement): taxed as "
                     f"a resident in both")
        return r
    notes.append(f"{who}: resident in {x} and {y} under their own tests; treaty {x}-{y} tie-breaker (OECD Model "
                 f"art. 4 (2) order): {how}: resident in {win} only")
    return [win]


def individual_residence(D, adult, Y):
    """an adult's residence: 'residence' if given, else the countries whose test the adult meets from 'days'
    ({cc: days present}), 'home' (permanent home) and 'nationality' (citizenship-based countries)"""
    if adult.get("residence"):
        return [cc_norm(adult["residence"])]
    days = {cc_norm(k): int(v) for k, v in (adult.get("days") or {}).items()}
    if not days and not adult.get("home"):
        return None
    out = []
    for c in set(days) | ({cc_norm(adult["home"])} if adult.get("home") else set()) | (
            {cc_norm(adult["nationality"])} if adult.get("nationality") else set()):
        rules = (D["res"].get(c) or {}).get("individual") or {"days": 183}
        if isinstance(rules, list):
            rules = next((e for e in rules if in_window(e, f"{Y}-12-31")), {"days": 183})
        if days.get(c, 0) >= int(rules.get("days", 183)):
            out.append(c)
        elif rules.get("home") and cc_norm(adult.get("home") or "") == c:
            out.append(c)
        elif rules.get("citizens") and cc_norm(adult.get("nationality") or "") == c:
            out.append(c)
    return sorted(set(out))


# ---------------------------------------------------------------------------------------------- cross-border rules
def xrule(D, section, cc, date):
    """the rule of data/xrules.json[section][cc] in force on date (EU members fall back to 'EU')"""
    s = (D["x"].get(section) or {})
    for key in ([cc] + (["EU"] if cc in EU else [])):
        rs = s.get(key)
        if rs is None:
            continue
        for r in (rs if isinstance(rs, list) else [rs]):
            if isinstance(r, dict) and in_window(r, date):
                return r
    return None


# XB-01 (2 Dec 2026): a payer state with its own list does not fall back to the EU Annex I list. France: the 75 %
# rates (CGI art. 119 bis 2, 125 A III, 182 B III, 187 2) and art. 238 A apply only to the states of the list of
# art. 238-0 A other than those listed under its 2 bis 2° (the EU list's other criteria). Arrete du 12 fevrier
# 2010 art. 1 as amended by the arretes of 18 April 2025 and 15 April 2026 (JORF 26 April 2026): Anguilla,
# Antigua-et-Barbuda, Iles Turques-et-Caiques, Vanuatu. Under 2 bis 2° only (no 75 %): Guam, US Virgin Islands,
# Palau, Panama, Russia, American Samoa; Fiji, Samoa, Trinidad and Tobago until 25 April 2026 (measures cease on
# publication, art. 238-0 A 3); Vietnam from 1 July 2026. Dates before 2026 keep the earlier behaviour (not re-read).
OWN_LISTS = {"FR": {"nonCooperative": [
    {"from": "2026-01-01", "states": ["AI", "AG", "TC", "VU"],
     "statute": "CGI art. 238-0 A 1, 2 and 2 bis 1°; arrêté du 12 février 2010 art. 1 (arrêtés des 18 avril 2025 "
                "et 15 avril 2026)"}]}}


def listed(D, payer_cc, res_cc, what, date):
    own = (OWN_LISTS.get(payer_cc) or {}).get(what)
    if own and not off("xb01") and any(in_window(r, date) for r in own):
        return any(in_window(r, date) and iso(res_cc) in r.get("states", []) for r in own)
    for key in [payer_cc] + (["EU"] if payer_cc in EU else []):
        for r in (((D["x"].get("lists") or {}).get(key) or {}).get(what) or []):
            if in_window(r, date) and iso(res_cc) in r.get("states", []):
                return True
    return False


def extra_entry(sc, eid, cc, cur, charge):
    """a charge of a country that no entity line books (sales tax, digital tax, estate tax, minimum tax...)"""
    sc.setdefault("_extra", []).append({"id": eid, "country": cc, "currency": cur, "charge": charge})


def pe_test(D, home, host, pres, date):
    """(is a PE, why): fixed place, dependent agent (MLI art. 12 between two adopters), construction (art. 14)"""
    P = D["x"].get("pe") or {}
    def both(art):
        a = P.get(art) or {}
        return all(c in a and a[c] <= date for c in (home, host))
    if pres.get("fixedPlace") and not pres.get("auxiliaryOnly"):
        return True, "fixed place of business (art. 5 (1))"
    if pres.get("concludesContractsInName"):
        return True, "dependent agent concluding contracts in the enterprise's name (art. 5 (5))"
    if pres.get("agent") in ("dependent", "commissionaire") and pres.get("principalRole"):
        if both("art12"):
            return True, "dependent agent playing the principal role (MLI art. 12)"
        return False, "agent contracting in its own name: no PE (art. 5 (5) unmodified between these states)"
    months = [int(x) for x in (pres.get("siteMonths") or [])]
    lim = int(P.get("constructionMonths", 12))
    if months:
        if max(months) >= lim:
            return True, f"construction site over {lim} months (art. 5 (3))"
        if both("art14") and sum(months) >= lim:
            return True, f"split contracts aggregated (MLI art. 14): {sum(months)} months"
        return False, f"each site under {lim} months"
    return False, "no fixed place and no dependent agent"


def estate_tax(D, cc, value, date):
    r = (((D["x"].get("situs") or {}).get(cc) or {}).get("estate") or {})
    if not r.get("rates"):
        return 0, r.get("statute")
    bands = r["rates"]
    t = 0
    for k, (lo, bp) in enumerate(bands):
        hi = bands[k + 1][0] if k + 1 < len(bands) else None
        if value > lo:
            t += ((min(value, hi) if hi is not None else value) - lo) * bp // 10000
    return max(0, t - int(r.get("creditAmount", 0))), r.get("statute")


# ---------------------------------------------------------------------------------------------- the graph
class Node:
    def __init__(self, nid, kind, cc, treat, spec):
        self.id, self.kind, self.cc, self.treat, self.spec = nid, kind, cc, treat, spec
        self.owners = []          # [(owner id, shareBp)]
        self.add = {}             # amounts added to fields (company: profit, turnover, ...; household aggregates)
        self.wages, self.se, self.pension = {}, {}, {}
        self.lists = {"incomes": [], "disposals": [], "transfers": [], "purchases": []}
        self.sales, self.inputs = [], []
        self.pay = []             # payments abroad
        self.foreign = []         # foreign inflows (residence side)
        self.src = []             # source runs (non-resident income taxed in its source country)
        self.ledger = []          # transparent entities: (char, amount, meta)
        self.notes = []
        self.zero = None          # a country without a model and without a corporate income tax: statute
        self.afields = {}         # person -> {adult field: amount} (owner landings such as partnershipShare)
        self.aflags = {}          # person -> {adult flag: value}
        self.ekind = kind         # the entityKind value a model reads
        self.owner_recs = {}
        self.cattrs = {}          # company keys given on flows this entity realises (amounts summed)
        self.fattrs = {}          # person -> adult keys given on flows to that adult (amounts summed)
        self.payers = []          # (aggregate, payer, payerResident) of each amount landed on interest/dividends
        self.pf = []              # ENG3: holding facts of inflows landed on a company (part_facts)

    def addv(self, k, v):
        self.add[k] = self.add.get(k, 0) + v

    def flow_attrs(self, rec, p, f):
        """keys of record `rec` ('company' or 'adult') given on flow `f` land on this entity (or its adult p):
        the entity's own value wins; amounts of several flows are summed"""
        if REG is None or off("flows") or not f:
            return
        a = REG.attrs(rec, [(f, True)])
        if not a:
            return
        tgt = self.cattrs if rec == "company" else self.fattrs.setdefault(p, {})
        for k, v in a.items():
            if REG.amount(rec, k) and isinstance(v, (int, float)) and not isinstance(v, bool):
                tgt[k] = tgt.get(k, 0) + int(v)
            else:
                tgt.setdefault(k, v)


def person_of(ref):
    m = re.fullmatch(r"adult(\d+)", str(ref))
    return int(m.group(1)) - 1 if m else 0


def nocit(D, cc, date, ent=None):
    """a jurisdiction without a model whose corporate income tax is nil (data/no_cit.json): (rate bp, statute)"""
    e = D["nocit"].get(cc)
    if not e:
        return None
    for r in (e if isinstance(e, list) else [e]):
        if not in_window(r, date):
            continue
        if r.get("groupRevenueEurMin") and int((ent or {}).get("groupRevenueEur", 0)) < int(r["groupRevenueEurMin"]):
            continue
        return int(r.get("rateBp", 0)), r.get("statute"), r.get("currency", "USD")
    return None


def build_nodes(D, sc, Y, notes):
    nodes, alias = {}, {}
    date = sc.get("residenceDate") or law_date(sc, Y, f"{Y}-12-31")
    hh = sc.get("household")
    if hh:
        inner = hh.get("household") if isinstance(hh.get("household"), dict) else hh
        ads = inner.get("adults") or [{}]
        res = []
        for p, a in enumerate(ads):
            r = individual_residence(D, a, Y)
            if r is None:
                r = [cc_norm(sc.get("country"))]
            if not r and a.get("nationality"):      # resident nowhere: a citizenship-based deeming rule?
                c = cc_norm(a["nationality"])
                ru = (D["res"].get(c) or {}).get("individual") or {}
                dn = ru.get("deemedIfNowhere") if isinstance(ru, dict) else None
                inc = sum(int(a.get(k, 0)) for k in ("wages", "selfEmployment", "pension", "otherIncome"))
                if dn and inc > int(dn.get("incomeMin", 0)):
                    r = [c]
                    notes.append(f"adult{p + 1}: resident nowhere else; deemed resident in {c} ({ru.get('statute')})")
            if len(r) > 1 and not off("eng11tb"):
                r = _eng11_tie(D, a, r, date, p, notes)
            res.append(r)
        if all(r == res[0] for r in res) and len(res[0]) == 1:
            n = Node("household", "household", res[0][0], "household", hh)
            nodes["household"] = n
            for p in range(len(ads)):
                alias[f"adult{p + 1}"] = ("household", p)
        else:   # adults resident in different countries (or in none, or in two): one line per adult and country
            for p, a in enumerate(ads):
                one = _dc(hh)
                tgt = one.get("household") if isinstance(one.get("household"), dict) else one
                tgt["adults"] = [a]
                tgt["married"] = False
                if p > 0:
                    for k in ("children", "interest", "dividends", "capitalGains", "rentalIncome", "charitable",
                              "pensionContributions"):
                        if k in tgt:
                            tgt[k] = [] if k == "children" else 0
                    for k in ("incomes", "disposals", "transfers", "purchases", "assets", "consumption", "property"):
                        one.pop(k, None)
                    if not off("split"):    # household amounts stay with the first adult, as the aggregates do
                        for k in [k for k in tgt if k not in CANON_KEYS and k not in TOP_LISTS and
                                  REG.amount("household", k) and not REG.has("adult", k)]:
                            tgt.pop(k, None)
                if not off("split"):        # records of an adult (their "person") go to that adult's line
                    for k in REC_LISTS:
                        if not isinstance(hh.get(k), list):
                            continue
                        recs = []
                        for r in hh[k]:
                            q = r.get("person") if isinstance(r, dict) else None
                            q = q if isinstance(q, int) and not isinstance(q, bool) and 0 < q < len(ads) else 0
                            if q == p:
                                r = _dc(r)
                                if p > 0:
                                    r["person"] = 0
                                recs.append(r)
                        if recs:
                            one[k] = recs
                        else:
                            one.pop(k, None)
                nid = f"adult{p + 1}"
                if not res[p]:
                    n = Node(nid, "household", cc_norm(sc.get("country")), "nowhere", one)
                    n.notes.append("resident nowhere under the residence tests given: only source taxation applies")
                    _eng6_nowhere_wages(D, sc, n, one, Y, notes)
                    nodes[nid] = n
                    alias[nid] = (nid, 0)
                    continue
                n = Node(nid, "household", res[p][0], "household", one)
                nodes[nid] = n
                alias[nid] = (nid, 0)
                for extra in res[p][1:]:   # dual residence: also taxed there on worldwide income (no tie-breaker)
                    nid2 = f"{nid}@{extra}"
                    n2 = Node(nid2, "household", extra, "household", _dc(one))
                    n2.notes.append(f"also resident in {extra} under its residence test (dual residence)")
                    n2.twin = nid
                    nodes[nid2] = n2
        if not off("eng11fx"):
            # ENG11: a household's stated amounts are in the currency of the scenario's country (as an entity's are
            # in its declared country's); a line in another state gets them converted, as flows already are
            home_ = cc_norm(sc.get("country"))
            a_ = cur_of(home_) if home_ else None
            for n_ in nodes.values():
                b_ = cur_of(n_.cc)
                if n_.kind == "household" and n_.cc != home_ and a_ and b_ and a_ != b_ and FX.get(a_) and FX.get(b_):
                    n_.spec = _scale_in(n_.spec, FX[a_] / FX[b_])
                    n_.notes.append(f"household amounts converted {a_} -> {b_} at the 2025 average rates "
                                    f"(stated in the currency of {home_})")
        alias["household"] = alias.get("adult1", ("household", 0))
    for e in sc.get("entities") or []:
        kind = e.get("kind", "company")
        inc = cc_norm(e.get("continuedTo") or e.get("incorporatedIn") or e.get("country") or sc.get("country"))
        man = cc_norm(e.get("managedIn") or inc)
        cc = cc_norm(e.get("country") or inc)
        t = e.get("treatment") or treatment(D, cc, kind)
        n = Node(e["id"], kind, cc, t, e)
        n.amt_cc = cc
        n.spec_home = e
        if t in ("opaque", "model") and (e.get("managedIn") or e.get("incorporatedIn") or e.get("continuedTo")):
            rs = company_residence(D, inc, man, date, e.get("incorporated"))
            if not rs:
                n.treat = "nowhere"
                n.notes.append(f"incorporated in {inc}, managed in {man}: resident in neither under their "
                               f"company-residence tests on {date}")
            elif len(rs) == 1:
                n.cc = rs[0][0]
                n.notes.append(f"resident in {n.cc} ({rs[0][1] or 'residence.json'})")
            else:
                tb = tie_breaker(D, rs[0][0], rs[1][0], date)
                if tb == "management":
                    n.cc = man
                    n.notes.append(f"resident in {inc} and {man}; treaty tie-breaker: place of effective "
                                   f"management ({man})")
                else:
                    n.cc = rs[0][0]
                    n.twin_cc = rs[1][0]
                    n.notes.append(f"resident in {inc} and {man}; no tie-breaker ({tb or 'no treaty'}): taxed in both")
            if n.treat in ("opaque", "model") and company_rule(D, n.cc, date, e.get("incorporated")).get(
                    "remittanceBasis") == "notIncorporated" and inc != n.cc:
                n.remittance = True
                n.notes.append(f"resident in {n.cc} but not incorporated there: foreign profit taxed as remitted "
                               f"({company_rule(D, n.cc, date).get('statute', '')[:80]})")
        inv = e.get("inversion")
        if inv and n.treat in ("opaque", "model"):
            r = xrule(D, "inversion", "US", date)
            if r and int(inv.get("formerOwnersBp", 0)) >= int(r["thresholdBp"]) and not inv.get(
                    "substantialBusiness"):
                if n.cc != "US" and not getattr(n, "twin_cc", None):
                    # still resident where it is (its own company-residence rule): a second residence line there; the
                    # US credits that country's income tax (IRC s. 901 (b) (1), s. 904), booked in result()
                    n.twin_cc = n.cc
                    n.inv_home = n.cc
                n.cc = "US"
                n.notes.append(f"treated as a domestic corporation of US ({r['statute'][:90]})")
        # Input amounts retain the declared country's currency when residence is derived.
        # Convert once into the primary residence line; flow amounts retain amt_cc.
        a, b = cur_of(n.amt_cc), cur_of(n.cc)
        if a and b and a != b and FX.get(a) and FX.get(b):
            n.spec = _scale_in(n.spec_home, FX[a] / FX[b])
            n.notes.append(f"amounts converted {a} -> {b} at the 2025 average rates")
        if n.treat in ("opaque", "model", "pe") and not exe_of(n.cc):
            z = nocit(D, n.cc, date, e)
            if z is not None:
                n.zero = z
            else:
                notes.append(f"{n.id}: no model for {n.cc} and no entry in data/no_cit.json: not taxed")
        for o in e.get("owners") or []:
            n.owners.append((o.get("of"), int(o.get("shareBp", 10000))))
            n.owner_recs[o.get("of")] = o
        n.ekind = ((D["treat"].get("entityKindAs") or {}).get(n.cc) or {}).get(kind, kind)
        nodes[e["id"]] = n
        alias[e["id"]] = (e["id"], 0)
    for n in list(nodes.values()):     # presence in other countries: a permanent establishment or not
        for host, pres in ((n.spec.get("presence") or {}) if n.kind != "household" else {}).items():
            host = cc_norm(host)
            if host == n.cc or n.treat not in ("opaque", "model"):
                continue
            is_pe, why = pe_test(D, n.cc, host, pres, date)
            prof = int(pres.get("profit", 0))
            if is_pe:
                pid = f"{n.id}#pe{host}"
                pn = Node(pid, "branch", host, "pe", {"id": pid, "company": {"profit": prof, "turnover": max(0, prof)},
                                                      "peProfit": prof})
                pn.owners = [(n.id, 10000)]
                pn.notes.append(f"permanent establishment of {n.id}: {why}")
                nodes[pid] = pn
                alias[pid] = (pid, 0)
                n.addv("profit", -prof)
                n.addv("turnover", -max(0, prof))
                if not exe_of(host):
                    pn.zero = nocit(D, host, date, n.spec)
            else:
                n.notes.append(f"no permanent establishment in {host}: {why}")
                dv =((D["x"].get("pe") or {}).get("diverted") or {}).get(host) or []
                r = next((x for x in dv if in_window(x, date)), None)
                if r and pres.get("arrangedWithoutPE") and prof > 0:
                    extra_entry(sc, f"divertedProfits@{host}", host, (meta(host) or {}).get("currency"),
                                {"oecd": "1200", "tax": "diverted profits tax", "event": n.id, "bearer": "entity",
                                 "due": prof * int(r["rateBp"]) // 10000,
                                 "statute": (D["x"]["pe"].get("diverted") or {}).get("statute"), "by": "composer"})
    for n in list(nodes.values()):     # a dual-resident company without tie-breaker: a second line
        if getattr(n, "twin_cc", None):
            n2 = Node(f"{n.id}@{n.twin_cc}", n.kind, n.twin_cc, n.treat, n.spec)
            n2.twin = n.id
            n2.notes.append("dual resident: second residence line")
            if not exe_of(n2.cc):
                n2.zero = nocit(D, n2.cc, date, n.spec)
            if not exe_of(n.cc) and n.zero is None:
                n.zero = nocit(D, n.cc, date, n.spec)
            nodes[n2.id] = n2
    for n in list(nodes.values()):     # CCPC status (CA): incorporation in Canada and control, before 7 April 2022
        e = n.spec
        if n.cc == "CA" and n.treat in ("opaque", "model") and isinstance(e, dict):
            fl = list((e.get("company") or {}).get("flags") or [])
            rr = next((x for x in ((D["res"].get("CA") or {}).get("ccpc") or []) if in_window(x, date)), None)
            if "ccpc" in fl and rr and not rr.get("substantive") and (
                    e.get("continuedTo") and cc_norm(e["continuedTo"]) != "CA" or e.get("controlledByNonResidents")):
                n.spec = dict(e, company=dict(e.get("company") or {}, flags=[x for x in fl if x != "ccpc"]))
                n.notes.append(f"not a Canadian-controlled private corporation ({rr.get('statute', '')[:90]})")
    return nodes, alias


def mirror_twins(nodes):
    """A company resident in two countries with no tie-breaker is taxed by both on the same profit: its second
    residence line (`<id>@<cc>`) gets the company's amounts and what the flows added to it (profit, income records,
    company keys), converted from the first country's currency into the second's at the 2025 average rates (the
    amounts were read in the second country's currency before)."""
    for n2 in list(nodes.values()):
        src = nodes.get(getattr(n2, "twin", None) or "")
        if src is None:
            continue
        a, b = cur_of(src.cc), cur_of(n2.cc)
        f = (FX[a] / FX[b]) if (a and b and a != b and FX.get(a) and FX.get(b)) else 1.0
        if n2.kind == "household" or src.kind == "household":
            if n2.kind != "household" or src.kind != "household":
                continue
            # an individual resident in two countries with no tie-breaker: the second residence line taxes the same
            # person's worldwide income: the amounts in the second country's currency, plus what the flows landed
            if f != 1.0:
                n2.spec = _scale_in(src.spec, f)
                n2.notes.append(f"amounts converted {a} -> {b} at the 2025 average rates")
            for d2, d1 in ((n2.wages, src.wages), (n2.se, src.se), (n2.pension, src.pension)):
                for q, v in d1.items():
                    d2[q] = d2.get(q, 0) + cv(v, src.cc, n2.cc)
            for k, v in src.add.items():
                n2.add[k] = n2.add.get(k, 0) + cv(v, src.cc, n2.cc)
            for k, lst in src.lists.items():
                n2.lists[k] = n2.lists.get(k, []) + [_scale_in(x, f) for x in lst]
            for q, d in src.fattrs.items():
                t = n2.fattrs.setdefault(q, {})
                for k, v in d.items():
                    t.setdefault(k, cv(v, src.cc, n2.cc) if REG is not None and REG.amount("adult", k)
                                 and isinstance(v, (int, float)) and not isinstance(v, bool) else v)
            n2.payers += list(src.payers)
            continue
        if getattr(src, "amt_cc", None) == n2.cc:
            n2.spec = src.spec_home     # the scenario's own amounts, in this country's currency
        elif f != 1.0:
            n2.spec = _scale_in(src.spec, f)
            n2.notes.append(f"amounts converted {a} -> {b} at the 2025 average rates")
        for k, v in src.add.items():
            n2.add[k] = n2.add.get(k, 0) + (v if k == "participationBp" else cv(v, src.cc, n2.cc))
        for k, lst in src.lists.items():
            n2.lists[k] = n2.lists.get(k, []) + [_scale_in(x, f) for x in lst]
        for k, v in src.cattrs.items():
            n2.cattrs.setdefault(k, cv(v, src.cc, n2.cc) if REG is not None and REG.amount("company", k)
                                 and isinstance(v, (int, float)) and not isinstance(v, bool) else v)


def stake_of(nodes, alias, holder, held):
    n = nodes.get(alias.get(held, (held,))[0])
    if not n:
        return 0
    h = alias.get(holder, (holder,))[0]
    return sum(s for o, s in n.owners if alias.get(o, (o,))[0] == h)


def payer_kind(P, f):
    """who pays a flow, as the kernel's `payer` (incomes records, incomePayers) reads it: the flow's own `payer`; else
    from the paying node: an adult -> individual; a fund or REIT -> fund; a trust, foundation or HUF -> other; a
    company with the flag "bank" -> bank; another transparent entity -> other; any other entity -> company. A payer
    outside the scenario gives none (the line then says nothing about the payer, as before)."""
    if f.get("payer"):
        return f["payer"]
    if P is None:
        return None
    if P.treat == "household":
        return "individual"
    if P.kind in ("fund", "reit"):
        return "fund"
    if P.kind in ("trust", "foundation", "huf"):
        return "other"
    co = P.spec.get("company") if isinstance(P.spec, dict) else None
    if P.kind == "bank" or "bank" in ((co or {}).get("flags") or []):
        return "bank"
    if P.treat == "transparent":
        return "other"
    return "company"


def _eng6_se_flag(D, n, cc, Y, amount, f):
    """ENG6 (eng6n): a flow that lands on adult.selfEmployment in a country whose model was measured to leave
    self-employment income wholly untaxed while it taxes wages (xrules.json householdFieldNotRead) is flagged"""
    if off("eng6n") or not f or not f.get("kind") or amount <= 0:
        return
    t = ((D or {}).get("x") or {}).get("householdFieldNotRead") or {}
    if cc in ((t.get("selfEmployment") or {}).get(str(Y)) or []):
        m = (f"FLAG selfEmploymentNotRead: {f.get('kind')} {amount} lands on adult.selfEmployment, which the {cc} "
             f"model leaves untaxed although it taxes wages (measured {t.get('measured')}): a gap in the model, "
             f"not a verified tax saving")
        if m not in n.notes:
            n.notes.append(m)


def land_household(D, n, p, char, amount, f, Y, notes):
    """an inflow of character `char` lands on household node n, person p"""
    cc = n.cc
    # keys of an incomes record given on the flow (e.g. a holding period): the income lands as a record that keeps them
    ia = REG.attrs("incomes[]", [(f, True)]) if (REG is not None and not off("flows") and f) else {}
    ra = dict(ia)        # a record built here also says who pays it (incomes `payer`, `payerResident`)
    if f and f.get("_payer") and not off("payer"):
        ra.setdefault("payer", f["_payer"])
        ra.setdefault("payerResident", bool(f.get("_payerResident", True)))
    if char == "interest" and amount and f and f.get("_payer") and not off("eng11no") and (D or {}).get("x"):
        r11 = (D["x"].get("interestFromCompany") or {}).get(cc)
        if isinstance(r11, dict) and f.get("_payer") in (r11.get("payerKinds") or ["company"]) and \
                not f.get("listedBond") and reads(cc, r11["key"]):
            # ENG11: the model's own rule for interest on an individual's loan to a company reads this household key
            n.addv(r11["key"], amount)
            notes.append(f"{n.id}: interest {amount} from a company also stated as {r11['key']} "
                         f"({r11.get('statute', '')[:110]})")
    if char == "wages":
        n.wages[p] = n.wages.get(p, 0) + amount
    elif char in ("selfEmployment", "business"):
        n.se[p] = n.se.get(p, 0) + amount
        _eng6_se_flag(D, n, cc, Y, amount, f)
    elif char == "pension":
        n.pension[p] = n.pension.get(p, 0) + amount
    elif char in ("dividend", "interest", "rent") and ia and exe_of(cc) and probe(cc, Y, f"inc:{char}"):
        n.lists["incomes"].append(dict(ra, kind=char, amount=amount, person=p))
    elif char in ("dividend", "interest", "rent", "gain"):
        n.addv({"dividend": "dividends", "interest": "interest", "rent": "rentalIncome", "gain": "capitalGains"}[char],
               amount)
        if char in ("dividend", "interest") and not off("payer"):     # the aggregate's payer (household_line)
            n.payers.append(({"dividend": "dividends", "interest": "interest"}[char], (f or {}).get("_payer"),
                             (f or {}).get("_payerResident")))
        if ia and char != "gain":
            notes.append(f"{n.id}: {char} {amount} taken in the aggregate ({cc} model reads no '{char}' incomes "
                         f"record): {', '.join(sorted(ia))} not passed")
    elif char in ("royalty", "services", "other"):
        rr_ = xrule(D, "royaltyIndividual", cc, f"{Y}-12-31") if (D or {}).get("x") else None
        if char == "royalty" and amount and not (exe_of(cc) and probe(cc, Y, "inc:royalty")) and rr_:
            # F3: no royalty record in the model: the amount takes the character tabled from the statute
            notes.append(f"{n.id}: royalty {amount} taken as {rr_['character']} ({rr_.get('statute')})")
            return land_household(D, n, p, rr_["character"], amount, f, Y, notes)
        if char == "royalty" and amount and not (exe_of(cc) and probe(cc, Y, "inc:royalty")):
            if off("eng11roy"):
                raise ValueError(f"{cc}: royalty income needs supported property-rights treatment or an explicit business-income character")
            # ENG11: no exception (it lost the whole batch): booked as the other untabled characters are, and FLAGGED
            n.se[p] = n.se.get(p, 0) + amount
            notes.append(f"FLAG royaltyCharacterNotTabled: {n.id}: royalty {amount}: the {cc} model reads no royalty "
                         f"record and no character is tabled (xrules royaltyIndividual): taken as self-employment "
                         f"income")
            return
        if exe_of(cc) and probe(cc, Y, f"inc:{char}"):
            n.lists["incomes"].append(dict(ra, kind=char, amount=amount, person=p))
        else:
            n.se[p] = n.se.get(p, 0) + amount
            _eng6_se_flag(D, n, cc, Y, amount, f)
            notes.append(f"{n.id}: {char} {amount} taken as self-employment income ({cc} model reads no "
                         f"'{char}' incomes record)")
    elif char in ("gift", "inheritance"):
        rec = {"kind": char, "value": amount, "relation": f.get("relation", "unrelated"),
               "person": p, **{k: f[k] for k in ("prior", "assessed", "homeValue", "businessValue", "assetKind",
                                                 "realPropertyValue") if k in f}}
        if REG is not None and not off("flows") and f:
            for k, v in REG.attrs("transfers[]", [(f, True), (f.get("asset") or {}, False)]).items():
                rec.setdefault(k, v)
        n.lists["transfers"].append(rec)
    elif char in ("none", None):
        pass
    elif REG is not None and not off("flows") and f and f.get("character") == char and \
            char not in ("branch", "business", "foreign", "cfc") and exe_of(cc) and probe(cc, Y, f"inc:{char}"):
        # a character given on the flow that the model reads as a kind of incomes record (e.g. a dividend kind)
        n.lists["incomes"].append(dict(ra, kind=char, amount=amount, person=p))
    else:
        n.se[p] = n.se.get(p, 0) + amount
        notes.append(f"{n.id}: character '{char}' taken as self-employment income")


def _kind11(a):
    """ENG11 (eng11sk): the kernel's asset kind of a sold asset: the composer's share kinds are listedShares or
    unlistedShares by the asset's `listed` (the kernel parses no kind "shares": it fell to other)"""
    k = (a or {}).get("kind", "other")
    if k in ("shares", "share", "stock", "participation", "equity") and not off("eng11sk"):
        return "listedShares" if (a or {}).get("listed") else "unlistedShares"
    return k


def disposal_rec(a, f, amt, basis, person, main_home):
    """a disposals record for an asset sold or contributed in a flow: the composer's fields, then every key of the
    asset (and of the flow) registered for disposals, with `acquired` also as `acquisitionDate`; when the asset gives
    an acquisition date and no heldMonths, the model counts the holding period from the date"""
    rec = {"kind": _kind11(a), "proceeds": amt, "cost": basis, "heldMonths": int(a.get("heldMonths", 0)),
           "person": person, "stakeBp": int(a.get("stakeBp", 0)), "listed": bool(a.get("listed"))}
    if main_home:
        rec["mainHome"] = bool(a.get("mainHome"))
    if REG is not None and not off("flows"):
        for k, v in REG.attrs("disposals[]", [(a, False), (f, True)]).items():
            rec.setdefault(k, v)
        if "heldMonths" not in a and (rec.get("acquisitionDate") or rec.get("acquired")):
            rec.pop("heldMonths")
    return rec


def land_company(n, char, amount, stake):
    if char in ("dividend", "interest", "royalty", "rent"):
        n.passive_in = getattr(n, "passive_in", 0) + amount
    if char == "dividend":
        n.addv("profit", amount)
        n.addv("dividendsReceived", amount)
        n.add["participationBp"] = max(n.add.get("participationBp", 0), stake)
    elif char in ("none", None):
        pass
    elif char == "gain":
        n.addv("profit", amount)
    else:
        n.addv("profit", amount)
        n.addv("turnover", max(0, amount))


SHARE_KINDS = ("shares", "share", "stock", "participation", "equity")


def reads(cc, key):
    """ENG3: does the model of `cc` read the registered key?"""
    return REG is not None and cc in REG.readers.get(key, ())


def held_days(f):
    """ENG3: the holding period a flow or its asset gives, in days (heldDays, else heldMonths x 30.4); None: not given"""
    a = f.get("asset") if isinstance(f.get("asset"), dict) else {}
    if f.get("heldDays", a.get("heldDays")) is not None:
        return int(f.get("heldDays", a.get("heldDays")))
    m = f.get("heldMonths", a.get("heldMonths"))
    return None if m is None else int(round(float(m) * 30.4))


def cit_rate_bp(D, cc, Y, date):
    """ENG3: the rate of the tax on company profits in `cc`, for company.dividendSourceTaxRateBp: 1 where there is no
    such tax (no_cit.json, or a model that charges none), the model's marginal rate on a large profit otherwise;
    0: not known (no model). Cached per exe build with the probes."""
    global _PROBES
    cc = cc_norm(cc)
    z = nocit(D, cc, date)
    if z is not None:
        return max(1, int(z[0]))
    m = meta(cc)
    if not m or not exe_of(cc):
        return 0
    Yk = year_key(cc, Y)[0]
    if _PROBES is None:
        _PROBES = _load(PROBE_FILE, {})
    key = f"{cc}|{Yk}|citbp|{m['mtime']}"
    if key in _PROBES:
        return _PROBES[key]
    W = max(1, ref_wage(cc)) * 1000
    ls = [{"id": f"c{k}", "schema": "global/2.0", "entity": "company", "year": Yk,
           "company": {"profit": W * k, "turnover": W * 10}} for k in (1, 2)]
    outs = run_exe(m["exe"], ls)
    if any("error" in o for o in outs):
        v = 0
    else:
        d = _itax(outs[1]) - _itax(outs[0])
        v = max(1, int(round(1e4 * d / W)))
    _PROBES[key] = v
    _save_merge(PROBE_FILE, {key: v})
    return v


def part_facts(what, amount, stake, f, **kw):
    """ENG3 (switch eng3f): the facts of one inflow from a holding that a company owner's line carries
    (company_line): what = dividend | shareGain | liquidationGain"""
    a = f.get("asset") if isinstance(f.get("asset"), dict) else {}
    pf = {"what": what, "amount": int(amount), "stake": int(stake or 0), "days": held_days(f)}
    if f.get("listed", a.get("listed")) is not None:
        pf["listed"] = bool(f.get("listed", a.get("listed")))
    if f.get("propertyRich", a.get("propertyRich")) is not None:
        pf["propertyRich"] = bool(f.get("propertyRich", a.get("propertyRich")))
    pf.update(kw)
    return pf


def apply_part_facts(co, pfs):
    """ENG3: write the holding facts on the company record; a value the entity gives itself wins"""
    sums = {}
    for pf in pfs:
        if pf["what"] in ("shareGain", "liquidationGain"):
            sums[pf["what"]] = sums.get(pf["what"], 0) + pf["amount"]
            co["participationBp"] = max(int(co.get("participationBp", 0)), pf["stake"])
    for k, v in sums.items():
        if v > 0:
            co[k] = int(co.get(k, 0)) + v
    days = [pf["days"] for pf in pfs if pf.get("days") is not None]
    if days:
        co.setdefault("participationHeldDays", min(days))
    ls = [pf["listed"] for pf in pfs if "listed" in pf]
    if ls:
        co.setdefault("participationListed", all(ls))
    if any(pf.get("propertyRich") for pf in pfs):
        co.setdefault("participationPropertyRich", True)
    rates = [pf.get("srcRateBp", 0) for pf in pfs if pf["what"] == "dividend" and pf.get("foreign")]
    if rates and all(r > 0 for r in rates):
        co.setdefault("dividendSourceTaxRateBp", min(rates))
    ded = sum(pf["amount"] for pf in pfs if pf["what"] == "dividend" and pf.get("deducted"))
    if ded > 0:
        co["dividendsDeductibleAtSource"] = int(co.get("dividendsDeductibleAtSource", 0)) + ded


def priv14(D, n, Y, amount, facts):
    """ENG14 (eng14p): the part of a dividend from abroad that is booked as a dividend when its payer is stated to be
    resident in a privileged regime (xrules `privilegedDividend` of the recipient's country: the share the statute
    excludes over the share the model excludes on every foreign dividend); the rest stays in the profit as income"""
    if off("eng14p") or D is None or not isinstance(facts, dict) or facts.get("payerPrivilegedRegime") is not True:
        return amount
    r = xrule(D, "privilegedDividend", n.cc, f"{Y}-12-31")
    if not r or int(amount) <= 0:
        return amount
    law = (r["taxedProvenExcludedBp"] if facts.get("payerTaxedProven") is True else
           r["substanceProvenExcludedBp"] if facts.get("payerSubstanceProven") is True else r["unprovenExcludedBp"])
    mb = int(r["modelExcludedBp"])
    bk = min(int(amount), (2 * int(amount) * int(law) + mb) // (2 * mb))
    _note1(n, f"dividend from a payer in a privileged regime: {int(law) / 100:g} % of {int(amount)} excluded "
              f"({r['statute'][:120]}); {bk} booked as a dividend, the rest as income (xrules privilegedDividend)")
    return bk


def cw14(fr):
    """ENG14 (eng14c): the foreign tax of an inflow that counts for the credit"""
    w = int(fr.get("withheld", 0))
    cs = fr.get("_credShare14")
    return w * int(cs[0]) // 10000 if cs else w


def char_of(D, cc, kind, payer_treat):
    if kind in ("distribution", "dividend") and payer_treat == "transparent":
        # the owners are taxed on the entity's profit as it arises (their shares); what it pays out to them is not
        # income again (a "dividend" from a partnership is a withdrawal of that profit)
        return "none"
    return rule(D, cc, kind, "recipient") or "other"


def _state_of(n, f, side):
    if f.get(side + "State"):
        return f[side + "State"]
    if n is None:
        return None
    s = n.spec or {}
    return s.get("state") or (s.get("household") or {}).get("state") if isinstance(s, dict) else None


def us_state_tax(D, sc, i, f, P, R, date, notes):
    """US state sales and use tax on a supply between US parties with states given (data/xrules.json usStates):
    the seller collects where it has nexus (physical presence, or economic nexus after 2018); otherwise the buyer
    owes use tax (booked when 'useTaxSelfAssessed' is true); a vehicle is taxed by its registration state, and the
    buyer's home state's presumption applies when it is brought there within the period"""
    U = D["x"].get("usStates") or {}
    seller, buyer = _state_of(R, f, "seller"), _state_of(P, f, "buyer")
    reg = f.get("registeredIn")
    if not (seller or buyer or reg) or not U:
        return False
    rates = U.get("salesTax") or {}

    def charge(state, who, why):
        rt, st = rates.get(state, [None, None])
        if rt is None:
            notes.append(f"flow {i}: no sales tax rate for {state} in xrules.json")
            return
        extra_entry(sc, f"salesTax@{state}", "US", "USD",
                    {"oecd": "5112", "tax": f"sales and use tax {state} ({who})", "event": f"flow {i}",
                     "bearer": "consumer", "due": int(f.get("amount", 0)) * rt // 10000, "statute": f"{st}; {why}",
                     "by": "composer"})
    if reg:
        charge(reg, "at registration", (U.get("vehicleRegistration") or {}).get(reg, {}).get("statute", ""))
        home = f.get("garagedIn") or buyer
        vr = (U.get("vehicleRegistration") or {}).get(home) or {}
        if home and home != reg:
            if int(f.get("monthsBeforeEntry", 0)) < int(vr.get("presumptionMonths", 0)) or f.get("useTaxSelfAssessed"):
                charge(home, "use tax", vr.get("statute", "home-state use tax"))
            else:
                notes.append(f"flow {i}: vehicle registered in {reg}, kept in {home}: no use tax presumed "
                             f"({vr.get('statute', '')[:80]})")
        return True
    if seller and buyer and seller == buyer:
        charge(seller, "seller collects", "in-state sale")
        return True
    rule_ = next((r for r in U.get("nexus") or [] if in_window(r, date)), None)
    pres = ((R.spec or {}).get("presence") or {}).get(buyer, {}) if R is not None else {}
    into = ((R.spec or {}).get("salesInto") or {}).get(buyer, {}) if R is not None else {}
    nexus = bool(pres.get("physical"))
    if rule_ and rule_.get("rule") == "economic" and not nexus:
        nexus = int(into.get("amount", 0)) >= int(rule_.get("salesMin", 0)) or \
            int(into.get("transactions", 0)) >= int(rule_.get("transactionsMin", 10 ** 9))
    if nexus:
        charge(buyer, "remote seller collects", rule_["statute"] if rule_ else "")
    else:
        who = (P.spec if P is not None else {}) or {}
        if f.get("useTaxSelfAssessed", who.get("useTaxSelfAssessed", True)):
            charge(buyer, "use tax self-assessed by the buyer", rule_["statute"] if rule_ else "")
        else:
            notes.append(f"flow {i}: seller without nexus in {buyer} collects nothing; the buyer's use tax is not "
                         f"reported ({rule_['statute'][:80] if rule_ else ''})")
    return True


def supply_flow(D, sc, i, f, P, R, Y, date, notes, fcc=None):
    """kind 'supply': the payer buys goods or services (net of VAT) from the recipient. Supplier: a sale (export
    when the customer is abroad); business customer at home: an input; consumer abroad: place of supply from
    data/vat_place.json (the supplier then registers in the customer's country). Amounts in fcc's currency."""
    amt0 = int(f.get("amount", 0))
    ar = cv(amt0, fcc, R.cc) if R is not None and fcc else amt0      # the supplier's currency
    ap = cv(amt0, fcc, P.cc) if P is not None and fcc else amt0      # the customer's currency
    good = f.get("good", "other")
    if us_state_tax(D, sc, i, f, P, R, date, notes):
        if R is not None and R.treat in ("opaque", "model", "pe"):
            R.addv("profit", ar)
            R.addv("turnover", ar)
        if P is not None and P.treat in ("opaque", "model", "pe"):
            P.addv("profit", -ap)
        return
    cross = P is not None and R is not None and P.cc != R.cc
    b2c = P is None or P.treat == "household"
    dest = False
    place = None
    if cross and b2c:
        for r in (D["vatp"].get(f.get("supplyKind", "services")) or []):
            if in_window(r, date) and (P.cc in r.get("countries", []) or iso(P.cc) in r.get("countries", []) or
                                       "*" in r.get("countries", [])):
                place = r.get("place")
                f["_place"] = r.get("statute")
                break
        if f.get("placeOfSupply"):
            place = f["placeOfSupply"]
        dest = place == "customer"
        if place == "supplier":
            cross = False      # taxed where the supplier is: a domestic sale of the supplier
            notes.append(f"flow {i}: supply to a consumer abroad taxed where the supplier is ({f.get('_place')})")
    if R is not None and R.treat in ("opaque", "model", "pe", "nowhere"):
        R.addv("profit", ar)
        R.addv("turnover", ar)
        if dest:
            R.src.append({"kind": "vatRegistration", "cc": P.cc, "sales": [{"good": good, "net": ap}], "flow": i,
                          "statute": f.get("_place")})
        else:
            R.sales.append({"good": good, "net": ar, **({"export": True} if cross else {})})
    elif R is not None and R.treat == "transparent":
        R.ledger.append(("business", ar, {"flow": i}))
        notes.append(f"flow {i}: supply by a transparent entity: no VAT line of its own")
    elif R is not None and R.treat == "household":
        land_household(D, R, 0, "selfEmployment", ar, f, Y, notes)
    if P is not None and P.treat in ("opaque", "model", "pe", "nowhere"):
        P.addv("profit", -ap)
        if not cross:
            # SHIP1 29 Nov 2026 (ENG56b part 1): the purchase's use goes onto the input; a flow without a use gives the
            # untagged (mixed) input of before, byte for byte
            P.inputs.append({"good": good, "net": ap, **({"use": f["use"]} if f.get("use") in ("taxable", "exempt") else {})})
        else:
            notes.append(f"flow {i}: import by a business: reverse charge (output and input) nets to nil")
    elif P is not None and P.treat == "transparent":
        P.ledger.append(("business", -ap, {"flow": i}))


def _eng5_pension_prepass(D, sc, nodes, alias, notes, Y, date):
    """Apply sourced employer deductions across the complete measured annual period."""
    if off("eng5p") or off("flows"):
        return
    groups = {}
    for i, f in enumerate(sc.get("flows") or []):
        if f.get("kind") != "pensionContribution" or int(f.get("amount", 0)) <= 0:
            continue
        if f.get("_eng7p"):
            continue          # ENG7: decided by the country's general limit
        src, dst = alias.get(f.get("from")), alias.get(f.get("to"))
        P, R = (nodes.get(src[0]) if src else None), (nodes.get(dst[0]) if dst else None)
        if P is None or P.treat not in ("opaque", "model", "pe", "transparent"):
            continue
        covered = P.cc in (D.get("epc", {}).get("coverage") or {}) and not off("eng5pc")
        if R is None or P.treat == "transparent" or R.treat != "household" or P.cc != R.cc:
            if covered:
                raise ValueError("employer pension coverage requires a modeled employer and domestic employee recipient")
            continue
        d = f.get("date") or date
        rows = (D.get("epc", {}).get("rules") or {}).get(P.cc, [])
        rs = [r for r in rows if in_window(r, d) and f.get("pensionPlan") in r.get("plans", []) and
              all(f.get(k) is v for k, v in r.get("requires", {}).items())]
        if not rs:
            if covered:
                raise ValueError(f"unverified employer pension plan or conditions for {P.cc} on {d}")
            continue
        if len(rs) != 1:
            raise ValueError("employer pension facts select more than one statutory treatment")
        r = rs[0]
        if f.get("deductible") is False or f.get("_eng5p"):
            continue
        if r.get("implementation") == "native":
            notes.append(f"flow {i}: pension allowance treatment delegated to the native recipient rule ({r['statute']})")
            continue
        if f.get("character"):
            raise ValueError("a scoped employer pension contribution cannot override its income character")
        fcc = cc_norm(f.get("currencyOf") or getattr(P, "amt_cc", P.cc))
        if fcc != P.cc:
            raise ValueError("employer pension cap measurements require the employer jurisdiction's currency")
        key = (src[0], dst[0] if r["aggregation"] == "employee" else None,
               dst[1] if r["aggregation"] == "employee" else None, str(d)[:4], r["limitGroup"])
        facts = (r["method"], r.get("payBp"), r.get("deductibleBp"),
                 f.get(r.get("amountKey", "pensionEligibleEmoluments"))
                 if r["method"] in ("percentageOfEmoluments", "approvedAmount") else None,
                 f.get(r.get("priorKey", "pensionPriorRegularContributions"), 0)
                 if r["method"] in ("percentageOfEmoluments", "approvedAmount") else None)
        if key in groups and groups[key]["facts"] != facts:
            raise ValueError("annual pension facts must agree across the employee/employer contribution group")
        g = groups.setdefault(key, {"r": r, "facts": facts, "flows": [], "total": 0})
        g["flows"].append((i, f));g["total"] += int(f["amount"])
    extra = []
    for g in groups.values():
        r, total = g["r"], g["total"]
        if r["method"] == "percentageOfEmoluments":
            pay, prior = g["facts"][3:]
            if pay is None or int(pay) < 0 or int(prior) < 0:
                raise ValueError("established pension scope requires nonnegative total emoluments and prior contributions")
            allowed = min(total, max(0, int(pay) * int(r["payBp"]) // 10000 - int(prior)))
        elif r["method"] == "approvedAmount":
            approved, prior = g["facts"][3:]
            if approved is None or int(approved) < 0 or int(prior) < 0:
                raise ValueError("established actuarial pension scope requires nonnegative approved amounts")
            allowed = min(total, max(0, int(approved) - int(prior)))
        elif r["method"] == "deductibleFraction":
            allowed = total * int(r["deductibleBp"]) // 10000
        else:
            raise ValueError("unsupported employer pension cap method")
        used, allocated = 0, 0
        for i, f in g["flows"]:
            amt = int(f["amount"]);used += amt
            # Cumulative apportionment preserves the aggregate amount, including integer rounding.
            upto = used * allowed // total
            keep = upto - allocated;allocated = upto
            f["_eng5p"] = "annualEmployerPension"
            if keep == amt:
                continue
            remainder = dict(f, amount=amt-keep, _eng5p="annualEmployerPensionExcess")
            if r["excessTreatment"] == "notDeductible":
                remainder["deductible"] = False
            elif r["excessTreatment"] == "taxedAsPay":
                remainder["kind"] = "salary"
            elif r["excessTreatment"] == "taxedAsPayNotDeductible":
                remainder["kind"] = "salary"
                remainder["deductible"] = False
            else:
                raise ValueError("unsupported employer pension excess treatment")
            f["amount"] = keep;extra.append(remainder)
            notes.append(f"flow {i}: {amt-keep} employer pension contribution is {r['excessTreatment']} ({r['statute']})")
    if extra:
        sc.setdefault("flows", []).extend(extra)


def _eng7_pension_general(D, sc, nodes, alias, notes, Y, date):
    """ENG7 (eng7p; data/employer_pension_caps.json `generalLimits`): the country's general statutory limit on an
    employer's pension contributions, applied to a `pensionContribution` flow that names no `pensionPlan` (a flow
    with a plan stays with ENG5's plan rules). The limit is a share of pay (`payBp` of the pay the payer pays the
    person, or of the payer's whole payroll when `payBase` is "employer"; `payCap`, `payFloor`, a `supplement`
    band), an amount (`capAmount`, `floorAmount` when there is pay) or a fraction of the contribution
    (`deductibleBp`). The part above it follows `excessTreatment`: notDeductible (the payer gets no deduction),
    taxedAsPay (salary of the person) or taxedAsPayNotDeductible. A row whose excess treatment was not read
    (`excessRead: false`) applies its stated default and FLAGS the result."""
    if off("eng7p") or off("flows"):
        return
    gl = (D.get("epc", {}).get("generalLimits") or {})
    flows = sc.get("flows") or []
    if not gl or not flows:
        return
    pay_pp, pay_emp, groups = {}, {}, {}
    for i, f in enumerate(flows):
        kind, amt = f.get("kind"), int(f.get("amount", 0) or 0)
        src, dst = alias.get(f.get("from")), alias.get(f.get("to"))
        P, R = (nodes.get(src[0]) if src else None), (nodes.get(dst[0]) if dst else None)
        if P is None or R is None or R.treat != "household" or amt <= 0:
            continue
        if kind in ("salary", "bonus") and not f.get("_eng5p") and not f.get("_f4"):
            pay_pp[(src[0], dst[0], dst[1])] = pay_pp.get((src[0], dst[0], dst[1]), 0) + amt
            pay_emp[src[0]] = pay_emp.get(src[0], 0) + amt
            continue
        if kind != "pensionContribution" or P.treat not in ("opaque", "model", "pe") or P.cc != R.cc:
            continue
        if f.get("pensionPlan") or f.get("character") or f.get("deductible") is not None or f.get("_eng5p") \
                or f.get("_f4") or f.get("_eng7p"):
            continue
        d = f.get("date") or date
        rs = [r for r in gl.get(P.cc, []) if in_window(r, d)]
        if len(rs) != 1:
            continue
        r = rs[0]
        if cc_norm(f.get("currencyOf") or getattr(P, "amt_cc", P.cc)) != P.cc:
            continue
        key = (src[0], dst[0], dst[1]) if r.get("payBase", "person") != "employer" else (src[0], None, None)
        g = groups.setdefault(key, {"r": r, "flows": [], "total": 0, "P": P, "R": R, "pp": (src[0], dst[0], dst[1])})
        g["flows"].append((i, f));g["total"] += amt
    extra = []
    for key, g in groups.items():
        r, total, P, R = g["r"], g["total"], g["P"], g["R"]
        if r.get("payBase", "person") == "employer":
            pay = pay_emp.get(key[0], 0)
        else:
            spec = R.spec if isinstance(R.spec, dict) else {}
            inner = spec.get("household") if isinstance(spec.get("household"), dict) else spec
            ads = inner.get("adults") or []
            a = ads[min(key[2], len(ads) - 1)] if ads else {}
            try:
                line = int(a.get("wages", 0) or 0)
            except Exception:
                line = 0
            pay = pay_pp.get(key, 0) + line
        if r.get("deductibleBp") is not None:
            allowed = total * int(r["deductibleBp"]) // 10000
        else:
            base = pay
            if r.get("payCap") is not None:
                base = min(base, int(r["payCap"]))
            if r.get("payFloor") is not None:
                base = max(0, base - int(r["payFloor"]))
            allowed = base * int(r["payBp"]) // 10000 if r.get("payBp") is not None else None
            sp = r.get("supplement")
            if sp and allowed is not None:
                allowed += max(0, min(pay, int(sp["to"])) - int(sp["from"])) * int(sp["bp"]) // 10000
            if r.get("floorAmount") is not None and pay > 0:
                allowed = max(allowed or 0, int(r["floorAmount"]))
            if r.get("capAmount") is not None:
                cap = cv(int(r["capAmount"]), r["capCurrencyOf"], P.cc) if r.get("capCurrencyOf") else int(r["capAmount"])
                allowed = cap if allowed is None else min(allowed, cap)
            if allowed is None:
                continue
        allowed = max(0, min(total, allowed))
        used, allocated = 0, 0
        for i, f in g["flows"]:
            amt = int(f["amount"]);used += amt
            upto = used * allowed // total
            keep = upto - allocated;allocated = upto
            f["_eng5p"], f["_eng7p"] = "generalLimit", True
            if keep == amt:
                continue
            rem = dict(f, amount=amt - keep, _eng5p="generalLimitExcess")
            et = r.get("excessTreatment")
            if et == "notDeductible":
                rem["deductible"] = False
            elif et == "taxedAsPay":
                rem["kind"] = "salary"
            elif et == "taxedAsPayNotDeductible":
                rem["kind"] = "salary";rem["deductible"] = False
            else:
                raise ValueError("unsupported general pension excess treatment")
            f["amount"] = keep;extra.append(rem)
            notes.append(f"flow {i}: employer pension contribution above the general limit of {P.cc} ({amt - keep} "
                         f"of {amt}; pay counted {pay}) is {et} ({r['statute'][:110]})")
            if r.get("excessRead") is False:
                notes.append(f"FLAG pensionExcessTreatmentNotRead: flow {i}: the limit of {P.cc} is read "
                             f"({r['statute'][:60]}) but not what happens to the part above it; booked as {et}: "
                             f"not a verified tax result")
    if extra:
        flows.extend(extra)
        sc["flows"] = flows


def _f4_prepass(D, sc, nodes, alias, notes, Y, date):
    """F4 (2026-11-26), before the flows are booked (tables in data/xrules.json):
    * a commission paid by the payer of the same person's salary or bonus (or marked `employment`) is wages
      (FR CSS art. L. 242-1; UK ITEPA 2003 s. 62; DE SGB IV s. 14): the models' contribution rules for employment
      apply; from anyone else it stays self-employment income on adults[i].selfEmployment;
    * rent and interest paid by a company to an individual who holds a stake in it need something behind them
      (`relatedParty`): rent an `asset` with a value (or `marketRent`), interest a `principal` and `rateBp` (or a
      ledger `debt`); the part above the market amount is a distribution of profit (arm's length: CN EIT Law art. 41;
      UK TIOPA 2010 s. 147; DE KStG s. 8 (3) Satz 2; BE CIR 92 art. 18, al. 1er, 4);
    * an employer's pension contribution above a tabled cap (`employerPensionCap`) is paid as salary."""
    if off("f4"):
        return
    flows = sc.get("flows") or []
    emp = {(f.get("from"), f.get("to")) for f in flows if f.get("kind") in ("salary", "bonus")}
    extra = []
    for i, f in enumerate(flows):
        if f.get("_f4"):
            continue
        kind, amt = f.get("kind"), int(f.get("amount", 0))
        src, dst = alias.get(f.get("from")), alias.get(f.get("to"))
        P = nodes.get(src[0]) if src else None
        R = nodes.get(dst[0]) if dst else None
        if P is None or R is None or R.treat != "household" or amt <= 0 or f.get("character"):
            continue
        d = f.get("date") or date
        if kind == "commission" and P.treat != "household":
            if f.get("employment") or (f.get("from"), f.get("to")) in emp:
                f["character"], f["_f4"] = "wages", "commissionWages"
                notes.append(f"flow {i}: a commission from the payer of the same person's salary is wages")
        elif kind == "pensionContribution" and P.treat in ("opaque", "model", "pe", "transparent"):
            r = xrule(D, "employerPensionCap", R.cc, d)
            if r and r.get("cap") is not None:
                cap = cv(int(r["cap"]), R.cc, getattr(P, "amt_cc", P.cc))
                if amt > cap:
                    f["amount"], f["_f4"] = cap, "pensionCap"
                    extra.append(dict({k: v for k, v in f.items() if k != "asset"}, kind="salary", amount=amt - cap,
                                      _f4="pensionCapExcess"))
                    notes.append(f"flow {i}: employer pension contribution above the cap ({amt - cap}) is paid as "
                                 f"salary ({r['statute'][:90]})")
        elif kind in ("rent", "interest") and P.treat in ("opaque", "model") and f.get("deductible") is None \
                and not f.get("debt") and stake_of(nodes, alias, f.get("to"), f.get("from")) > 0:
            rp = xrule(D, "relatedParty", P.cc, d) or xrule(D, "relatedParty", "*", d) or {}
            if kind == "rent":
                a_ = f.get("asset") or {}
                cap = int(f["marketRent"]) if f.get("marketRent") is not None else \
                    int(a_.get("value", 0)) * int(f.get("yieldBp", rp.get("rentYieldBp", 800))) // 10000
            else:
                cap = int(f.get("principal", 0)) * min(int(f.get("rateBp", 0)), int(
                    f.get("marketRateBp", rp.get("interestRateBp", 800)))) // 10000
            cap = max(0, cap)
            if amt > cap:
                what = "an asset with a value" if kind == "rent" else "a loan (principal, rateBp)"
                if cap == 0:
                    f["kind"], f["_f4"], f["_was"] = "distribution", "relatedParty", kind
                else:
                    f["amount"], f["_f4"] = cap, "relatedPartyCap"
                    extra.append(dict({k: v for k, v in f.items() if k not in ("asset", "principal", "rateBp")},
                                      kind="distribution", amount=amt - cap, _f4="relatedPartyExcess", _was=kind))
                notes.append(("FLAG ownerInterestNoLoan: " if (kind == "interest" and not off("eng11flag")) else "") +
                             f"flow {i}: {kind} paid to an owner needs {what} behind it: {amt - cap} above the market "
                             f"amount is booked as a distribution")
    if extra:
        flows.extend(extra)
        sc["flows"] = flows


def _eng6_pension_rule_read(D, P, f, d):
    rows = (D.get("epc", {}).get("rules") or {}).get(P.cc, [])
    return any(in_window(r, d) and f.get("pensionPlan") in r.get("plans", []) and
               all(f.get(k) is v for k, v in r.get("requires", {}).items()) for r in rows)


def _eng7_household_interest(D, sc, nodes, alias, notes, Y, date):
    """ENG7 (eng7h; xrules.json `householdLoanInterest`), before the flows are booked.
    * an `interest` flow paid BY a household with `purpose` "home" or "investment" is added to the household's
      line under the registry key of that purpose (homeLoanInterest, investmentLoanInterest) when the model of the
      household's country reads the key (registry read_by): the model applies its own statute. Where it does not,
      a note says that no deduction is computed. Without `purpose` nothing is passed (note). The lender's side of
      the flow is booked as before.
    * a dividend from a company to a household that holds a stake in it carries that stake as `holdingBp` when the
      registry lists the key for incomes[] (requested from the concept layer for CH DBG Art. 20 Abs. 1bis)."""
    t = ((D or {}).get("x") or {}).get("householdLoanInterest") or {}
    keys = t.get("keys") or {}
    if off("eng7h") or off("flows") or REG is None or not t:
        return
    for i, f in enumerate(sc.get("flows") or []):
        kind, amt = f.get("kind"), int(f.get("amount", 0) or 0)
        src, dst = alias.get(f.get("from")), alias.get(f.get("to"))
        P = nodes.get(src[0]) if src else None
        R = nodes.get(dst[0]) if dst else None
        if amt <= 0 or f.get("_eng7h"):
            continue
        if kind == "interest" and P is not None and P.treat == "household" and keys:
            key = keys.get(str(f.get("purpose")))
            if key is None:
                notes.append(f"flow {i}: interest {amt} paid by a household without `purpose` (home | investment): "
                             f"no deduction is computed for the payer")
                continue
            f["_eng7h"] = key
            spec = P.spec if isinstance(P.spec, dict) else {}
            inner = spec.get("household") if isinstance(spec.get("household"), dict) else spec
            if REG.has("household", key) and P.cc in REG.readers.get(key, ()):
                inner[key] = int(inner.get(key, 0) or 0) + amt
                notes.append(f"flow {i}: interest {amt} paid by the household on a {f['purpose']} loan passed to its "
                             f"line as {key} (the {P.cc} model applies its own rule)")
            else:
                notes.append(f"flow {i}: interest {amt} paid by the household on a {f['purpose']} loan: the {P.cc} "
                             f"model reads no `{key}` (registry): no deduction is computed for the payer")
        elif kind == "dividend" and t.get("holdingKey") and P is not None and R is not None and \
                R.treat == "household" and P.treat in ("opaque", "model"):
            hk = t["holdingKey"]
            if hk not in f and REG.has("incomes[]", hk):
                st_ = stake_of(nodes, alias, f.get("to"), f.get("from"))
                if st_ > 0:
                    f[hk], f["_eng7h"] = st_, "holding"


def _eng7_capital_portion(D, sc, nodes, alias, notes, Y, date):
    """ENG7 (eng7c; xrules.json `capitalPortion`): a distribution, buy-back or liquidation payment of a company of
    which the flow states the part taken from contributed capital (`capitalPortion`): that part is a return of
    capital (untaxed up to the holder's `basis`, a gain above it), the rest a dividend. With the company's
    `contributedCapital` account given, the part cannot exceed what is left of the account nor, for an ordinary
    distribution, the holder's share of it. Memo lines on the company: capitalReturned, dividendPart,
    contributedCapitalRemaining."""
    cr = xrule(D, "capitalPortion", "*", date)
    flows = sc.get("flows") or []
    if not cr or off("eng7c") or off("flows") or not flows:
        return
    acct, extra = {}, []
    for i, f in enumerate(flows):
        if f.get("capitalPortion") is None or f.get("_eng7c") or \
                f.get("kind") not in ("dividend", "distribution", "buyback", "liquidation", "capitalReturn"):
            continue
        amt = int(f.get("amount", 0) or 0)
        src = alias.get(f.get("from"))
        P = nodes.get(src[0]) if src else None
        if amt <= 0 or P is None or P.kind == "household":
            continue
        port = min(amt, max(0, int(f.pop("capitalPortion"))))
        co_ = (P.spec.get("company") if isinstance(P.spec, dict) else None) or {}
        if co_.get("contributedCapital") is not None:
            total = max(0, int(co_["contributedCapital"]))
            left = acct.setdefault(P.id, total)
            sh = stake_of(nodes, alias, f.get("to"), f.get("from"))
            if f.get("kind") in ("dividend", "distribution", "capitalReturn") and sh > 0:
                port = min(port, total * sh // 10000)
            port = min(port, left)
            acct[P.id] = left - port
        kind0 = f["kind"]
        capf = dict(f, kind="capitalReturn", amount=port, paidInCapital=port, _eng7c="capitalPortion")
        f["_eng7c"] = "dividendPart"
        f["amount"] = amt - port
        if kind0 in ("buyback", "liquidation", "capitalReturn"):
            f["kind"] = "dividend"
        for k_ in ("basis", "asset", "paidInCapital"):
            f.pop(k_, None)
        if port > 0:
            extra.append(capf)
        if not hasattr(P, "gmemo"):
            P.gmemo = []
        P.gmemo.append(_memo("capitalReturned", port, cr.get("statute", ""), event=f"flow {i}"))
        P.gmemo.append(_memo("dividendPart", amt - port, cr.get("statute", ""), event=f"flow {i}"))
        if P.id in acct:
            P.gmemo.append(_memo("contributedCapitalRemaining", acct[P.id], cr.get("statute", ""), event=f"flow {i}"))
        notes.append(f"flow {i}: {kind0} {amt} from {P.id}: {port} is a return of contributed capital, "
                     f"{amt - port} a dividend ({str(cr.get('statute', ''))[:90]})")
    if extra:
        flows.extend(extra)
        sc["flows"] = flows


def _memo8(name, base, statute, event="detail"):
    b = round(float(base), 2)
    return {"oecd": "1200", "tax": f"memo: {name}", "event": event, "bearer": "memo",
            "base": int(b) if b == int(b) else b, "due": 0, "statute": statute, "by": "composer"}


def _eng8_bands(start, amount, bands):
    """tax on the slice [start, start + amount] of a schedule [[upper limit or None, rate in bp], ...]"""
    t, lo, hi, prev = 0.0, max(0.0, start), max(0.0, start) + max(0.0, amount), 0.0
    for up, bp in bands:
        top = float("inf") if up is None else float(up)
        a, b = max(lo, prev), min(hi, top)
        if b > a:
            t += (b - a) * bp / 10000
        prev = top
    return t


def _eng8_personal_tax(items, tt):
    """personal tax of [(kind, amount)] on a year's table {allowance, bands, kindBands}: the allowance goes first
    against the income taxed on the ordinary bands; a kind with its own schedule is the top slice"""
    al, kb = float(tt.get("allowance", 0) or 0), tt.get("kindBands") or {}
    ordinary = sum(a for k, a in items if k not in kb)
    used = min(al, ordinary)
    al -= used
    pos = ordinary - used
    tax = _eng8_bands(0, pos, tt["bands"])
    for k, a in items:
        if k in kb:
            u = min(al, a)
            al -= u
            tax += _eng8_bands(pos, a - u, kb[k])
            pos += a - u
    return tax


def _eng9_rec(n, alias, d, mode, inc, credit, st, char=None, name=None):
    """ENG9: what a part of `detail` hands to the engine's own routes (Plan._eng9_join)"""
    if off("eng9j") or d.get("memoOnly"):
        return
    a = alias.get(d.get("holder") or d.get("person") or "adult1")
    if not hasattr(n, "d9join"):
        n.d9join = []
    n.d9join.append({"mode": mode, "amount": float(inc), "credit": float(credit), "statute": st,
                     "person": a[1] if a else 0, "src": str(d.get("country") or "XX"), "char": char,
                     "name": name if name is not None else d.get("name"), "entity": d.get("entity")})


def _eng8_detail(D, sc, nodes, alias, notes, Y, date):
    """ENG8: the scenario section `detail` (workings an official example states item by item). Each part is computed
    by the tabled rule of the holder's country and written as memo lines on the holder's entity; the amounts do NOT
    enter the model's line (FLAG detailMemoOnly).
    * `cfc` (eng8c; xrules.json cfcDetail): a controlled foreign company's net income by item (exempt ratio, excluded
      items, tainted items, taxes item by item), the foreign tax attributable to the holder, its split and limits;
      US: the deemed-paid tax on tested income; UK: apportionment among share classes.
    * `foreignTaxCredit` (eng8f; individualCredit): an individual's credit item by item, each limited to the tax
      the item bears as the top slice, on the tax table of the example's own year (given, or tabled by name).
    * `baseCost` (eng8b; baseCost): a loss held over into repurchased shares; the deemed disposal on ceasing to be
      resident, asset by asset (and a company's deemed dividend in specie).
    * `foreignLevy`, `creditCategory` (eng8k; creditCategory): the amount of a foreign levy that is tax paid; the
      high-tax test of an inclusion and the split of a later withholding tax between the categories."""
    det = sc.get("detail")
    if not isinstance(det, dict) or off("eng8"):
        return
    X = (D or {}).get("x") or {}

    def holder(d):
        a = alias.get(d.get("holder") or d.get("person") or "adult1")
        n = nodes.get(a[0]) if a else None
        if n is None:
            notes.append(f"detail: holder {d.get('holder') or d.get('person')!r} is not in the scenario: skipped")
        return n

    def put(n, name, v, st, ev):
        if not hasattr(n, "gmemo"):
            n.gmemo = []
        n.gmemo.append(_memo8(name, v, st, event=ev))

    def num(d, k, dflt=0.0):
        v = d.get(k)
        return float(v) if isinstance(v, (int, float)) and not isinstance(v, bool) else dflt

    used = False
    # ---- controlled foreign company detail
    for j, d in enumerate(det.get("cfc") or [] if not off("eng8c") else []):
        n = holder(d)
        if n is None:
            continue
        r = xrule(D, "cfcDetail", n.cc, date)
        if not r:
            notes.append(f"detail cfc {j}: no cfcDetail rule tabled for {n.cc}: FLAG cfcDetailNotTabled")
            continue
        st, ev, share = r.get("statute", ""), f"cfc {d.get('name', j)}", num(d, "shareBp", 10000) / 10000
        used = True
        if r.get("mode") == "netIncome":
            hk = "individual" if n.kind == "household" else "company"
            net = tainted = itax = 0.0
            for it in d.get("items") or []:
                amt, ex = num(it, "amount"), 0.0
                er = it.get("exemptRatio")
                if er == "foreignDividend":
                    er = (r.get("foreignDividendRatio") or {}).get(hk)
                if isinstance(er, (list, tuple)) and len(er) == 2 and er[1]:
                    ex = amt * er[0] / er[1]
                if it.get("excluded"):
                    if it["excluded"] not in (r.get("exclusions") or []):
                        notes.append(f"detail cfc {j}: exclusion {it['excluded']!r} is not tabled for {n.cc}: "
                                     f"FLAG cfcExclusionNotTabled (item kept in net income)")
                    else:
                        ex = amt
                net += amt - ex
                if it.get("tainted"):
                    tainted += amt - ex
                for t in it.get("taxes") or []:
                    itax += num(t, "amount") - num(t, "credit")
                if ex and not it.get("excluded"):
                    put(n, f"cfcExemptPortion {it.get('name', it.get('kind', ''))}".strip(), ex, st, ev)
                if it.get("name"):
                    put(n, f"cfcItemIncluded {it['name']}", amt - ex, st, ev)
            for lt in d.get("lowerTier") or []:      # a lower-tier company's net income and taxes on the same income
                net += num(lt, "netIncome")
                itax += num(lt, "foreignTax")
            inc = net * share
            ft, fl = num(d, "foreignTax"), num(d, "foreignLawTaxableIncome")
            ratio = net / fl if fl > net > 0 else 1.0
            attr = (ft * ratio + itax) * share
            put(n, "cfcNetIncome", net, st, ev)
            put(n, "cfcIncluded", inc, st, ev)
            put(n, "cfcForeignTaxAttributable", attr, st, ev)
            _eng9_rec(n, alias, d, "cfc", inc, attr, st)
            tin = tainted * share
            if inc > 0 and tainted > 0:
                tt_ = attr * tin / inc
                put(n, "cfcForeignTaxOnNonTainted", attr - tt_, st, ev)
                put(n, "cfcForeignTaxOnTainted", tt_, st, ev)
            hti, hnt = num(d, "holderTaxableIncome"), num(d, "holderNormalTax")
            tot = attr + num(d, "otherForeignTax")
            if "otherForeignTax" in d:
                put(n, "foreignTaxPotentiallyQualifying", tot, st, ev)
            if hti > 0 and hnt > 0:
                if tainted > 0:
                    put(n, "cfcTaintedTaxLimit", tin * hnt / hti, st, ev)
                cap = min(1.0, (inc + num(d, "otherForeignIncome")) / hti) * hnt
                put(n, "foreignTaxCreditLimit", cap, st, ev)
                put(n, "foreignTaxCreditAllowed", min(tot, cap), st, ev)
        elif r.get("mode") == "testedIncome":
            ig = r.get("incomeGroups") if not off("eng9k") else None      # ENG9: s. 960 (a), 26 CFR 1.960-2 (b)
            if isinstance(ig, dict) and d.get("incomeGroups"):
                tot_dp = 0.0
                for g_ in d["incomeGroups"]:
                    ni_, in_, tx_ = num(g_, "netIncome"), num(g_, "inclusion"), num(g_, "taxes")
                    fr_ = min(1.0, in_ / ni_) if (ni_ > 0 and in_ > 0) else 0.0
                    nm_ = str(g_.get("name", ""))
                    put(n, f"cfcSubpartFInclusionFractionBp {nm_}".strip(), round(fr_ * 10000), ig.get("statute", st), ev)
                    put(n, f"cfcSubpartFDeemedPaidTax {nm_}".strip(), tx_ * fr_, ig.get("statute", st), ev)
                    tot_dp += tx_ * fr_
                    _eng9_rec(n, alias, d, "subpartF", in_, tx_ * fr_, st, name=nm_ or d.get("name"))
                put(n, "cfcSubpartFDeemedPaidTaxTotal", tot_dp, ig.get("statute", st), ev)
            pt_ = d.get("previouslyTaxedDistribution")
            if isinstance(pt_, dict) and not off("eng9d") and r.get("ptepDisallowBp") is not None and \
                    str(date) >= str(r.get("ptepFrom", "")):
                tx_ = num(pt_, "foreignTaxes")
                dis_ = tx_ * int(r["ptepDisallowBp"]) / 10000
                put(n, "ptepForeignTaxDisallowed", dis_, r.get("ptepStatute", st), ev)
                put(n, "ptepForeignTaxCreditable", tx_ - dis_, r.get("ptepStatute", st), ev)
            if not any(k_ in d for k_ in ("testedIncome", "testedTaxes", "holderInclusion",
                                          "holderAggregateTestedIncome")) and \
                    (d.get("incomeGroups") or isinstance(pt_, dict)) and not off("eng9k"):
                continue
            agg, incl = num(d, "holderAggregateTestedIncome"), num(d, "holderInclusion")
            pct = min(1.0, incl / agg) if agg > 0 else 0.0
            tx = num(d, "testedTaxes") * share
            put(n, "cfcInclusionPercentageBp", round(pct * 10000), st, ev)
            put(n, "cfcTestedForeignTaxes", tx, st, ev)
            put(n, "cfcDeemedPaidTax", tx * pct * int(r.get("deemedPaidBp", 10000)) / 10000, st, ev)
            _eng9_rec(n, alias, d, "tested", num(d, "testedIncome") * share * pct, tx * pct, st)
        elif r.get("mode") == "apportion":
            if isinstance(d.get("chainBp"), list) and d["chainBp"]:      # relevant interest through a chain: P x S
                ri = 10000.0
                for b_ in d["chainBp"]:
                    ri = ri * float(b_) / 10000
                put(n, "cfcRelevantInterestBp", ri, st, ev)
            cp = num(d, "chargeableProfits")
            left, incd, cls = cp, 0.0, d.get("classes") or []
            for c_ in cls:
                if c_.get("fixedRateBp") is not None:
                    v = min(left, num(c_, "nominal") * num(c_, "fixedRateBp") / 10000)
                    left -= v
                    c_["_v"] = v
            tot_o = sum(num(c_, "shareBp", 10000) for c_ in cls if c_.get("fixedRateBp") is None) or 1.0
            for c_ in cls:
                v = c_.pop("_v", None)
                if v is None:
                    v = left * num(c_, "shareBp", 10000) / tot_o
                put(n, f"cfcApportioned {c_.get('name', '')}".strip(), v, st, ev)
                if c_.get("relevant"):
                    incd += v
            put(n, "cfcIncluded", incd, st, ev)
            _eng9_rec(n, alias, d, "cfc", incd, num(d, "creditableTax") * incd / cp if cp > 0 else 0.0, st)
            if cp > 0:
                put(n, "cfcIncludedShareBp", round(incd / cp * 10000), st, ev)
                if "creditableTax" in d:
                    put(n, "cfcCreditableTax", num(d, "creditableTax") * incd / cp, st, ev)
    for j, d in enumerate(det.get("foreignDividend") or [] if not off("eng8c") else []):
        n = holder(d)
        if n is None:
            continue
        r = xrule(D, "cfcDetail", n.cc, date)
        er = ((r or {}).get("foreignDividendRatio") or {}).get("individual" if n.kind == "household" else "company")
        if not er:
            notes.append(f"detail foreignDividend {j}: no exempt ratio tabled for {n.cc}: FLAG foreignDividendRatioNotTabled")
            continue
        st, ev, amt = r.get("statute", ""), f"foreignDividend {d.get('name', j)}", num(d, "amount")
        used = True
        ex = amt * er[0] / er[1]
        put(n, "foreignDividendExemptPortion", ex, st, ev)
        put(n, "foreignDividendTaxablePortion", amt - ex, st, ev)
        if "marginalRateBp" in d:
            tx = (amt - ex) * num(d, "marginalRateBp") / 10000
            put(n, "foreignDividendNormalTax", tx, st, ev)
            if amt > 0:
                put(n, "foreignDividendEffectiveRateBp", round(tx / amt * 10000), st, ev)
    # ---- an individual's foreign tax credit, item by item
    for j, d in enumerate(det.get("foreignTaxCredit") or [] if not off("eng8f") else []):
        n = holder(d)
        if n is None:
            continue
        r = xrule(D, "individualCredit", n.cc, date) or {}
        tt = d.get("taxTable")
        if not isinstance(tt, dict):
            tt = (r.get("tables") or {}).get(str(d.get("taxYear")))
        if not isinstance(tt, dict) or not tt.get("bands"):
            notes.append(f"detail foreignTaxCredit {j}: no tax table for {n.cc} {d.get('taxYear')!r} (give `taxTable` "
                         f"{{allowance, bands, kindBands}} or a tabled `taxYear`): FLAG taxTableRequired")
            continue
        if not r:
            notes.append(f"detail foreignTaxCredit {j}: no individualCredit rule tabled for {n.cc}: "
                         f"FLAG individualCreditNotTabled")
            continue
        st, ev = r.get("statute", ""), f"foreignTaxCredit {d.get('taxYear', '')}".strip()
        used = True
        rem = [(str(it.get("kind", "other")), num(it, "amount"), num(it, "foreignTax"),
                str(it.get("name", it.get("kind", i_)))) for i_, it in enumerate(d.get("income") or [])]
        total = _eng8_personal_tax([(k, a) for k, a, _, _ in rem], tt)
        put(n, "taxBeforeCredit", total, st, ev)
        fo = [x for x in rem if x[2] > 0]
        if r.get("order", "highestForeignRateFirst") == "highestForeignRateFirst":
            fo.sort(key=lambda x: -(x[2] / x[1] if x[1] else 0))
        cr_tot = ft_tot = 0.0
        for x in fo:
            w = _eng8_personal_tax([(k, a) for k, a, _, _ in rem], tt)
            rem.remove(x)
            marg = w - _eng8_personal_tax([(k, a) for k, a, _, _ in rem], tt)
            cr = min(x[2], marg)
            cr_tot, ft_tot = cr_tot + cr, ft_tot + x[2]
            put(n, f"marginalTax {x[3]}", marg, st, ev)
            put(n, f"foreignTaxCredit {x[3]}", cr, st, ev)
        put(n, "foreignTaxCredit", cr_tot, st, ev)
        put(n, "unrelievedForeignTax", ft_tot - cr_tot, st, ev)
        put(n, "netTax", total - cr_tot, st, ev)
        for x in fo:
            _eng9_rec(n, alias, d, "item", x[1], x[2], st, char=x[0], name=x[3])
    # ---- base cost rules
    for j, d in enumerate(det.get("baseCost") or [] if not off("eng8b") else []):
        n = holder(d)
        if n is None:
            continue
        r = xrule(D, "baseCost", n.cc, date)
        what = d.get("rule")
        rr = (r or {}).get(what) if isinstance((r or {}).get(what), dict) else None
        if not rr:
            notes.append(f"detail baseCost {j}: rule {what!r} is not tabled for {n.cc}: FLAG baseCostRuleNotTabled")
            continue
        st, ev = rr.get("statute", ""), f"baseCost {what} {d.get('name', j)}"
        used = True
        if what == "washSale":
            so, re_ = d.get("sold") or {}, d.get("repurchase") or {}
            loss = max(0.0, num(so, "baseCost") - num(so, "proceeds"))
            within = abs(num(re_, "daysFromSale", 10 ** 6)) <= int(rr.get("days", 0))
            su, ru = num(so, "units", 1), num(re_, "units", num(so, "units", 1))
            frac = min(1.0, ru / su) if (within and su > 0) else 0.0
            put(n, "capitalLossBeforeRule", loss, st, ev)
            put(n, "lossHeldOver", loss * frac, st, ev)
            put(n, "allowableCapitalLoss", loss - loss * frac, st, ev)
            put(n, "repurchasedBaseCost", num(re_, "cost") + loss * frac, st, ev)
        elif what == "exit":
            tg = tmv = 0.0
            for a_ in d.get("assets") or []:
                g = 0.0 if a_.get("kind") in (rr.get("excludedKinds") or []) else num(a_, "marketValue") - num(a_, "baseCost")
                tg, tmv = tg + g, tmv + num(a_, "marketValue")
                put(n, f"exitGain {a_.get('name', a_.get('kind', ''))}".strip(), g, st, ev)
                put(n, f"exitBaseCostAfter {a_.get('name', a_.get('kind', ''))}".strip(),
                    num(a_, "baseCost") if a_.get("kind") in (rr.get("excludedKinds") or []) else num(a_, "marketValue"), st, ev)
            put(n, "exitGainTotal", tg, st, ev)
            if n.kind != "household" and rr.get("companyDeemedDividend") and "liabilities" in d:
                dv = max(0.0, tmv - num(d, "liabilities") - num(d, "contributedCapital"))
                put(n, "exitDeemedDividendInSpecie", dv, rr.get("companyDeemedDividend"), ev)
        elif what == "postponedGain":      # a postponed net gain brought back as the assets are disposed of
            gains = [float(x) for x in d.get("gains") or []]
            tot_, post = sum(g_ for g_ in gains if g_ > 0), num(d, "postponed")
            left_ = post
            for i_ in d.get("disposed") or []:
                i_ = int(i_)
                part = post * gains[i_] / tot_ if tot_ > 0 and 0 <= i_ < len(gains) and gains[i_] > 0 else 0.0
                left_ -= part
                put(n, f"postponedGainAccruing {i_ + 1}", part, st, ev)
            put(n, "postponedGainRemaining", left_, st, ev)
        elif what == "participationExclusion" and not off("eng9k"):
            # ENG9: the interest held directly by the person and its group companies immediately before the disposal,
            # the part of it held for the minimum period, the buyer (not a resident, not a CFC, not connected) and
            # the consideration against market value; a company ceasing to be a CFC through such a disposal
            hs = d.get("holdings") if isinstance(d.get("holdings"), list) else \
                [{"interestBp": d.get("interestBp", 0), "heldMonths": d.get("heldMonths", 0)}]
            mn_bp, mn_m = int(rr.get("minInterestBp", 0)), int(rr.get("minMonths", 0))
            tot_bp = sum(num(h_, "interestBp") for h_ in hs)
            long_bp = sum(num(h_, "interestBp") for h_ in hs if num(h_, "heldMonths") >= mn_m)
            by_ = d.get("buyer") if isinstance(d.get("buyer"), dict) else {}
            buyer_ok = by_.get("resident") is False and not by_.get("cfc") and not by_.get("connected")
            cons = d.get("consideration")
            cons_t = sum(float(x_) for x_ in cons) if isinstance(cons, list) else num(d, "consideration")
            price_ok = not ("marketValue" in d and cons is not None and cons_t < num(d, "marketValue"))
            if "marketValue" not in d or cons is None:
                notes.append(f"detail baseCost {j}: consideration against market value not given: taken as met")
            ok_ = tot_bp >= mn_bp and long_bp >= mn_bp and buyer_ok and price_ok and not d.get("headquarterCompany")
            put(n, "participationInterestPercent", tot_bp / 100, st, ev)
            put(n, "participationMinInterestMet", 1 if tot_bp >= mn_bp else 0, st, ev)
            put(n, "participationExclusionApplies", 1 if ok_ else 0, st, ev)
            if cons is not None:
                put(n, "considerationTotal", cons_t, st, ev)
            res_ = [float(x_) for x_ in d.get("results") or []]
            gain_, loss_ = sum(x_ for x_ in res_ if x_ > 0), -sum(x_ for x_ in res_ if x_ < 0)
            if res_:
                put(n, "capitalGainDisregarded", gain_ if ok_ else 0, st, ev)
                put(n, "capitalLossDisregarded", loss_ if ok_ else 0, st, ev)
                put(n, "capitalGainAfterRule", 0 if ok_ else gain_, st, ev)
                put(n, "capitalLossAfterRule", 0 if ok_ else loss_, st, ev)
            if "ceasesCfc" in d and rr.get("exitWaiver"):
                put(n, "cfcExitChargeWaived", 1 if (ok_ and d.get("ceasesCfc")) else 0, rr["exitWaiver"], ev)
    # ---- foreign levies and the categories of the US credit
    kr = None if off("eng8k") else X.get("creditCategory")
    for j, d in enumerate(det.get("foreignLevy") or [] if kr else []):
        n = holder(d)
        r = xrule(D, "creditCategory", n.cc, date) if n is not None else None
        if not r:
            if n is not None:
                notes.append(f"detail foreignLevy {j}: no creditCategory rule tabled for {n.cc}: FLAG levyRuleNotTabled")
            continue
        st, ev = r.get("levyStatute", r.get("statute", "")), f"foreignLevy {d.get('name', j)}"
        used = True
        cr = sum(float(x) for x in d.get("creditsReducingLiability") or [])
        rf = num(d, "refundReasonablyCertain")
        put(n, "foreignLevyCreditsTotal", cr, st, ev)
        put(n, "foreignLevyRefundValue", rf, st, ev)
        paid_ = max(0.0, num(d, "liability") - cr - rf)
        alts = [a_ for a_ in (d.get("alternatives") or []) if isinstance(a_, dict)]
        if alts:      # an amount above the income tax of the least costly alternative is not compulsory
            best = min(alts, key=lambda a_: num(a_, "incomeTax") + num(a_, "otherCost"))
            comp_ = min(paid_, num(best, "incomeTax"))
            put(n, "foreignLevyNoncompulsory", paid_ - comp_, st, ev)
            paid_ = comp_
        if "paidByOverpayment" in d:
            put(n, "foreignLevyPaidByOverpayment", num(d, "paidByOverpayment"), st, ev)
        put(n, "foreignIncomeTaxPaid", paid_, st, ev)
    for j, d in enumerate(det.get("creditCategory") or [] if kr else []):
        n = holder(d)
        r = xrule(D, "creditCategory", n.cc, date) if n is not None else None
        if not r:
            if n is not None:
                notes.append(f"detail creditCategory {j}: no creditCategory rule tabled for {n.cc}: FLAG categoryRuleNotTabled")
            continue
        st, ev = r.get("statute", ""), f"creditCategory {d.get('name', j)}"
        used = True
        rate = num(d, "rateBp", float(r.get("rateBp", 0))) / 10000
        netinc = num(d, "inclusion") - num(d, "expenses")
        thr = rate * netinc
        wh = num(d, "laterWithholding")
        tax0 = num(d, "foreignTax") - num(d, "foreignTaxRefund")
        tot = tax0 + (wh if d.get("withholdingInTest", True) else 0.0)
        put(n, "categoryNetIncome", netinc, st, ev)
        put(n, "highTaxThreshold", thr, st, ev)
        put(n, "categoryForeignTax", tot, st, ev)
        put(n, "categoryIncomeNetOfForeignTax", netinc - tot, st, ev)
        high0 = tax0 > thr
        put(n, "highTaxAtInclusion", 1 if high0 else 0, st, ev)
        put(n, "highTaxKickOut", 1 if tot > thr else 0, st, ev)
        put(n, "incomeGeneralCategory", 1 if tot > thr else 0, st, ev)
        if wh > 0:
            pas = 0.0 if high0 else min(wh, max(0.0, thr - tax0))
            put(n, "withholdingPassive", pas, st, ev)
            put(n, "withholdingGeneral", wh - pas, st, ev)
    if used and (det.get("memoOnly") or not any(getattr(n_, "d9join", None) for n_ in nodes.values())):
        notes.append("detail: memo lines only; the amounts do not enter the models' lines: FLAG detailMemoOnly")


def _eng6_prepass(D, sc, nodes, alias, notes, Y, date):
    """ENG6 (2026-11-26), before the flows are booked.
    * eng6p (data/employer_pension_caps.json `default.aboveOrdinaryPay: "flag"`): employer pension contributions
      to one person from one payer in the year, for which no read statutory rule was applied (no row of the
      pension table, no cap of xrules employerPensionCap), that exceed the person's ordinary pay (salary and bonus
      flows from that payer plus the wages on the person's line) are FLAGGED: the result carries `flags`. No tax
      is invented: the limits of the country were not read.
    * eng6r (xrules.json `capitalReturn`): a return of capital is untaxed only up to the capital: the part above
      the company's `paidInCapital` is a distribution; of the rest, the part above the holder's `basis` is a gain.
      With neither fact given the flow is booked as before and FLAGGED."""
    flows = sc.get("flows") or []
    dflt = (D.get("epc", {}).get("default") or {})
    if dflt.get("aboveOrdinaryPay") == "flag" and not off("eng6p") and not off("flows"):
        pay, pen = {}, {}
        for i, f in enumerate(flows):
            kind, amt = f.get("kind"), int(f.get("amount", 0) or 0)
            src, dst = alias.get(f.get("from")), alias.get(f.get("to"))
            P = nodes.get(src[0]) if src else None
            R = nodes.get(dst[0]) if dst else None
            if P is None or R is None or P.kind == "household" or R.kind != "household" or amt <= 0:
                continue
            key = (src[0], dst[0], dst[1])
            if kind in ("salary", "bonus") or f.get("character") == "wages":
                pay[key] = pay.get(key, 0) + amt
            elif kind == "pensionContribution":
                if f.get("_eng5p") or f.get("_f4") == "pensionCap" or \
                        _eng6_pension_rule_read(D, P, f, f.get("date") or date):
                    continue          # a read rule decided this contribution
                pen.setdefault(key, []).append((i, amt))
        for key, lst in pen.items():
            P, R = nodes[key[0]], nodes[key[1]]
            total = sum(a for _, a in lst)
            spec = R.spec if isinstance(R.spec, dict) else {}
            inner = spec.get("household") if isinstance(spec.get("household"), dict) else spec
            ads = inner.get("adults") or []
            a = ads[min(key[2], len(ads) - 1)] if ads else {}
            try:
                line = cv(int(a.get("wages", 0) or 0), R.cc, getattr(P, "amt_cc", P.cc))
            except Exception:
                line = 0
            ordinary = pay.get(key, 0) + line
            if total * 10000 > ordinary * int(dflt.get("payMultipleBp", 10000)):
                notes.append(f"FLAG pensionAbovePay: flow {lst[0][0]}: employer pension contributions {total} from "
                             f"{key[0]} to adult{key[2] + 1} exceed that person's ordinary pay ({ordinary}); no "
                             f"statutory limit is read for {P.cc} {Y} (employer_pension_caps.json: status unread): "
                             f"not a verified tax saving")
    cr = xrule(D, "capitalReturn", "*", date)
    if cr and not off("eng6r"):
        extra = []
        for i, f in enumerate(flows):
            if f.get("kind") != "capitalReturn" or f.get("_eng6") or f.get("character"):
                continue
            amt = int(f.get("amount", 0) or 0)
            src = alias.get(f.get("from"))
            P = nodes.get(src[0]) if src else None
            if amt <= 0 or (P is not None and P.kind == "household"):
                continue
            pic, bas = f.get("paidInCapital"), f.get("basis")
            if pic is None and bas is None:
                if cr.get("noCapital") == "flag":
                    notes.append(f"FLAG capitalReturnNoCapital: flow {i}: capital returned ({amt}) with neither "
                                 f"`paidInCapital` nor `basis`: booked untaxed, but only capital paid in can be "
                                 f"returned free of tax; not a verified tax saving")
                continue
            f["_eng6"] = "capitalReturn"
            if pic is not None and amt > int(pic):
                over = amt - int(pic)
                amt = int(pic)
                extra.append(dict({k: v for k, v in f.items() if k not in ("basis", "paidInCapital", "asset")},
                                  kind="distribution", amount=over, _eng6="capitalReturnDistribution"))
                notes.append(f"flow {i}: {over} of the capital returned is above the capital paid in ({int(pic)}): "
                             f"a distribution ({cr['statute'][:80]})")
            if bas is not None and amt > int(bas):
                gain = amt - int(bas)
                amt = int(bas)
                extra.append(dict({k: v for k, v in f.items() if k not in ("basis", "paidInCapital")},
                                  amount=gain, character="gain", _eng6="capitalReturnGain"))
                notes.append(f"flow {i}: {gain} of the capital returned is above the holder's basis ({int(bas)}): "
                             f"a gain ({cr['statute'][:80]})")
            f["amount"] = amt
        if extra:
            sc.setdefault("flows", []).extend(extra)


def _eng6_nowhere_wages(D, sc, n, one, Y, notes):
    """ENG6 (eng6w; xrules.json `wagesWhereWorked`): the wages on the line of a person resident nowhere are taxed
    where the work is done, on a non-resident's return (the rule the flow loop already applies to salary flows):
    the adult's `workCountry`, else the scenario's country when the adult has days of presence there. With no
    place of work the wages stay untaxed and the result is FLAGGED."""
    date = law_date(sc, Y, f"{Y}-12-31")
    r = xrule(D, "wagesWhereWorked", "*", date)
    if not r or off("eng6w"):
        return
    tgt = one.get("household") if isinstance(one.get("household"), dict) else one
    ads = tgt.get("adults") or []
    a = ads[0] if ads else {}
    w = int(a.get("wages", 0) or 0)
    if w <= 0:
        return
    days = {cc_norm(k): int(v) for k, v in (a.get("days") or {}).items()}
    wc = cc_norm(a["workCountry"]) if a.get("workCountry") else (n.cc if days.get(n.cc, 0) > 0 else None)
    if wc is None:
        n.notes.append(f"FLAG wagesNoPlaceOfWork: wages {w} of a person resident nowhere with no `workCountry` and "
                       f"no days in {n.cc}: taxed nowhere; not a verified tax saving")
        return
    n.src.append({"kind": "wages", "cc": wc, "amount": cv(w, n.cc, wc), "person": 0, "flow": -1})
    n.notes.append(f"wages {w} of a person resident nowhere are taxed in {wc}, where the work is done, on a "
                   f"non-resident's return ({r['statute'][:90]})")


def apply_flows(D, sc, nodes, alias, notes, Y, treaties=True):
    date = law_date(sc, Y, sc.get("date") or f"{Y}-07-01")
    _eng7_pension_general(D, sc, nodes, alias, notes, Y, date)
    _eng5_pension_prepass(D, sc, nodes, alias, notes, Y, date)
    _f4_prepass(D, sc, nodes, alias, notes, Y, date)
    _eng7_household_interest(D, sc, nodes, alias, notes, Y, date)
    _eng7_capital_portion(D, sc, nodes, alias, notes, Y, date)
    _eng8_detail(D, sc, nodes, alias, notes, Y, date)
    _eng6_prepass(D, sc, nodes, alias, notes, Y, date)
    for i, f in enumerate(sc.get("flows") or []):
        kind, amt = f.get("kind"), int(f.get("amount", 0))
        src = alias.get(f.get("from"))
        dst = alias.get(f.get("to"))
        P = nodes.get(src[0]) if src else None
        R = nodes.get(dst[0]) if dst else None
        ded_src = bool(f.get("deductible"))     # ENG3: the payer deducted the payment (dividendsDeductibleAtSource)
        kx_p = kx_r = None                      # ENG41: the instrument's label in each state (flow field kindIn)
        if f.get("kindIn") is not None:
            kx_p, kx_r = _eng41_labels(f, P, R, kind, i, notes)
        if src is None and f.get("from") not in (None, "outside", "third"):
            notes.append(f"flow {i}: unknown payer {f.get('from')}")
        if dst is None and f.get("to") not in (None, "outside", "third"):
            notes.append(f"flow {i}: unknown recipient {f.get('to')}")
        # amounts are in the currency of the payer's country (else fromCountry, else the recipient's)
        fcc = cc_norm(f.get("currencyOf") or (getattr(P, "amt_cc", P.cc) if P is not None else None) or
                      f.get("fromCountry") or (getattr(R, "amt_cc", R.cc) if R is not None else sc.get("country")))
        if kind == "supply":
            supply_flow(D, sc, i, f, P, R, Y, date, notes, fcc)
            continue
        if kind == "gift" and P is not None and P.treat in ("opaque", "model") and R is not None and \
                stake_of(nodes, alias, f.get("to"), f.get("from")) > 0:
            # a company's transfer to its own shareholder for nothing is a distribution of its profit (UK CTA 2010
            # s. 1000 (1) B and s. 1064; DE KStG s. 8 (3) and EStG s. 20 (1) no. 1; US IRC ss. 301, 316; FR CGI
            # art. 109): booked as a distribution, not a gift
            kind = "distribution"
            notes.append(f"flow {i}: a company's gift to its own shareholder is booked as a distribution")
        if kind in ("salary", "bonus") and R is not None and R.kind != "household":
            # an entity is not an employee: what it receives for work is a fee for services
            kind = "services"
            notes.append(f"flow {i}: {f.get('kind')} paid to an entity is booked as a fee for services")
        to_partner = None
        if P is not None and P.treat == "transparent" and R is not None and not f.get("character") and \
                kind in PARTNER_ALL.get(P.cc, PARTNER_WORK):
            to_partner = next((o for o, _ in P.owners if alias.get(o) == dst), None)
        basis = int(f.get("basis", 0))
        amt_r = cv(amt, fcc, R.cc) if R is not None else amt
        basis_r = cv(basis, fcc, R.cc) if R is not None else basis
        pay_cc = P.cc if P is not None else cc_norm(f.get("sourceCountry") or f.get("fromCountry") or fcc)
        amt_p = cv(amt, fcc, pay_cc)
        basis_p = cv(basis, fcc, pay_cc)
        if kx_r:
            kind = kx_r                         # ENG41: the recipient's state reads its own label
        char = (f.get("character") or char_of(D, R.cc, kind, P.treat if P else None)) if R is not None else None
        if P is not None and P.cc == "AU" and P.kind == "trust" and kind in ("dividend", "distribution"):
            if not P.owners:
                raise ValueError("trust distributions require represented beneficiary entitlement")
            char = "none"  # included through present entitlement, not a second cash-flow inclusion
        asset = f.get("asset") or {}
        # ---- estate tax of the state where an inherited asset is situated (decedent resident elsewhere)
        if kind == "inheritance" and asset.get("situs"):
            sc_ = cc_norm(asset["situs"])
            dec = cc_norm(f.get("fromCountry") or (P.cc if P else ""))
            r = (((D["x"].get("situs") or {}).get(sc_) or {}).get("estate") or {})
            if dec != sc_ and asset.get("kind") in (r.get("situs") or []):
                due, st = estate_tax(D, sc_, cv(amt, fcc, sc_), date)
                extra_entry(sc, f"estate@{sc_}", sc_, (meta(sc_) or {}).get("currency"),
                            {"oecd": "4300", "tax": "estate tax on a non-resident's local assets", "event": f"flow {i}",
                             "bearer": "estate", "due": due, "statute": st, "by": "composer"})
        if kx_p:
            kind = kx_p                         # ENG41: the payer's state reads its own label (also withholding)
        # ---- payer side
        if P is not None:
            pc = P.cc
            amt, basis = amt_p, basis_p          # payer side: the payer's currency
            if kind in ("dividend", "distribution"):
                P.distributions = getattr(P, "distributions", 0) + max(0, amt)
            if rule(D, pc, kind, "payerGain") == "gain":
                g = amt - basis
                if P.treat == "household":
                    a = f.get("asset") or {}
                    if a and exe_of(pc) and probe(pc, Y, "disp" if off("f4") else f"disp:{_kind11(a)}"):
                        P.lists["disposals"].append(disposal_rec(a, f, amt, basis, src[1], False))
                    else:
                        land_household(D, P, src[1], "gain", g, f, Y, notes)
                    P.flow_attrs("adult", src[1], f)
                elif P.treat == "transparent":
                    P.ledger.append(("gain", g, {"flow": i}))
                elif P.treat in ("opaque", "model", "pe"):
                    P.addv("profit", g)
                    P.flow_attrs("company", 0, f)
            if rule(D, pc, kind, "payerPurchase") and f.get("asset"):
                a = f["asset"]
                rec = {"kind": a.get("kind", "other"), "price": amt,
                       **{k: a[k] for k in ("assessed", "firstHome", "additionalHome", "nonResident", "region",
                                            "used") if k in a}}
                if REG is not None and not off("flows"):
                    for k, v in REG.attrs("purchases[]", [(a, False), (f, True)]).items():
                        rec.setdefault(k, v)
                P.lists["purchases"].append(rec)
            if P.treat == "household":
                ded = rule(D, pc, kind, "householdPayer")
                if ded in ("pensionContributions", "charitable"):
                    P.addv(ded, amt)
            else:
                ded = rule(D, pc, kind, "payer")
                if f.get("deductible") is not None:
                    ded = "deductible" if f["deductible"] else "nondeductible"
                # a payment deducted here and not taxed as ordinary income at the recipient abroad
                if ded == "deductible" and R is not None and R.cc != pc and char in ("dividend", "none", "branch"):
                    ah = xrule(D, "antihybrid", pc, date) or (_eng41_ah(pc, date) if kx_p else None)
                    if ah and ah.get("deny"):
                        ded = "nondeductible"
                        P.notes.append(f"flow {i}: deduction denied: mismatch ({ah['statute'][:100]})")
                    else:
                        ar = xrule(D, "antihybrid", R.cc, date) or (_eng41_ah(R.cc, date) if kx_p else None)
                        psd = xrule(D, "antihybrid", "EU-PSD" if R.cc in EU else R.cc, date)
                        if ar and ar.get("include") or (char == "dividend" and (
                                psd and psd.get("dividendDeductedTaxed") or ar and ar.get("dividendDeductedTaxed"))):
                            st = (ar or psd)["statute"] if (ar and ar.get("include")) else psd["statute"]
                            char = "other"
                            R.notes.append(f"flow {i}: included as ordinary income: deducted by the payer ({st[:100]})")
                # an entity without control functions earns no more than a risk-free return on its capital
                if ded == "deductible" and R is not None and R.kind != "household" and \
                        R.spec.get("controlFunctions") is False and \
                        kind in ("interest", "managementFee", "premium", "services", "royalty"):
                    tp = xrule(D, "transferPricing", pc, date) or xrule(D, "transferPricing", "*", date)
                    if tp:
                        cap = cv(max(0, int(R.spec.get("capital", 0))) * int(R.spec.get("riskFreeBp", tp.get("riskFreeBp", 300)))
                                 // 10000, R.cc, pc)
                        if amt > cap:
                            P.addv("addBacks", amt - cap)
                            P.notes.append(f"flow {i}: {amt - cap} above a risk-free return on the recipient's "
                                           f"capital not deductible ({tp['statute'][:90]})")
                ded_src = ded == "deductible"
                if P.treat == "transparent" and to_partner is not None:
                    # the partner's share of the profit allocated ahead of the others (PARTNER_WORK, PARTNER_ALL)
                    P.ledger.append(("business", -amt, {"flow": i}))
                    if not hasattr(P, "pref"):
                        P.pref = []
                    P.pref.append((to_partner, amt, i))
                    P.notes.append(f"flow {i}: {kind} to partner {to_partner} is that partner's share of the profit")
                elif P.treat == "transparent":
                    if ded in ("deductible", "nondeductible"):
                        P.ledger.append(("business", -amt if ded == "deductible" else 0, {"flow": i}))
                elif ded == "deductible":
                    P.addv("profit", -amt)
                    if kind == "interest":
                        P.addv("interestExpense", amt)
                elif ded == "nondeductible":
                    P.addv("profit", -amt)
                    P.addv("addBacks", amt)
                if kind in ("dividend", "distribution") and P.treat in ("opaque", "model"):
                    P.addv("dividendsPaid", amt)
                if kind in ("salary", "bonus") and P.treat in ("opaque", "model"):
                    P.notes.append(f"flow {i}: employer contributions on {kind} are booked on the employee's "
                                   f"household line, not on company payroll")
        # ---- cross-border?
        rc = R.cc if R is not None else cc_norm(f.get("toCountry") or (P.cc if P else sc.get("country")))
        pcc = P.cc if P is not None else cc_norm(f.get("fromCountry") or (R.cc if R else sc.get("country")))
        if f.get("sourceCountry"):
            pcc = cc_norm(f["sourceCountry"])
        # ENG3 (eng3c): the scenario states the foreign tax on an inflow from outside (flow `foreignTax`, an amount,
        # or `foreignTaxRateBp`); a source state that is not named is "XX" (no treaty, no model, no withholding run)
        stated = not off("eng3c") and P is None and R is not None and \
            (f.get("foreignTax") is not None or f.get("foreignTaxRateBp") is not None)
        if stated and not f.get("fromCountry") and not f.get("sourceCountry"):
            pcc = "XX"
        gsrc = None
        if kind == "sale" and R is not None and (asset.get("issuerCountry") or asset.get("localValueBp")):
            gsrc = cc_norm(asset.get("issuerCountry") or "")
            loc = {cc_norm(k): int(v) for k, v in (asset.get("localValueBp") or {}).items()}
            for c, v in loc.items():     # an indirect transfer: the country whose assets give the value
                if c != gsrc and c != R.cc:
                    gsrc = c if not gsrc or gsrc == R.cc else gsrc
            if gsrc and gsrc != R.cc:
                pcc = gsrc
        # F3: a former state of residence that keeps taxing the gain for some years (xrules exitOnMove `trailing`)
        tsrc = cc_norm(asset.get("formerResidenceTax") or "") if kind == "sale" and R is not None else ""
        if tsrc and tsrc != R.cc:
            gsrc = pcc = tsrc
        cross = rc != pcc and (P is not None or f.get("fromCountry") or f.get("sourceCountry") or gsrc or stated)
        to_company = R is not None and R.treat not in ("household", "nowhere") or (
            R is not None and R.treat == "nowhere" and R.kind != "household")
        stake = int(f.get("stakeBp", stake_of(nodes, alias, f.get("to"), f.get("from")) if P else 0))
        if to_partner is not None:
            continue
        pk = PAYKIND.get(kind)
        recip = R.spec if R is not None and R.kind != "household" else (f.get("recipient") or {})
        if isinstance(f.get("treatyFacts"), dict) and not off("eng14t"):
            # ENG14 (eng14t): facts a treaty tier asks for, stated on the payment (they win over the recipient's)
            recip = dict(recip or {}, treatyFacts={**(((recip or {}).get("treatyFacts")) or {}), **f["treatyFacts"]})
            if f["treatyFacts"].get("beneficialOwner") is False:
                recip["beneficialOwner"] = False
        amt = amt_p
        fr0 = {"i": i, "kind": kind, "amount": amt, "src": pcc, "res": rc, "pk": pk, "toCompany": to_company,
               "stakeBp": stake, "from": f.get("from"), "to": f.get("to"), "recip": recip,
               **({"payAttrs14": REG.attrs("paymentsAbroad[]", [(f, True)])}
                  if REG is not None and REG.rec.get("paymentsAbroad[]") and not off("eng14f") else {}),
               **({k14: f[k14] for k14 in ("payerPrivilegedRegime", "payerTaxedProven", "payerSubstanceProven")
                   if k14 in f} if f.get("payerPrivilegedRegime") is True and not off("eng14p") else {}),
               **({"heldDays": held_days(f)} if held_days(f) is not None and not off("eng13c") else {}),
               **({"feeFacts": {k: f[k] for k in ("treatyServiceScopeConfirmed", "treatyServiceCategory",
                                                  "serviceArmLengthConfirmed", "serviceConnectedToSourcePE",
                                                  "treatyServiceVotingStakeBp", "sourceContractRegistrationConfirmed") if k in f}}
                  if f.get("treatyServiceScopeConfirmed") else {}),
               **({"payerKind": payer_kind(P, f)} if not off("payer") and payer_kind(P, f) else {}),
               "treaty": bool(treaty(D, pcc, rc, date)),
               "lowTax": listed(D, pcc, rc, "lowTax", date), "nonCooperative": listed(D, pcc, rc, "nonCooperative", date),
               **{k: f[k] for k in ("remitted", "earnedYear", "remittedYear", "relief", "structuredArrangement",
                                    "whtExempt") if k in f}}
        if f.get("basket") is not None:
            fr0["basket"] = f["basket"]
        if stated:
            fr0["stated"] = True
            b_ = (amt_r - basis_r) if char == "gain" else amt_r
            fr0["foreignTaxRes"] = cv(int(f["foreignTax"]), fcc, R.cc) if f.get("foreignTax") is not None else \
                max(0, b_) * int(f["foreignTaxRateBp"]) // 10000
            if f.get("allocatedExpenses") is not None:
                fr0["allocRes"] = cv(int(f["allocatedExpenses"]), fcc, R.cc)
        src_ix = None
        # a person resident nowhere is taxed on pay only where the work is done, as a non-resident (e.g. FR CGI art. 4 A,
        # 164 B I c; DE EStG § 1 (4), § 49 (1) Nr. 4; UK ITEPA 2003 s. 27; US IRC s. 861 (a) (3), s. 871 (b)): a source
        # return in the payer's country, also when the payer is in the scenario's own country
        nowhere_pay = R is not None and R.treat == "nowhere" and R.kind == "household"
        if stated:
            pass          # the foreign tax is given: no source return and no withholding is computed
        elif kind in SOURCE_RUN_KINDS and (cross and R is not None and R.treat == "household" or nowhere_pay):
            sr = {"kind": "wages", "cc": pcc, "amount": amt, "person": dst[1], "flow": i,
                  **({"attrs": REG.attrs("adult", [(f, True)])} if REG is not None and not off("flows") else {})}
            # one non-resident return per person and source country: wages of several flows are added up
            src_ix = next((j for j, x in enumerate(R.src) if x["kind"] == "wages" and x["cc"] == pcc and
                           x["person"] == dst[1] and x.get("attrs") == sr.get("attrs")), None)
            if src_ix is None:
                R.src.append(sr)
                src_ix = len(R.src) - 1
            else:
                R.src[src_ix]["amount"] += amt
                R.notes.append(f"flow {i}: wages from {pcc} added to flow {R.src[src_ix]['flow']}'s source return")
        elif cross and kind == "rent" and R is not None and R.treat in ("household", "opaque", "model"):
            # rent from immovable property: taxed in the state where the property is (OECD MTC art. 6; each
            # state's non-resident rules), on the non-resident's return there; the residence state relieves it
            R.src.append({"kind": "share", "cc": pcc, "char": "rent", "amount": amt, "person": dst[1], "flow": i,
                          "company": R.treat != "household"})
            src_ix = len(R.src) - 1
        elif cross and kind == "sale" and R is not None and R.treat == "household" and gsrc and gsrc != R.cc and \
                not off("exit") and (gsrc == tsrc or (asset.get("kind") in ("realEstate", "land", "home") and
                                                      {cc_norm(k_): int(v_) for k_, v_ in
                                                       (asset.get("localValueBp") or {}).items()}.get(gsrc, 0) >= 5000)):
            # F3: a gain on immovable property is taxed in the state where the property is (OECD MTC art. 13 (1); each
            # state's non-resident rules, as for rent above), and a gain a former state of residence keeps taxing is
            # taxed there: on the non-resident's return in that state; the residence state relieves it
            a0, b0 = cv(int(f.get("amount", 0)), fcc, gsrc), cv(int(f.get("basis", 0)), fcc, gsrc)
            R.src.append({"kind": "share", "cc": gsrc, "char": "gain", "amount": a0 - b0, "person": dst[1], "flow": i,
                          "company": False, "disposal": disposal_rec(asset, f, a0, b0, 0, True)})
            src_ix = len(R.src) - 1
            R.notes.append(f"flow {i}: gain taxed in {gsrc} on a non-resident's return (" +
                           ("former state of residence" if gsrc == tsrc else "immovable property there") + ")")
        elif cross and pk and kind not in ("loan", "loanRepayment", "capitalReturn", "gift", "inheritance", "sale",
                                           "contributionInKind"):
            if P is not None and P.treat in ("opaque", "model", "pe") and exe_of(P.cc):
                P.pay.append(dict(fr0, payIndex=0))
            else:
                (P.pay if P is not None else sc.setdefault("_outside_pay", [])).append(dict(fr0, payIndex=None))
        # ---- recipient side: the recipient's currency
        if R is None:
            continue
        amt, basis = amt_r, basis_r
        g_amt = amt - basis if char == "gain" else amt
        if kx_r:
            kind = kx_r                         # ENG41: recipient side again
        if char == "dividend" and kind in ("liquidation", "buyback") and not off("eng6l"):
            # ENG6: a liquidation or buy-back booked as a dividend is a dividend only above the capital repaid
            # (flow_rules.json countries.<CC>.<kind>.capitalKeys: the first of these flow keys that is given)
            capk = next((k_ for k_ in (rule(D, R.cc, kind, "capitalKeys") or []) if f.get(k_) is not None), None)
            if capk:
                cap_ = cv(int(f[capk]), fcc, R.cc)
                g_amt = max(0, amt - cap_)
                R.notes.append(f"flow {i}: {kind} booked as a dividend of {g_amt}: {amt} less the capital "
                               f"repaid (`{capk}` {cap_})")
        if gsrc and gsrc != R.cc:
            fr0["gainSource"] = {"cc": gsrc, "asset": asset, "gain": g_amt}
        if kind == "pensionContribution" and R.treat == "household" and P is not None and not cross and                 P.treat in ("opaque", "model", "pe", "transparent") and REG is not None and not off("flows"):
            # an employer's contribution to its employee's pension scheme reaches the employee's line as
            # adult.employerPensionContribution: the employee's model applies its statute (exempt up to a cap, the
            # excess as earnings or an allowance charge, e.g. UK FA 2004 s. 227, IN s. 17 (2) (vii), DE EStG s. 3 Nr. 63)
            t = R.fattrs.setdefault(dst[1], {})
            t["employerPensionContribution"] = int(t.get("employerPensionContribution", 0)) + amt
            R.notes.append(f"flow {i}: employer pension contribution {amt} passed to the employee's line")
        if (kind in ("loan", "loanRepayment", "capitalReturn") and f.get("_eng6") != "capitalReturnGain") or \
                char == "none":
            if kind == "capitalReturn":
                R.notes.append(f"flow {i}: capital returned ({amt}) is not income; it reduces the basis")
            continue
        share_ev = kind in ("sale", "buyback", "liquidation") and asset.get("kind") in SHARE_KINDS
        issuer = asset.get("issuer") or (f.get("from") if P is not None else None)
        own_st = int(asset.get("stakeBp") or (stake_of(nodes, alias, f.get("to"), issuer) if issuer else 0) or 0)
        parts = [(char, g_amt)]
        if kind == "liquidation" and R.treat in ("opaque", "model", "pe") and not off("eng3l") and \
                (rule(D, R.cc, kind, "companySplit") or None):
            # ENG3: a liquidation distribution at a company owner is a dividend up to the owner's part of the
            # liquidated company's accumulated undistributed profits and reserves, and a disposal for the rest
            # (flow_rules.json countries.<CC>.liquidation.companySplit; CN: CIT Implementation Regulations art. 11).
            # The fact: flow `retainedProfits` (the owner's part), else the liquidated company's own
            # company.retainedProfits times the stake. Without it the whole amount is booked as before.
            rp = f.get("retainedProfits")
            if rp is None and P is not None and isinstance(P.spec.get("company"), dict) and \
                    P.spec["company"].get("retainedProfits") is not None:
                rp = int(P.spec["company"]["retainedProfits"]) * (stake or own_st) // 10000
            if rp is not None:
                dv = max(0, min(amt, cv(int(rp), fcc, R.cc)))
                parts = [("dividend", dv), ("gain", amt - dv - basis)]
                R.notes.append(f"flow {i}: liquidation distribution {amt}: {dv} is a dividend (the owner's part of "
                               f"accumulated profits and reserves), {amt - dv - basis} a gain or loss on the holding")
            else:
                R.notes.append(f"flow {i}: liquidation: retainedProfits not given, no part booked as a dividend")
        if share_ev and R.treat == "household" and not cross and not off("eng3f") and issuer and \
                stake_of(nodes, alias, f.get("to"), issuer) > 0:
            # ENG3: the individual sells, or is bought out or paid out on the liquidation of, a company the person
            # holds: the gain (amount less basis) and the stake reach the adult's line beside the booking above
            t = R.fattrs.setdefault(dst[1], {})
            k_ = "ownCompanyLiquidationGain" if kind == "liquidation" else "ownCompanyShareGain"
            t[k_] = int(t.get(k_, 0)) + amt - basis
            t["ownCompanyStakeBp"] = max(int(t.get("ownCompanyStakeBp", 0)), own_st)

        def pf_of(c_, a_):
            if off("eng3f") or R.treat not in ("opaque", "model", "pe"):
                return None
            if c_ == "dividend":
                kw = {}
                if cross:
                    kw["foreign"] = True
                    if f.get("sourceTaxRateBp") is not None:
                        kw["srcRateBp"] = int(f["sourceTaxRateBp"])
                    elif reads(R.cc, "dividendSourceTaxRateBp"):
                        kw["srcRateBp"] = cit_rate_bp(D, pcc, Y, date)
                if ded_src:
                    kw["deducted"] = True
                pf = part_facts("dividend", a_, stake, f, **kw)
                return pf if (pf["days"] is not None or len(pf) > 4) else None
            if c_ == "gain" and share_ev:
                return part_facts("liquidationGain" if kind == "liquidation" else "shareGain", a_, own_st or stake, f)
            return None
        if cross and len(parts) > 1:
            for c_, a_ in parts:
                fr = dict(fr0, char=c_, amount=a_, person=dst[1], withheld=0)
                pf_ = pf_of(c_, a_)
                if pf_:
                    fr["pf"] = pf_
                R.foreign.append(fr)
            R.flow_attrs("company", 0, f)
            continue
        if cross:
            fr = dict(fr0, char=char, amount=g_amt, person=dst[1], withheld=0)
            pf_ = pf_of(char, g_amt)
            if pf_:
                fr["pf"] = pf_
            if REG is not None and not off("flows"):
                ia = REG.attrs("incomes[]", [(f, True)])
                if ia:
                    fr["recAttrs"] = ia
                if R.treat == "household":
                    R.flow_attrs("adult", dst[1], f)
                elif R.treat in ("opaque", "model", "pe"):
                    R.flow_attrs("company", 0, f)
            if src_ix is not None:
                fr["srcRun"] = src_ix
            if R.treat == "transparent":
                R.ledger.append(("foreign", g_amt, fr))
            elif R.treat != "nowhere":
                R.foreign.append(fr)
            continue
        if R.treat == "household":
            if kind == "interest" and char == "interest" and R.cc == "DE" and P is not None and \
                    P.cc == "DE" and P.kind == "company" and P.treat in ("opaque", "model") and \
                    stake >= 1000 and ded == "deductible":
                # EStG §32d(2)(1)(b): at least10% shareholder, expense connected with German taxable income.
                t = R.afields.setdefault(dst[1], {})
                t["tariffInterest"] = int(t.get("tariffInterest", 0)) + g_amt
                R.notes.append(f"flow {i}: shareholder interest {g_amt} enters the recipient's ordinary tariff base (EStG32d(2)(1)(b))")
            elif kind in ("sale", "contributionInKind") and f.get("asset") and exe_of(R.cc) and probe(R.cc, Y, "disp" if off("f4") else f"disp:{_kind11(f['asset'])}"):
                R.lists["disposals"].append(disposal_rec(f["asset"], f, amt, basis, dst[1], True))
            else:
                pk_ = payer_kind(P, f) if not off("payer") else None
                land_household(D, R, dst[1], char, g_amt, dict(f, _payer=pk_, _payerResident=True) if pk_ else f, Y,
                               notes)
            R.flow_attrs("adult", dst[1], f)
        elif R.treat == "transparent":
            R.ledger.append((char, g_amt, {"flow": i}))
        elif R.treat in ("opaque", "model", "pe"):
            for c_, a_ in parts:
                land_company(R, c_, a_, stake)
                if c_ == "dividend" and P is not None and P.cc == R.cc and P.treat in ("opaque", "model") \
                        and not off("eng6c"):
                    # ENG6: the class of the paying company, where the recipient's statute asks for it
                    pc_ = xrule(D, "dividendPayerClass", R.cc, date)
                    if pc_:
                        if not hasattr(R, "strs"):
                            R.strs = {}
                        R.strs.setdefault(pc_["key"], (P.spec.get("company") or {}).get("payerClass") or
                                          f.get("payerClass") or pc_["domestic"])
                pf_ = pf_of(c_, a_)
                if pf_:
                    R.pf.append(pf_)
            R.flow_attrs("company", 0, f)
        elif R.treat == "exempt":
            R.notes.append(f"flow {i}: {kind} {amt} received by an exempt entity")
    if not off("eng3g"):
        group_relief(D, sc, nodes, alias, notes, Y)
    if not off("eng4m"):
        imputation_max(D, sc, nodes, alias, notes, Y)


def group_relief(D, sc, nodes, alias, notes, Y):
    """ENG3 patch 6 (switch eng3g): a loss of the year surrendered by one company to another of the same group or
    consortium, as the scenario claims it: `groupRelief: [{"from": id, "to": id, "amount": n, "consortium": bool}]`
    (amount absent: as much as the rule allows). Rules per country in data/group_relief.json: minStakeBp (one
    company holds the other, or a third holds both, directly), maxShareOfLossBp, consortium. The relief is the
    lowest of the loss, the claimant's profit, the amount claimed and, for a consortium claim, the holding's
    fraction of the loss (claimant a member) or of the claimant's profit (claimant owned by the consortium).
    Memo charges (due 0, base = amount): 'memo: groupRelief surrendered' and 'memo: groupRelief claimed'."""
    claims = sc.get("groupRelief") or []
    if not isinstance(claims, list):
        return
    for c in claims:
        S = nodes.get((alias.get(c.get("from")) or (None,))[0])
        T = nodes.get((alias.get(c.get("to")) or (None,))[0])
        tag = f"group relief {c.get('from')} > {c.get('to')}"
        if S is None or T is None or S.treat not in ("opaque", "model") or T.treat not in ("opaque", "model"):
            notes.append(f"{tag}: both must be companies of the scenario: not applied")
            continue
        if S.cc != T.cc:
            notes.append(f"{tag}: companies of different countries ({S.cc}, {T.cc}): not applied")
            continue
        r = next((x for x in (((D.get("grp") or {}).get("rules") or {}).get(S.cc) or [])
                  if in_window(x, f"{Y}-12-31")), None)
        if r is None:
            notes.append(f"{tag}: no rule tabled for {S.cc} (group_relief.json): not applied")
            continue
        ms = int(r.get("minStakeBp", 10001))
        hs, ht = stake_of(nodes, alias, c.get("from"), c.get("to")), stake_of(nodes, alias, c.get("to"), c.get("from"))
        grouped = hs >= ms or ht >= ms or any(
            sum(sh for o, sh in S.owners if alias.get(o, (o,))[0] == x.id) >= ms and
            sum(sh for o, sh in T.owners if alias.get(o, (o,))[0] == x.id) >= ms for x in nodes.values())
        out = []
        for n_ in (S, T):
            k0 = len(n_.notes)
            out.append(int(company_line(sc, n_, Y, "dry", D=D)["company"].get("profit", 0)))
            del n_.notes[k0:]
        loss, prof = max(0, -out[0]), max(0, out[1])
        x = min(loss, prof)
        how = f"{ms / 100:g} % group"
        loss0, via = loss, ""
        if c.get("consortium") and r.get("consortium") and not grouped and r.get("consortiumVia90Bp") and \
                not off("eng7g"):
            # ENG7: the ownership proportion is taken of the whole surrenderable loss (what is left after earlier
            # claims is a separate limit), and a company that is a 90 % subsidiary of a holding company owned by
            # the consortium is owned by the consortium too: the member's share in the holding company counts
            loss0 = sc.setdefault("_eng7_loss0", {}).setdefault(f"{Y}|{S.id}", loss)
            if ht == 0 and hs == 0:
                for H_ in nodes.values():
                    if H_.id in (S.id, T.id):
                        continue
                    if sum(sh for o, sh in S.owners if alias.get(o, (o,))[0] == H_.id) >= int(r["consortiumVia90Bp"]):
                        v_ = sum(sh for o, sh in H_.owners if alias.get(o, (o,))[0] == T.id)
                        if v_ > 0:
                            ht, via = v_, f" held through {H_.id}"
                            break
        if c.get("consortium") and r.get("consortium") and not grouped:
            if ht > 0:          # the claimant is a member of the consortium that owns the surrendering company
                x, how = min(x, loss0 * ht // 10000), f"consortium: {ht / 100:g} % of the loss{via}"
            elif hs > 0:        # the surrendering company is a member of the consortium that owns the claimant
                x, how = min(x, prof * hs // 10000), f"consortium: {hs / 100:g} % of the claimant's profit"
            else:
                x = 0
        elif not grouped:
            notes.append(f"{tag}: the companies are not in a {ms / 100:g} % group ({r['statute'][:80]}): not applied")
            continue
        if r.get("maxShareOfLossBp"):
            x = min(x, loss * int(r["maxShareOfLossBp"]) // 10000)
        if r.get("holdingShareOfLossCap") and not off("eng24g"):
            # ENG24: the relief is the holding company's percentage of the subsidiary's share capital times the
            # subsidiary's loss: the claimant's holding in the surrendering company, the surrendering company's in
            # the claimant, or the common holding company's in the surrendering company
            hp24 = ht or hs or max([0] + [
                sum(sh for o, sh in S.owners if alias.get(o, (o,))[0] == p24.id) for p24 in nodes.values()
                if sum(sh for o, sh in T.owners if alias.get(o, (o,))[0] == p24.id) >= ms])
            x = min(x, loss * hp24 // 10000)
            how += f"; {hp24 / 100:g} % holding of the loss"
        if c.get("amount") is not None:
            x = min(x, max(0, int(c["amount"])))
        if x <= 0:
            notes.append(f"{tag}: nothing to relieve (loss {loss}, claimant's profit {prof})")
            continue
        S.addv("profit", x)
        T.addv("profit", -x)
        for n_, nm in ((S, "surrendered"), (T, "claimed")):
            if not hasattr(n_, "gmemo"):
                n_.gmemo = []
            n_.gmemo.append({"oecd": "1200", "tax": f"memo: groupRelief {nm}", "event": tag, "bearer": "memo",
                             "base": x, "due": 0, "statute": r["statute"], "by": "composer"})
        S.gmemo.append({"oecd": "1200", "tax": "memo: groupRelief lossRemaining", "event": tag, "bearer": "memo",
                        "base": loss - x, "due": 0, "statute": r["statute"], "by": "composer"})
        notes.append(f"{tag}: {x} of the loss of {loss} set against the claimant's profit of {prof} ({how}; "
                     f"{r['statute'][:100]})")


def topo(nodes):
    """transparent and pe entities, those owned by another such entity first"""
    order, seen = [], set()

    def visit(n, stack):
        if n.id in seen:
            return
        if n.id in stack:
            raise ValueError(f"ownership cycle through {n.id}")
        stack.add(n.id)
        for m in nodes.values():
            if m.treat in ("transparent", "pe") and any(o == n.id for o, _ in m.owners):
                visit(m, stack)
        stack.discard(n.id)
        seen.add(n.id)
        if n.treat in ("transparent", "pe"):
            order.append(n)
    for n in list(nodes.values()):
        visit(n, set())
    return order


def land_owner(O, p, field, amount, n, owner):
    """an owner landing a model asked for (data/entity_treatment.json ownerLanding / passToOwners)"""
    O.afields.setdefault(p, {})
    O.afields[p][field] = O.afields[p].get(field, 0) + amount
    if field == "partnershipShare":
        rec = n.owner_recs.get(owner) or {}
        lim = bool(rec["limited"]) if "limited" in rec else n.kind == "limitedPartnership"
        cur = O.aflags.setdefault(p, {})
        cur["limitedPartner"] = bool(cur.get("limitedPartner")) or lim


def pass_through(D, sc, nodes, alias, notes, Y):
    # ITAA1936 ss97/99A: entitlement is included by represented beneficiaries;
    # the trust model assesses the unallocated portion.
    for n in list(nodes.values()):
        if n.cc != "AU" or n.kind != "trust" or n.treat != "model":
            continue
        co = n.spec.setdefault("company", {})
        total = sum(share for _, share in n.owners)
        if total < 0 or total > 10000 or any(share < 0 for _, share in n.owners):
            raise ValueError("trust beneficiary shares must total between 0 and 10000 basis points")
        pe = min(10000, max(0, int(co.get("presentEntitlementBp", total))))
        co["presentEntitlementBp"] = pe
        if pe and not total:
            raise ValueError("positive trust entitlement requires represented beneficiaries")
        if n.spec.get("disposals") and pe:
            raise ValueError("trust capital disposals require beneficiary character and credit attribution")
        ordinary = int(co.get("profit", 0)) + n.add.get("profit", 0)
        items = [("selfEmployment", ordinary)]
        for inc in n.spec.get("incomes") or []:
            char = {"interest":"interest", "dividend":"dividend", "dividends":"dividend", "rent":"rent"}.get(inc.get("kind"))
            if not char and pe:
                raise ValueError("trust income character requires a supported beneficiary inclusion")
            items.append((char, int(inc.get("amount", 0))))
        for owner, share in n.owners:
            if not share or not pe:
                continue
            a = alias.get(owner)
            O = nodes.get(a[0]) if a else None
            if O is None or O.treat != "household" or O.cc != "AU":
                raise ValueError("AU trust entitlement requires a represented resident beneficiary; section98 trustee assessment and residence credit remain unsupported")
            for char, amount in items:
                part = amount * pe * share // (10000 * total)
                land_household(D, O, a[1], char, part, {}, Y, notes)
    for n in list(nodes.values()):     # entities a model taxes whose profit also passes to individual owners
        lk = ((D["treat"].get("passToOwners") or {}).get(n.cc) or {}).get(n.kind)
        if not lk or n.treat != "model":
            continue
        prof = int((n.spec.get("company") or {}).get("profit", 0)) + n.add.get("profit", 0) + sum(
            int(x.get("amount", 0)) for x in n.spec.get("incomes") or [])
        for owner, share in n.owners:
            a = alias.get(owner)
            O = nodes.get(a[0]) if a else None
            if O is not None and O.treat == "household":
                land_owner(O, a[1], lk, prof * share // 10000, n, owner)
        n.notes.append(f"profit also passed to individual owners as {lk}")
    for n in topo(nodes):
        if n.treat == "pe":     # a branch or permanent establishment: taxed where it is; head office gets the profit
            co = n.spec.get("company") or {}
            prof = int(n.spec.get("peProfit", co.get("profit", 0))) + n.add.get("profit", 0)
            for owner, share in n.owners[:1]:
                a = alias.get(owner)
                O = nodes.get(a[0]) if a else None
                if O is None:
                    continue
                fr = {"i": None, "kind": "branch", "char": "branch", "amount": cv(prof, n.cc, O.cc), "src": n.cc,
                      "res": O.cc, "levy": cv(int(n.spec.get("levy", 0)), n.cc, O.cc),
                      "structuredArrangement": bool(n.spec.get("structuredArrangement")),
                      "pk": None, "pe": n.id, "person": a[1], "withheld": 0, "toCompany": O.treat != "household",
                      "stakeBp": 10000, "treaty": bool(treaty(D, n.cc, O.cc, law_date(sc, Y, sc.get("date") or f"{Y}-07-01")))}
                if int(n.spec.get("levy", 0)) and O.cc != n.cc:
                    extra_entry(sc, f"levy@{n.cc}", n.cc, (meta(n.cc) or {}).get("currency"),
                                {"oecd": "1200", "tax": "levy paid by the branch", "event": n.id, "bearer": "entity",
                                 "due": int(n.spec.get("levy", 0)), "statute": "branch `levy` as given (tax of the branch's state)",
                                 "by": "composer"})
                if O.cc == n.cc:
                    n.notes.append("branch in its head office's country: no separate line")
                    land_company(O, "business", prof, 10000) if O.treat != "household" else \
                        land_household(D, O, a[1], "selfEmployment", prof, {}, Y, notes)
                    n.treat = "merged"
                else:
                    O.foreign.append(fr) if O.treat not in ("transparent",) else O.ledger.append(("foreign", fr["amount"], fr))
            continue
        e = n.spec
        co = e.get("company") or {}
        items = [("business", int(co.get("profit", 0)), {})]
        for inc in e.get("incomes") or []:
            items.append(({"dividend": "dividend", "dividends": "dividend", "interest": "interest",
                           "rent": "rent", "royalty": "royalty"}.get(inc.get("kind"), "business"),
                          int(inc.get("amount", 0)), {}))
        for d in e.get("disposals") or []:
            items.append(("gain", int(d.get("proceeds", 0)) - int(d.get("cost", 0)) - int(d.get("costs", 0)), {}))
        items += n.ledger
        date_ = law_date(sc, Y, sc.get("date") or f"{Y}-07-01")
        pres = {cc_norm(k): v for k, v in (e.get("presence") or {}).items()}.get(n.cc)
        # business profit of a transparent entity is taxed in its country only through a permanent establishment
        # there (OECD MTC arts. 5 and 7): `presence.<its country>` as for companies; without it the owners'
        # shares of the business profit are taxed where the owners are
        n_pe = pe_test(D, n.cc, n.cc, pres, date_) if pres else (False, "no presence given in its country")
        tot = sum(s for _, s in n.owners)
        if tot != 10000:
            n.notes.append(f"owners hold {tot} bp: {10000 - tot} bp of the profit is not allocated")
        for owner, share in n.owners:
            a = alias.get(owner)
            O = nodes.get(a[0]) if a else None
            if O is None:
                n.notes.append(f"owner {owner} is outside the scenario: its share is not taxed here")
                continue
            # Transparent ownership retains assets for recurrent property and wealth assessments.
            for asset in list(e.get("assets") or []) + list(n.lists.get("assets") or []):
                if share <= 0:
                    continue
                if O.cc != n.cc:
                    raise ValueError("cross-border transparent assets require a source-property assessment")
                part_asset = _scale_in(_dc(asset), 10000 / share)
                part_asset["person"] = a[1]
                O.lists.setdefault("assets", []).append(part_asset)
            own = [(char, amt * share // 10000, m) for char, amt, m in items] + \
                [("business", a2, {"flow": fi}) for o2, a2, fi in getattr(n, "pref", []) if alias.get(o2) == a]
            for char, part, m in own:
                if part == 0:
                    continue
                if char == "foreign":
                    fr = dict(m, amount=part, withheld=0, person=a[1], via=n.id, shareBp=share)
                    O.ledger.append(("foreign", part, fr)) if O.treat == "transparent" else O.foreign.append(fr)
                    continue
                if O.cc != n.cc and char == "business" and not n_pe[0]:
                    if not getattr(n, "_nope", False):
                        n.notes.append(f"no permanent establishment in {n.cc} ({n_pe[1]}): the owners' shares of "
                                       f"the business profit are taxed where the owners are")
                        n._nope = True
                    part = cv(part, n.cc, O.cc)
                    if O.treat == "household":
                        land_household(D, O, a[1], "selfEmployment", part, {}, Y, notes)
                    elif O.treat == "transparent":
                        O.ledger.append(("business", part, {"via": n.id}))
                    elif O.treat in ("opaque", "model", "pe"):
                        land_company(O, "business", part, share)
                    continue
                if O.cc != n.cc:   # a transparent entity abroad: its country taxes the owner's share as source
                    fr = {"i": None, "kind": char, "char": char, "amount": cv(part, n.cc, O.cc), "src": n.cc,
                          "res": O.cc, "pk": None,
                          "via": n.id, "person": a[1], "withheld": 0, "toCompany": O.treat != "household",
                          "stakeBp": share, "srcRun": len(O.src)}
                    O.src.append({"kind": "share", "cc": n.cc, "char": char, "amount": part, "person": a[1],
                                  "company": O.treat != "household"})
                    O.ledger.append(("foreign", part, fr)) if O.treat == "transparent" else O.foreign.append(fr)
                    continue
                if O.treat == "household":
                    lk = ((D["treat"].get("ownerLanding") or {}).get(n.cc) or {}).get(n.kind)
                    if lk and char == "business":
                        land_owner(O, a[1], lk, part, n, owner)
                    else:
                        land_household(D, O, a[1], "selfEmployment" if char == "business" else char, part, {}, Y,
                                       notes)
                elif O.treat == "transparent":
                    O.ledger.append((char, part, {"via": n.id}))
                elif O.treat in ("opaque", "model", "pe"):
                    land_company(O, char, part, share)
        n.notes.append(f"transparent: profit and items passed to {len(n.owners)} owner(s) by share")


# ---------------------------------------------------------------------------------------------- kernel lines
def _add_char_to_inner(inner, line, p, char, amount, cc, Y, f=None):
    tmp = Node("t", "household", cc, "household", {})
    land_household({}, tmp, p, "selfEmployment" if char in ("business", "branch") else char, amount, f or {}, Y, [])
    for q, v in tmp.wages.items():
        inner["adults"][min(q, len(inner["adults"]) - 1)]["wages"] += v
    for q, v in tmp.se.items():
        inner["adults"][min(q, len(inner["adults"]) - 1)]["selfEmployment"] += v
    for q, v in tmp.pension.items():
        inner["adults"][min(q, len(inner["adults"]) - 1)]["pension"] += v
    for k, v in tmp.add.items():
        inner[k] = int(inner.get(k, 0)) + v
    for k, v in tmp.lists.items():
        if v:
            line.setdefault(k, []).extend(v)


def household_line(sc, n, Y, lid, foreign_mode=None, drop_foreign=()):
    hh = _dc(n.spec)
    if isinstance(hh.get("household"), dict):
        line = {k: v for k, v in hh.items() if k != "household"}
        inner = hh["household"]
    else:
        line, inner = {}, {}
        for k, v in hh.items():
            if k in CANON_KEYS:
                inner[k] = v
            elif k in TOP_LISTS:
                line[k] = v
            else:
                inner[k] = v
                line[k] = v
    inner.setdefault("adults", [{"age": 45}])
    inner.setdefault("married", False)
    inner.setdefault("children", [])
    for k in ("interest", "dividends", "capitalGains", "rentalIncome", "charitable", "pensionContributions"):
        inner.setdefault(k, 0)
    for a in inner["adults"]:
        a.setdefault("age", 45)
        for k in ("wages", "selfEmployment", "pension"):
            a.setdefault(k, 0)
        for k in ("residence", "days", "home"):
            a.pop(k, None)
    inner["year"] = Y
    inner["id"] = lid
    for d, k in ((n.wages, "wages"), (n.se, "selfEmployment"), (n.pension, "pension")):
        for p, v in d.items():
            inner["adults"][min(p, len(inner["adults"]) - 1)][k] += v
    for p, d in n.afields.items():
        a = inner["adults"][min(p, len(inner["adults"]) - 1)]
        for k, v in d.items():
            a[k] = int(a.get(k, 0)) + v
    for p, d in n.aflags.items():
        inner["adults"][min(p, len(inner["adults"]) - 1)].update(d)
    for p, d in n.fattrs.items():       # adult keys given on flows: the adult's own value wins, amounts add up
        a = inner["adults"][min(p, len(inner["adults"]) - 1)]
        for k, v in d.items():
            if REG is not None and REG.amount("adult", k) and isinstance(v, int) and k in a:
                a[k] = int(a.get(k, 0)) + v
            else:
                a.setdefault(k, _dc(v))
    own = {k: inner.get(k, 0) for k in ("interest", "dividends")}
    for k, v in n.add.items():
        inner[k] = int(inner.get(k, 0)) + v
    line.update({"id": lid, "schema": "global/2.0", "entity": "household", "year": Y, "household": inner})
    for k, v in n.lists.items():
        if v:
            line[k] = list(line.get(k) or []) + _dc(v)
    # payers of the aggregates: the same decision for every line of the household (a foreign item left out of one
    # line, e.g. to limit a credit, still counts), so the lines differ only by the items they hold
    def fdsub(j, fr):
        # ENG3: a dividend from a company abroad that the adult does not control lands in adult.foreignDividends
        # where the model reads that key (it stands for the amount in `dividends`: registry substitutes_for)
        return fr["char"] == "dividend" and not off("eng3f") and reads(n.cc, "foreignDividends") and \
            int(fr.get("stakeBp", 0)) <= 5000 and (foreign_mode or {}).get(j) != "incomes"
    pays = list(n.payers) + [({"dividend": "dividends", "interest": "interest"}[fr["char"]], fr.get("payerKind"), False)
                             for j, fr in enumerate(n.foreign) if fr["char"] in ("dividend", "interest") and
                             (foreign_mode or {}).get(j) != "incomes" and not fdsub(j, fr)]
    for j, fr in enumerate(n.foreign):
        if j in drop_foreign:
            continue
        p = fr.get("person", 0)
        pf = {"_payer": fr["payerKind"], "_payerResident": False} if fr.get("payerKind") and not off("payer") else {}
        if (foreign_mode or {}).get(j) == "incomes":
            rec = dict(_dc(fr.get("recAttrs") or {}), kind=fr["pk"] or fr["char"], amount=fr["amount"],
                       person=p, foreign=True, withheld=fr.get("withheld", 0))
            if pf:
                rec.setdefault("payer", pf["_payer"])
                rec.setdefault("payerResident", False)
            line.setdefault("incomes", []).append(rec)
        elif fdsub(j, fr):
            a = inner["adults"][min(p, len(inner["adults"]) - 1)]
            a["foreignDividends"] = int(a.get("foreignDividends", 0)) + fr["amount"]
        else:
            if fr["char"] == "royalty" and fr.get("amount") and not off("eng11roy") and \
                    not (exe_of(n.cc) and probe(n.cc, Y, "inc:royalty")):
                m11 = (f"FLAG royaltyCharacterNotTabled: royalty {fr['amount']} from abroad: the {n.cc} model reads no "
                       f"royalty record: taken as self-employment income")
                if m11 not in n.notes:
                    n.notes.append(m11)
            _add_char_to_inner(inner, line, p, fr["char"], fr["amount"], n.cc, Y, pf)
    if not off("payer"):
        # who pays the interest and dividends aggregates (kernel `incomePayers`), when every amount the composer
        # landed there has one payer kind and the household gave no amount of its own (nor its own incomePayers)
        ip = line.get("incomePayers") if isinstance(line.get("incomePayers"), dict) else {}
        new = {}
        for agg in ("interest", "dividends"):
            es = {(e[1], e[2]) for e in pays if e[0] == agg}
            if agg in ip or own[agg] or len(es) != 1:
                continue
            payer, res = es.pop()
            if payer:
                new[agg] = {"payer": payer, "payerResident": bool(res)}
        if new:
            line["incomePayers"] = dict(ip, **new)
    return line


ILR_KEYS = ("relatedPartyInterest", "relatedPartyDebt", "groupRatioBp", "standalone", "equityRatioNotBelowGroup",
            "interestCarriedForward", "unusedInterestCapacity", "ebitdaPriorYear", "relatedPartyTransactions",
            "groupRatioElected", "interestDebtCap")
# read by interest_limit only and taken off the line: not kernel keys (company.interestIncome is left on the line)


def _interest_limit_pre_eng5(D, cc, Y, co):
    """ENG2 patch 2: the interest not deductible under the country's rules of data/interest_limits.json:
    (denied, statute), (0, None) when a rule is tabled and nothing is denied, None when the country is not tabled"""
    rules = [r for r in (((D.get("ilr") or {}).get("rules") or {}).get(cc) or []) if in_window(r, f"{Y}-12-31")]
    rules = [r for r in rules if r.get("enginePass") != "eng5i"]
    if not rules:
        return None
    ie = int(co.get("interestExpense", 0))
    net = max(0, ie - int(co.get("interestIncome", 0)))
    profit = int(co.get("profit", 0))
    ebitda = int(co["ebitda"]) if co.get("ebitda") is not None else max(0, profit + net)
    debt, eq = int(co.get("debt", 0) or 0), co.get("equity")
    rdebt = int(co["relatedPartyDebt"]) if co.get("relatedPartyDebt") is not None else None
    # ENG3 (eng3i): interest not deducted in earlier years (company.interestCarriedForward) and unused capacity of
    # earlier years (company.unusedInterestCapacity), where the row says the country carries them forward
    icf = 0 if off("eng3i") else max(0, int(co.get("interestCarriedForward", 0) or 0))
    ucf = 0 if off("eng3i") else max(0, int(co.get("unusedInterestCapacity", 0) or 0))
    vint = co.get("unusedInterestCapacityByYear") if not off("eng7i") else None     # ENG7: oldest year first
    if isinstance(vint, list) and co.get("unusedInterestCapacity") is None and not off("eng3i"):
        ucf = sum(max(0, int(v_)) for v_ in vint)
    best, why, memo, react = 0, None, None, None
    for r in rules:
        base, d = net, debt
        if r.get("relatedOnly"):
            if co.get("relatedPartyInterest") is not None:
                base = min(net, int(co["relatedPartyInterest"]))
            elif rdebt is not None and debt > 0:
                base = net * min(rdebt, debt) // debt
            elif rdebt is not None:
                base = net
            else:
                continue                    # the lenders are not known to be related: the rule is not applied
            d = rdebt if rdebt is not None else debt
            if r.get("ratioOnAllDebt") and not off("eng9o"):
                d = debt        # ENG9: the ratio counts all interest-bearing debt; only related-party interest is denied
        if r.get("needsRelatedParty") and not (int(co.get("relatedPartyInterest") or 0) > 0 or
                                               int(co.get("relatedPartyDebt") or 0) > 0 or
                                               co.get("relatedPartyTransactions")):
            continue                        # the rule applies to a taxpayer with related-party transactions only
        bf = icf if (r.get("interestCarryForward") and r.get("mechanism") != "debtEquity") else 0
        if base + bf <= 0:
            continue
        denied = 0
        if r.get("mechanism") == "debtEquity":
            if eq is None or d <= 0:
                continue
            excess = max(0, d - int(r["ratioX100"]) * max(0, int(eq)) // 100)
            denied = base * excess // d
        else:
            if r.get("exemptTurnoverBelow") and int(co.get("turnover", 0)) < int(r["exemptTurnoverBelow"]):
                continue
            esc = (r.get("standaloneEscape") and co.get("standalone") is True) or \
                (r.get("equityEscape") and co.get("equityRatioNotBelowGroup") is True)
            keep = bool(r.get("escapesNotForCarryForward")) and bf > 0 and not off("eng3i")
            if esc and not keep:
                continue
            bp = int(r["ebitdaBp"])
            if r.get("groupEscape") and co.get("groupRatioBp") is not None:
                bp = max(bp, min(10000, int(co["groupRatioBp"])))
                if r.get("groupRatioElection") and co.get("groupRatioElected") is True and not off("eng3i"):
                    bp = min(10000, int(co["groupRatioBp"]))      # the group ratio method, also when lower
            eb = ebitda
            if r.get("base") == "ebit":           # earnings before interest only: depreciation stays deducted
                eb = max(0, profit + net)
            elif r.get("base") == "priorYearEbitda" and co.get("ebitdaPriorYear") is not None:
                eb = int(co["ebitdaPriorYear"])
            cap, th, kind = max(0, eb) * bp // 10000, int(r.get("threshold", 0)), r.get("thresholdKind")
            if r.get("debtCap") and co.get("interestDebtCap") is not None and not off("eng3i"):
                cap = min(cap, max(0, int(co["interestDebtCap"])))
            tot = base + bf
            if keep and (esc or (kind == "cliff" and net <= th)):
                # the year's own net interest is outside the limit; interest brought forward is not
                allowed = base + cap
            elif kind == "cliff":
                allowed = tot if net + bf <= th else cap
            elif kind == "franchise":
                allowed = th + cap
            else:
                allowed = max(th, cap)
            if r.get("outsideGroupFloor") is not None and not off("eng7i") and \
                    not (kind == "cliff" and net + bf <= th):
                # ENG7 (FI EVL 18 a (4)): interest on loans taken before the statutory date is outside the limit
                # (`interestGrandfathered`), and net interest paid outside the group is deductible up to the floor
                # whatever the percentage gives: the larger of the two routes, never more than the interest
                gf_ = max(0, int(co.get("interestGrandfathered", 0) or 0))
                ext_ = None
                if co.get("interestOutsideGroup") is not None:
                    ext_ = max(0, int(co["interestOutsideGroup"]))
                elif co.get("relatedPartyInterest") is not None:
                    ext_ = max(0, net - int(co["relatedPartyInterest"]))
                allowed = min(tot, allowed + gf_)
                if ext_ is not None:
                    allowed = max(allowed, min(tot, ext_, int(r["outsideGroupFloor"])))
            cbf = ucf if r.get("capacityCarryForward") else 0
            used = min(cbf, max(0, tot - allowed))
            left = max(0, tot - allowed - used)       # not deductible this year either: carried on
            denied = left - bf                        # > 0: interest of the year not deducted; < 0: earlier interest deducted now
            if r.get("interestCarryForward") or r.get("capacityCarryForward"):
                fresh = 0 if (kind == "cliff" and net + bf <= th) else max(0, allowed - tot)
                m_ = {"interestDisallowed": max(0, denied), "interestReactivated": max(0, -denied),
                      "interestCarriedForward": left if r.get("interestCarryForward") else 0,
                      "capacityCarriedForward": (cbf - used + fresh) if r.get("capacityCarryForward") else 0,
                      "statute": r["statute"]}
                if not off("eng7i"):
                    m_["interestDisallowedBeforeCapacity"] = max(0, tot - allowed)
                    if isinstance(vint, list) and r.get("capacityCarryForward"):
                        rest_, u_ = [], used
                        for v_ in vint:             # the oldest capacity is used first
                            v_ = max(0, int(v_))
                            t_ = min(v_, u_)
                            u_ -= t_
                            rest_.append(v_ - t_)
                        m_["capacityCarriedForwardByYear"] = rest_ + [fresh]
                if memo is None or denied > 0:
                    memo = m_
                if denied < 0 and (react is None or denied > react[0]):
                    react = (denied, r["statute"])
        if denied > best:
            best, why = denied, r["statute"]
    if best <= 0 and react is not None:
        return react[0], react[1], memo
    return min(best, ie), why, memo


ENG5_INTEREST_KEYS = ("interestInGroup", "interestScopeConfirmed", "jurisdictionInterest", "jurisdictionDebt",
                      "monthlyAverageEquity", "coveredRelatedNetInterest", "taxAdjustedEbitda",
                      "controlledDebt", "controlledInterest", "thinCapitalisationTotalDebt",
                      "thinCapitalisationEquity", "thinCapitalisationConditionsMet", "uniformControlledRate",
                      "financialEnterprise", "petroleumTaxCompany", "netInterestForLimit", "foreignControlledResident",
                      "foreignFinancingDeduction", "taxableIncomeBeforeDepreciationAmortisation",
                      "bankingCompany", "insuranceCompany", "domesticPublicInfrastructure")
ILR_KEYS += ENG5_INTEREST_KEYS
ILR_KEYS += ("scopedInterest", "scopedDebt", "scopedEquity")    # ENG7: amounts of a scoped debt-to-equity rule
ILR_KEYS += ("interestOutsideGroup", "interestGrandfathered", "unusedInterestCapacityByYear",   # ENG7 patch 3
             "contributedCapital")


def _scoped_interest_rule(r, co):
    """A rule using established scope and statutory measurement inputs; missing facts do not establish scope."""
    if any(co.get(k) is not v for k, v in (r.get("requires") or {}).items()):
        return None
    if any(co.get(k) is True for k in (r.get("excludes") or [])):
        return None
    if any(co.get(k) is None for k in r.get("requiredAmounts", [])):
        raise ValueError("established interest scope requires the statutory measurement amounts")
    if r.get("currentPeriodOnly") and (int(co.get("interestCarriedForward", 0) or 0) or
                                       int(co.get("unusedInterestCapacity", 0) or 0)):
        raise ValueError("this interest branch requires a current-period case without carried amounts")
    def amount(k):
        return max(0, int(co.get(k, 0) or 0))
    base = amount(r["interestKey"])
    if base > amount("interestExpense"):
        raise ValueError("covered interest exceeds total interest expense")
    if r["mechanism"] == "foreignFinancingEarnings":
        if base < int(r["threshold"]):
            return (0, None, None)
        adjusted = int(co[r["earningsKey"]]) + base
        if adjusted < 0:
            raise ValueError("negative adjusted foreign-financing earnings require separate assessment")
        denied = max(0, base - adjusted * int(r["ebitdaBp"]) // 10000)
    elif r["mechanism"] in ("debtEquity", "controlledDebtConversion"):
        debt, equity = amount(r["debtKey"]), amount(r["equityKey"])
        if debt <= 0:
            return (0, None, None)
        controlled = amount(r.get("controlledDebtKey", r["debtKey"]))
        if controlled > debt:
            raise ValueError("covered debt exceeds statutory total debt")
        if controlled <= int(r.get("debtThreshold", -1)):
            return (0, None, None)
        numerator = max(0, debt * 100 - int(r["ratioX100"]) * equity)
        if r["mechanism"] == "controlledDebtConversion":
            # SEL section 11: convert debt into equity until (debt-x)/(equity+x) equals the ratio.
            divisor = 100 + int(r["ratioX100"])
            denied = base * min(controlled * divisor, numerator) // (controlled * divisor) if controlled else 0
        else:
            denied = base * numerator // (debt * 100)
    else:
        threshold_base = amount(r.get("thresholdKey", r["interestKey"]))
        if threshold_base <= int(r.get("threshold", 0)):
            return (0, None, None)
        cap = amount(r["earningsKey"]) * int(r["ebitdaBp"]) // 10000
        denied = min(max(0, threshold_base - cap), amount(r["denialCapKey"]))
    return denied, r["statute"] if denied else None, None


def interest_limit(D, cc, Y, co):
    if off("eng5i"):
        return _interest_limit_pre_eng5(D, cc, Y, co)
    rules = ((D.get("ilr") or {}).get("rules") or {}).get(cc) or []
    ordinary = []
    candidates = []
    for r in rules:
        if not in_window(r, f"{Y}-12-31"):
            continue
        if r.get("enginePass") == "eng5i":
            result = _scoped_interest_rule(r, co)
            if result is not None:
                candidates.append(result)
        elif not (cc == "NO" and co.get("interestInGroup") is False):
            ordinary.append(r)
    legacy = _interest_limit_pre_eng5(dict(D, ilr={"rules": {cc: ordinary}}), cc, Y, co)
    if legacy is not None:
        candidates.append(legacy)
    if not candidates:
        return None if not rules else (0, None, None)
    selected = max(candidates, key=lambda result: result[0])
    # A scoped companion may bind more tightly than an ordinary rule which reactivates prior interest.
    if selected[2] and int(selected[2].get("interestDisallowed", 0)) != max(0, selected[0]):
        selected = (selected[0], selected[1], None)
    return selected


LOSS_KEYS = ("lossBroughtForward", "lossSetAgainst", "deductionsAllowance", "capitalGainsOfYear",
             "capitalLossesOfYear", "capitalLossBroughtForward", "priorYearProfits", "priorYearCapitalGains",
             "lossCarryBackClaimed", "lossBroughtForwardByYear")


def _memo(name, base, statute, event="year", oecd="1200"):
    return {"oecd": oecd, "tax": f"memo: {name}", "event": event, "bearer": "memo", "base": int(base), "due": 0,
            "statute": statute, "by": "composer"}


def _imp_rule(D, cc, Y):
    return next((r for r in ((((D or {}).get("imp") or {}).get("rules") or {}).get(cc) or [])
                 if in_window(r, f"{Y}-12-31")), None)


def _note1(n, m):
    """ENG4 patch 5: a note of the entity, once"""
    if m not in n.notes:
        n.notes.append(m)


def loss_use(D, n, Y, co, apply=True):
    """ENG4 patch 1 (switch eng4l): losses across years, as the scenario states them on the company:
    `lossBroughtForward` (set against this year's profit within the country's yearly restriction, data/loss_rules.json:
    forwardCapBp of the profit above forwardAllowance, or the greater of the two with forwardCapMode 'greaterOf'),
    `lossSetAgainst` (the part of the profit the loss may be set against, when narrower than the whole),
    `deductionsAllowance` (the allowance of this company, when the group shares one), `capitalGainsOfYear`,
    `capitalLossesOfYear`, `capitalLossBroughtForward` (capital losses only against capital gains where the row says
    capitalRingFenced), `priorYearProfits` / `priorYearCapitalGains` (lists, the year before first) with
    `lossCarryBackClaimed` for a carry-back. Returns the memo charges (due 0, amount in base) or None.
    The keys never reach the model. Without a row for the country nothing is applied (note)."""
    v = {k: co.pop(k, None) for k in LOSS_KEYS}
    if off("eng4l") or not apply or all(x is None for x in v.values()):
        return None
    r = next((x for x in ((((D or {}).get("loss") or {}).get("rules") or {}).get(n.cc) or [])
              if in_window(x, f"{Y}-12-31")), None)
    if r is None:
        _note1(n, f"losses across years: no rule tabled for {n.cc} (loss_rules.json): not applied")
        return None
    st, out = r.get("statute", ""), []
    num = lambda x: int(x or 0)
    lst = lambda x: [int(y or 0) for y in (x if isinstance(x, list) else [x] if x is not None else [])]
    bf = max(0, num(v["lossBroughtForward"]))
    lby, expired = v["lossBroughtForwardByYear"], 0
    if isinstance(lby, dict) and lby and not off("eng30v"):
        # ENG30 (eng30v): the loss brought forward stated by the year it arose. Only a row that tables
        # `forwardYears` (statute) uses the years: a loss of a year before Y - forwardYears has lapsed.
        if v["lossBroughtForward"] is None:
            bf = sum(max(0, num(x)) for x in lby.values())
        if r.get("forwardYears") is not None:
            expired = min(bf, sum(max(0, num(x)) for k, x in lby.items()
                                  if str(k).isdigit() and int(k) < int(Y) - int(r["forwardYears"])))
            bf -= expired
            out.append(_memo("lossExpired", expired, st))
    if any(v[k] is not None for k in ("capitalGainsOfYear", "capitalLossesOfYear", "capitalLossBroughtForward")):
        net = num(v["capitalGainsOfYear"]) - num(v["capitalLossesOfYear"])
        cbf = max(0, num(v["capitalLossBroughtForward"]))
        if r.get("capitalRingFenced"):
            used = min(cbf, max(0, net))
            net -= used
            back = 0
            if net >= 0:
                co["profit"] = int(co.get("profit", 0)) + net
                ccf = cbf - used
            else:
                prior = lst(v["priorYearCapitalGains"])[:int(r.get("capitalCarryBackYears", 0))]
                back = min(-net, sum(max(0, x) for x in prior))
                ccf = cbf - used - net - back
                out.append(_memo("capitalLossNet", -net, st))
                if prior:
                    out.append(_memo("priorCapitalGainsAfterCarryBack", sum(max(0, x) for x in prior) - back, st))
                _note1(n, f"net capital loss of {-net} not set against other income ({st[:90]})")
            out += [_memo("capitalLossUsed", used, st), _memo("capitalLossCarriedBack", back, st),
                    _memo("capitalLossCarriedForward", ccf, st)]
        else:
            co["profit"] = int(co.get("profit", 0)) + net
            bf += cbf
    p = int(co.get("profit", 0))
    base = max(0, p)
    if v["lossSetAgainst"] is not None:
        base = min(base, max(0, num(v["lossSetAgainst"])))
    alw = num(v["deductionsAllowance"]) if v["deductionsAllowance"] is not None else int(r.get("forwardAllowance", 0))
    cap = base
    if r.get("forwardCapBp") is not None:
        bp = int(r["forwardCapBp"])
        if r.get("forwardCapMode") == "greaterOf":
            cap = min(base, max(alw, base * bp // 10000))
        else:
            cap = min(base, alw) + max(0, base - alw) * bp // 10000
    used = min(bf, cap)
    back = 0
    if p < 0 and v["lossCarryBackClaimed"] and int(r.get("carryBackYears", 0)) > 0:
        back = min(-p, sum(max(0, x) for x in lst(v["priorYearProfits"])[:int(r["carryBackYears"])]))
        if r.get("carryBackCap") is not None:
            back = min(back, int(r["carryBackCap"]))
        _note1(n, f"loss of {back} carried back: the repayment of the earlier year's tax is not computed "
                       f"({st[:90]})")
    if used:
        co["profit"] = p - used
        _note1(n, f"loss brought forward set against profit: {used} of {bf} (limit {cap}; {st[:90]})")
    out += [_memo("lossUsed", used, st), _memo("lossLimit", cap, st), _memo("lossCarriedBack", back, st),
            _memo("lossCarriedForward", bf - used + max(0, -p) - back, st)]
    return out


def imputation_max(D, sc, nodes, alias, notes, Y):
    """ENG4 patch 1 (switch eng4m): the most imputation (franking) credit a dividend may carry: the dividend times
    rate / (1 - rate) (data/imputation.json rateBp). Only for flows that state `imputationCredit`, or with scenario
    `memo: true`: memo charge 'memo: imputationCreditMax' on the payer."""
    for f in sc.get("flows") or []:
        if not isinstance(f, dict) or f.get("kind") not in ("dividend", "distribution"):
            continue
        if f.get("imputationCredit") is None and not sc.get("memo"):
            continue
        Pn = nodes.get((alias.get(f.get("from")) or (None,))[0])
        if Pn is None or Pn.treat not in ("opaque", "model"):
            continue
        ir = _imp_rule(D, Pn.cc, Y)
        if not ir or not ir.get("rateBp"):
            continue
        rb = int(ir["rateBp"])
        mx = (2 * int(f.get("amount", 0)) * rb + (10000 - rb)) // (2 * (10000 - rb))
        if not hasattr(Pn, "gmemo"):
            Pn.gmemo = []
        Pn.gmemo.append(_memo("imputationCreditMax", mx, ir.get("statute", ""), event=f"flow {f.get('id', '')}"))
        if f.get("imputationCredit") is not None and int(f["imputationCredit"]) > mx:
            notes.append(f"dividend {f.get('from')} > {f.get('to')}: imputation credit {int(f['imputationCredit'])} "
                         f"is above the maximum ratio ({mx}; {str(ir.get('statute'))[:80]})")


def prop_limit(clp, n, js, T, W):
    """ENG4 patch 1 (switch eng4c): a credit limit that is a proportion of the whole tax: tax T times the net foreign
    income of a group of items over the entire income W (relief.json creditLimit mode 'proportional'; pool
    'overall', 'perCountry' or 'perItem'; `baskets`: items also apart by the flow's `basket`; `poolingElection`: one
    pool when the entity states `creditPooling`). Returns (limit, credit, number of groups)."""
    pool = clp.get("pool", "overall")
    if clp.get("poolingElection") and ((n.spec.get("company") or {}).get("creditPooling") or
                                       n.spec.get("creditPooling")):
        pool = "overall"
    gs = {}
    for j in js:
        fr = n.foreign[j]
        key = "all" if pool == "overall" else str(fr.get("src")) if pool == "perCountry" else f"{j:04d}"
        if clp.get("baskets") and fr.get("basket"):
            key += "|" + str(fr["basket"])
        gs.setdefault(key, []).append(j)
    lim = cr = 0
    for _, g in sorted(gs.items()):
        F = sum(int(n.foreign[j].get("taxed", n.foreign[j]["amount"])) - int(n.foreign[j].get("allocRes", 0) or 0)
                for j in g)
        F = min(max(0, F), W)
        lg = (2 * T * F + W) // (2 * W)
        lim += lg
        cr += min(sum(cw14(n.foreign[j]) for j in g), lg)
    return min(lim, T), min(cr, T), len(gs)


def company_line(sc, n, Y, lid, drop_foreign=(), D=None):
    e = _dc(n.spec)
    co = dict(e.get("company") or {})
    co.setdefault("profit", 0)
    co.setdefault("turnover", max(0, int(co.get("profit", 0))))
    for k, v in n.add.items():
        if k == "participationBp":
            co[k] = max(int(co.get(k, 0)), v)
        else:
            co[k] = int(co.get(k, 0)) + v
    for k, v in (getattr(n, "strs", None) or {}).items():     # ENG6: stated classes (not amounts)
        co.setdefault(k, v)
    eng2 = None
    if D is not None and not off("f4") and not off("eng2i") and (int(co.get("interestExpense", 0)) > 0 or (
            not off("eng11icf") and int(co.get("interestCarriedForward", 0) or 0) > 0)):
        # ENG11 (eng11icf): also in a year with no interest expense of its own when interest is brought forward
        co.setdefault("interestExpense", 0)
        eng2 = interest_limit(D, n.cc, Y, co)     # ENG2 patch 2: (denied, statute) or None when not tabled
        if eng2 and eng2[2] and not off("eng11icf"):
            # ENG11: the amounts carried on as fields of the entity (a chain over years reads them, not the notes)
            n.ilr_out = {k_: int(eng2[2].get(k_, 0)) for k_ in ("interestDisallowed", "interestReactivated",
                                                                "interestCarriedForward", "capacityCarriedForward")}
        chg33 = None
        if eng2 and eng2[0] > 0 and not off("eng33c"):
            # ENG33 (eng33c): the country's row says the interest above the limit is itself charged to tax (EE § 54^2,
            # LV art. 10 with art. 4 (2) 2) c), CL art. 41 F): row field chargeOnDenied {rateBp, divisorBp, lessLoss,
            # deductionKept, statute}
            chg33 = next((r33["chargeOnDenied"] for r33 in (((D.get("ilr") or {}).get("rules") or {}).get(n.cc) or [])
                          if isinstance(r33, dict) and isinstance(r33.get("chargeOnDenied"), dict)
                          and in_window(r33, f"{Y}-12-31")), None)
        if chg33:
            b33 = int(eng2[0])
            if chg33.get("lessLoss"):
                b33 = max(0, b33 - max(0, -int(co.get("profit", 0))))
            d33 = b33 * int(chg33["rateBp"]) // int(chg33.get("divisorBp") or 10000)
            n.chg33 = [{"oecd": "1200", "tax": "tax on interest above the limit", "event": "year",
                        "bearer": "company", "base": b33, "due": d33,
                        "statute": chg33.get("statute") or eng2[1], "by": "composer"}]
            n.notes.append(f"interest above the limit charged to tax: {b33} at {chg33['rateBp']}/"
                           f"{chg33.get('divisorBp') or 10000}: {d33} ({str(chg33.get('statute') or eng2[1])[:100]})")
        if eng2 and eng2[0] > 0 and chg33 and chg33.get("deductionKept"):
            pass        # ENG33: the charge is the only sanction; the interest stays deducted
        elif eng2 and eng2[0] > 0:
            ie = int(co["interestExpense"])
            co["profit"] = int(co.get("profit", 0)) + eng2[0]
            co["interestExpense"] = ie - eng2[0]
            n.notes.append(f"interest above the limit not deducted: {eng2[0]} ({eng2[1][:100]})")
        elif eng2 and eng2[0] < 0:
            co["profit"] = int(co.get("profit", 0)) + eng2[0]
            co["interestExpense"] = int(co["interestExpense"]) - eng2[0]
            n.notes.append(f"interest of earlier years deducted within this year's limit: {-eng2[0]} ({eng2[1][:100]})")
        if eng2 and eng2[2] and (co.get("interestCarriedForward") is not None or
                                 co.get("unusedInterestCapacity") is not None or sc.get("memo") or
                                 co.get("unusedInterestCapacityByYear") is not None):
            n.memo = [{"oecd": "1200", "tax": f"memo: {k_}", "event": "year", "bearer": "memo",
                       "base": eng2[2][k_], "due": 0, "statute": eng2[2]["statute"], "by": "composer"}
                      for k_ in ("interestDisallowed", "interestReactivated", "interestCarriedForward",
                                 "capacityCarriedForward")]
            if "interestDisallowedBeforeCapacity" in eng2[2] and \
                    co.get("unusedInterestCapacityByYear") is not None:       # ENG7 (eng7i)
                n.memo.append({"oecd": "1200", "tax": "memo: interestDisallowedBeforeCapacity", "event": "year",
                               "bearer": "memo", "base": eng2[2]["interestDisallowedBeforeCapacity"], "due": 0,
                               "statute": eng2[2]["statute"], "by": "composer"})
                for j_, v_ in enumerate(eng2[2].get("capacityCarriedForwardByYear") or []):
                    n.memo.append({"oecd": "1200", "tax": f"memo: capacityCarriedForward vintage {j_ + 1}",
                                   "event": "year", "bearer": "memo", "base": v_, "due": 0,
                                   "statute": eng2[2]["statute"], "by": "composer"})
    for k in ILR_KEYS:
        co.pop(k, None)
    mg = e.get("migration") if isinstance(e.get("migration"), dict) else None
    if D is not None and mg and not off("eng2x") and int(mg.get("latentGain", 0)) > 0:
        # ENG2 patch 5: the company moves its tax residence: the state left taxes the latent gain (company_exit.json)
        rs = ((D.get("cx") or {}).get("rules") or {})
        xr = next((r for key in ([n.cc] + (["EU"] if n.cc in EU else [])) for r in (rs.get(key) or [])
                   if in_window(r, f"{Y}-12-31") and not (r.get("charge") == "none" and off("eng13x"))), None)
        if xr and xr.get("charge") == "none":
            # ENG13 (eng13x): the row says the state left has no charge on a company's change of residence
            n.notes.append(f"change of residence to {mg.get('to', '?')}: no exit charge in {n.cc} "
                           f"({xr['statute'][:100]})")
        elif xr and xr.get("exceptToEEA") and not off("eng14n") and iso(str(mg.get("to") or "")) in EEA and \
                mg.get("lowTaxWithoutRealActivity") is not True:
            # ENG14 (eng14n): the row charges a move out of the EEA only (or into a low-tax EEA state without real activity)
            n.notes.append(f"change of residence to {mg.get('to', '?')}: no exit charge in {n.cc} on a move within the EEA "
                           f"({xr['statute'][:100]})")
        elif xr and isinstance(xr.get("chargeOnGain"), dict) and not off("eng33c"):
            # ENG33 (eng33c): the state left charges the gain itself (a state that taxes profit only on distribution)
            cg33 = xr["chargeOnGain"]
            g33 = int(mg["latentGain"])
            d33 = g33 * int(cg33["rateBp"]) // int(cg33.get("divisorBp") or 10000)
            n.chg33x = [
                {"oecd": "1200", "tax": "tax on leaving", "event": "year", "bearer": "company", "base": g33,
                 "due": d33, "statute": xr["statute"], "by": "composer"}]
            n.notes.append(f"change of residence to {mg.get('to', '?')}: latent gain {g33} charged at "
                           f"{cg33['rateBp']}/{cg33.get('divisorBp') or 10000}: {d33} ({xr['statute'][:100]})")
        elif xr:
            co["profit"] = int(co.get("profit", 0)) + int(mg["latentGain"])
            n.notes.append(f"change of residence to {mg.get('to', '?')}: latent gain {int(mg['latentGain'])} taxed "
                           f"as a disposal at market value ({xr['statute'][:100]})")
        else:
            n.notes.append(f"change of residence to {mg.get('to', '?')}: no exit charge tabled for {n.cc} "
                           f"(company_exit.json)")
    if D is not None and not off("f4") and eng2 is None and int(co.get("interestExpense", 0)) > 0:
        # F4: interest limitation where the country model has none (data/xrules.json interestLimitation)
        il = xrule(D, "interestLimitation", n.cc, f"{Y}-12-31")
        if il:
            ie = int(co["interestExpense"])
            allowed = max(int(il.get("threshold", 0)),
                          max(0, int(co.get("profit", 0)) + ie) * int(il["ebitdaBp"]) // 10000)
            if ie > allowed:
                co["profit"] = int(co.get("profit", 0)) + ie - allowed
                co["interestExpense"] = allowed
                n.notes.append(f"interest above the limit not deducted: {ie - allowed} ({il['statute'][:100]})")
    fdiv = 0      # dividends from companies resident elsewhere (company.foreignDividendsReceived)
    imp_c, imp_r = 0, None
    for inc in e.get("incomes") or []:
        k, a = inc.get("kind"), int(inc.get("amount", 0))
        ic = int(inc.get("imputationCredit", 0) or 0) if isinstance(inc, dict) else 0
        if ic > 0 and k in ("dividend", "dividends") and D is not None and not off("eng4m"):
            ir = _imp_rule(D, n.cc, Y)
            if ir and ir.get("companyGrossUp"):
                # ENG4: the dividend is income with the credit attached (grossed up); the credit is set against the
                # tax in the result. Not booked as dividendsReceived: the model would exempt or deduct it
                imp_c, imp_r = imp_c + ic, ir
                co["profit"] = int(co.get("profit", 0)) + a + ic
                continue
        if k in ("dividend", "dividends"):
            a14 = priv14(D, n, Y, a, inc) if (inc.get("foreign") is True or inc.get("payerResident") is False) else a
            co["dividendsReceived"] = int(co.get("dividendsReceived", 0)) + a14
            if inc.get("foreign") is True or inc.get("payerResident") is False:
                fdiv += a14
        co["profit"] = int(co.get("profit", 0)) + a
    if imp_c and "nocredit" not in str(lid):
        n.imp = (imp_c, imp_r)
    if getattr(n, "remittance", False):     # foreign profit taxed only as remitted
        fp = int(e.get("foreignProfit", 0)) + sum(fr["amount"] for fr in n.foreign)
        rem = min(fp, int(e.get("remitted", 0)))
        co["profit"] = int(co.get("profit", 0)) - int(e.get("foreignProfit", 0)) + rem
        co["turnover"] = max(0, int(co.get("turnover", 0)) - int(e.get("foreignProfit", 0)) + rem)
        drop_foreign = range(len(n.foreign))
    pfs = list(n.pf)
    for j, fr in enumerate(n.foreign):
        if j in drop_foreign:
            if fr.get("allocRes") and not off("eng3c"):
                # the expenses the scenario allocates to this income fall away with it: the credit limit is the tax
                # on the income less those expenses (e.g. UK TIOPA 2010 s. 44)
                co["profit"] = int(co.get("profit", 0)) + int(fr["allocRes"])
            continue
        if fr.get("pf"):
            pfs.append(fr["pf"])
        if fr["char"] == "dividend" and fr.get("_partExempt") and not off("eng4d"):
            # ENG4 patch 6: below the participation threshold a fraction of the dividend is exempt and the rest is
            # taxed as income (not booked as dividendsReceived: the model would treat it as a local dividend)
            nu_, de_ = (int(x) for x in fr["_partExempt"][:2])
            tx_ = (2 * int(fr["amount"]) * (de_ - nu_) + de_) // (2 * de_)
            fr["taxed"] = tx_
            co["profit"] = int(co.get("profit", 0)) + tx_
            co["turnover"] = int(co.get("turnover", 0)) + max(0, tx_)
            if fr.get("reliefMethod") == "none" and not off("eng11d"):
                _note1(n, f"dividend from abroad under the participation exemption: {nu_}/{de_} of {fr['amount']} "
                          f"exempt, {tx_} taxed as income (relief.json {n.cc}.company.dividend.exemptRatio)")
            else:
                _note1(n, f"dividend from abroad below the participation threshold: {nu_}/{de_} of {fr['amount']} "
                          f"exempt, {tx_} taxed as income (relief.json {n.cc}.company.dividend.elseExemptRatio)")
        elif fr["char"] == "dividend":
            a14 = priv14(D, n, Y, fr["amount"], fr)
            co["dividendsReceived"] = int(co.get("dividendsReceived", 0)) + a14
            co["participationBp"] = max(int(co.get("participationBp", 0)), int(fr.get("stakeBp", 0)))
            co["profit"] = int(co.get("profit", 0)) + fr["amount"]
            fdiv += a14
        elif fr["char"] != "none":
            co["profit"] = int(co.get("profit", 0)) + fr["amount"]
            co["turnover"] = int(co.get("turnover", 0)) + max(0, fr["amount"])
    # Ley 11/2009 art. 9.4: the SOCIMI's retained current profit bears the 15 % levy.
    # An explicit statutory retained-profit measure takes precedence over this flow-derived amount.
    if n.cc == "ES" and n.kind == "reit":
        co.setdefault("undistributedProfit", max(0, int(co.get("profit", 0)) - getattr(n, "distributions", 0)))
    if fdiv and not off("payer"):
        co["foreignDividendsReceived"] = int(co.get("foreignDividendsReceived", 0)) + fdiv
    if not off("eng3f"):
        apply_part_facts(co, pfs)
        # an entity of a group that operates in more than one jurisdiction (company.mneEntity)
        ccs = {cc_norm(x.get("country") or sc.get("country") or "") for x in (sc.get("entities") or [])
               if isinstance(x, dict) and x.get("kind") != "household"}
        if sc.get("group") or len(ccs - {""}) > 1:
            co.setdefault("mneEntity", True)
    if n.sales:
        co["sales"] = list(co.get("sales") or []) + n.sales
    if n.inputs:
        co["inputs"] = list(co.get("inputs") or []) + n.inputs
    pays = list(co.get("paymentsAbroad") or [])
    for p in n.pay:
        if p.get("payIndex") is not None:
            p["payIndex"] = len(pays) + 1
            rec = {"kind": p["pk"], "amount": p["amount"], "toCompany": p["toCompany"], "stakeBp": p["stakeBp"],
                   "recipientState": iso(p["res"]), "euEea": iso(p["res"]) in EEA}
            if p.get("treaty"):
                rec["treaty"] = True
            if p.get("lowTax"):
                rec["lowTax"] = True
            if p.get("nonCooperative"):
                rec["nonCooperative"] = True
            for k14, v14 in (p.get("payAttrs14") or {}).items():      # ENG14 (eng14f): registered payment facts
                rec.setdefault(k14, v14)
            pays.append(rec)
    if pays:
        co["paymentsAbroad"] = pays
    for k, v in n.cattrs.items():       # company keys given on flows: the entity's own value wins, amounts add up
        if REG is not None and REG.amount("company", k) and isinstance(v, int) and k in co:
            co[k] = int(co.get(k, 0)) + v
        else:
            co.setdefault(k, _dc(v))
    co.pop("entireIncome", None)                              # ENG4 patch 2: read by the credit limit only
    lm_ = loss_use(D, n, Y, co, apply=(lid != "dry"))        # ENG4 patch 1: losses across years
    if lm_ is not None and "nocredit" not in str(lid):
        n.lmemo = lm_
    line = {k: v for k, v in e.items() if k not in ENTITY_SKIP and k != "foreignTaxCreditBroughtForward"}
    line.update({"id": lid, "schema": "global/2.0", "entity": "company", "year": Y, "company": co})
    for k in ("disposals", "purchases", "assets"):
        if n.lists.get(k):
            line[k] = list(line.get(k) or []) + _dc(n.lists[k])
    if n.treat == "model":
        line["entityKind"] = n.ekind
    if n.treat == "pe":
        line["resident"] = False
        line["entityKind"] = n.kind
    return line


# ---------------------------------------------------------------------------------------------- one scenario-year
def heads(ts):
    d = {}
    for t in ts:
        d[t["oecd"]] = d.get(t["oecd"], 0) + int(t.get("due", 0))
    return d


GRADEC = re.compile(r"^(\d{4})\b.*grade C")


def gradec(o):
    return sorted({m.group(1) for u in o.get("unsupported", []) or [] for m in [GRADEC.match(str(u))] if m})


class Plan:
    """one scenario-year: nodes, the lines to run, then the totals"""

    def __init__(self, D, sc, Y, sid, treaties=True):
        self.D, self.sc, self.Y, self.sid = D, sc, Y, sid
        self.date = law_date(sc, Y, sc.get("date") or f"{Y}-07-01")
        self.notes, self.err = [], None
        self.treaties = treaties if sc.get("treaties") is None else bool(sc.get("treaties"))
        self.wcharges, self.relief, self.src_lines = {}, {}, []
        try:
            if sc.get("_estateValidationError"):
                raise ValueError(sc["_estateValidationError"])
            self.nodes, self.alias = build_nodes(D, sc, Y, self.notes)
            apply_flows(D, sc, self.nodes, self.alias, self.notes, Y, self.treaties)
            pass_through(D, sc, self.nodes, self.alias, self.notes, Y)
            mirror_twins(self.nodes)
        except Exception as ex:
            import traceback
            self.err = f"{type(ex).__name__}: {ex}" if isinstance(ex, ValueError) else f"{type(ex).__name__}: {ex} @ {traceback.format_exc()[-300:]}"
            self.nodes = {}
        self.keys = {}
        for n in self.nodes.values():
            if n.treat in ("household", "opaque", "model", "pe") and n.zero is None:
                if not meta(n.cc):
                    self.notes.append(f"{n.id}: no exe for {n.cc}; not taxed")
                    n.treat = "noexe"
                    continue
                k, why = year_key(n.cc, Y)
                self.keys[n.id] = k
                if why and why not in self.notes:
                    self.notes.append(why)

    def lid(self, n, tag="main"):
        return f"{self.sid}|{self.Y}|{n.id}|{tag}"

    def line(self, n, tag="main", foreign_mode=None, drop=()):
        Y = self.keys[n.id]
        if n.treat == "household":
            return self.stamp(household_line(self.sc, n, Y, self.lid(n, tag), foreign_mode, drop))
        return self.stamp(company_line(self.sc, n, Y, self.lid(n, tag), drop, D=self.D))

    def stamp(self, ln, extra=None):
        """the scenario's keys a model or the kernel reads (registry record 'scenario': lawAsOf, law, lawDate, date,
        trips, ...) go to the top of every line of the run; a value the line already has (from the household or the
        entity) wins. `date` is the date of the line's events within its tax year: a scenario date in another year
        dates only the composer's rules (as 'lawBefore' does; `lawAsOf` dates both)."""
        if REG is None or off("scenario"):
            return ln
        for src in ([extra] if extra else []) + [self.sc]:
            for k in sorted(REG.scen_pass):
                if k in src and k not in ln:
                    if k == "date" and str(src[k])[:4] != str(self.Y):
                        continue
                    ln[k] = _dc(src[k])
        return ln

    def source_adult(self, n, p, ad, s):
        """a source-country line's adult: non-resident (`resident`, `taxResident` false; `residenceCountry` the
        country of residence), with the adult's other attributes the source model reads (registry: read by that
        country or the kernel), except income amounts (those stay on the residence line) and the adult's residence
        history (CXX concepts and the keys they replace, the composer's residence inputs)"""
        ad["resident"] = False
        if REG is None or off("source"):
            return
        spec = n.spec if isinstance(n.spec, dict) else {}
        inner = spec.get("household") if isinstance(spec.get("household"), dict) else spec
        ads = inner.get("adults") or []
        a = ads[min(p, len(ads) - 1)] if ads else {}
        cc = s["cc"]
        for k, v in a.items():
            e = REG.rec.get("adult", {}).get(k)
            if not e or k in REG.residence_keys or "amount" in e["types"]:
                continue
            if e["read_by"] & {cc, iso(cc), "kernel"}:
                ad[k] = _dc(v)
        for k, v in (s.get("attrs") or {}).items():     # keys given on the salary flow
            ad.setdefault(k, _dc(v))
        ad["taxResident"] = False
        if n.treat == "household":
            ad["residenceCountry"] = iso(n.cc)

    def phase1(self):
        out = []
        for n in self.nodes.values():
            if n.id in self.keys:
                out.append((meta(n.cc)["exe"], self.line(n, "p1", drop=range(len(n.foreign)))))
            for j, s in enumerate(n.src):          # source runs: non-resident income in its source country
                m = meta(s["cc"])
                lid = f"{self.sid}|{self.Y}|{n.id}|src{j}"
                if not m:
                    self.notes.append(f"{n.id}: no model for source country {s['cc']}; its tax is not computed")
                    continue
                k, _ = year_key(s["cc"], self.Y)
                if s["kind"] == "vatRegistration":
                    ln = {"id": lid, "schema": "global/2.0", "entity": "company", "year": k, "resident": False,
                          "company": {"turnover": sum(x["net"] for x in s["sales"]), "profit": 0,
                                      "sales": s["sales"]}}
                elif s["kind"] == "wages" or not s.get("company"):
                    hh = _hh(k, 0)
                    self.source_adult(n, s.get("person", 0), hh["adults"][0], s)
                    ln = {"id": lid, "schema": "global/2.0", "entity": "household", "year": k, "household": hh,
                          "resident": False}
                    if s.get("disposal") is not None and probe(s["cc"], k, "disp" if off("f4") else f"disp:{(s['disposal'] or {}).get('kind', 'other')}"):   # F3: the sale as a record
                        ln.setdefault("disposals", []).append(s["disposal"])
                    else:
                        _add_char_to_inner(hh, ln, 0, "wages" if s["kind"] == "wages" else s["char"], s["amount"],
                                           s["cc"], k)
                else:
                    ln = {"id": lid, "schema": "global/2.0", "entity": "company", "year": k, "resident": False,
                          "company": {"turnover": max(0, s["amount"]), "profit": s["amount"]}}
                hk = {}      # scenario keys given on the household (e.g. its date) also apply to its source lines
                sp = n.spec if n.kind == "household" and isinstance(n.spec, dict) and REG is not None else {}
                for d in (sp, sp.get("household") if isinstance(sp.get("household"), dict) else {}):
                    hk.update({k2: v for k2, v in d.items() if k2 in REG.scen_pass and k2 not in hk})
                out.append((m["exe"], self.stamp(ln, hk)))
                self.src_lines.append((n.id, j, lid, s))
        return out

    def withholding(self, res):
        """after phase 1: withholding on each cross-border flow (the source model's, capped by treaty or
        directive; else wht.json domestic capped), the tax of branches and source runs as credits"""
        D = self.D
        bypair = {}
        for n in self.nodes.values():
            for p in n.pay:
                w, why, oe = None, None, "1100" if not p["toCompany"] else "1200"
                w_model_ = ev_model_ = None
                if p.get("payIndex") and n.id in self.keys:
                    o = res.get(self.lid(n, "p1"), {})
                    ev = f"payment {p['payIndex']} ("
                    evs = [t for t in o.get("taxes", []) or [] if str(t.get("event", "")).startswith(ev)
                           and t.get("bearer") == "withheld"]
                    unread = any(re.match(rf"^\d{{4}} withholding on payment {p['payIndex']} \(", str(u))
                                 for u in o.get("unsupported", []) or [])
                    if evs and not unread:
                        w = sum(int(t.get("due", 0)) for t in evs)
                        oe = evs[0].get("oecd", oe)
                        why = "source model"
                        w_model_, ev_model_ = w, ev
                if p.get("whtExempt"):
                    if w:
                        self.wcharges.setdefault(n.id, []).append(
                            {"oecd": oe, "tax": "exemption from withholding", "event": f"flow {p['i']} ({p['kind']})",
                             "bearer": "withheld", "due": -w, "statute": p["whtExempt"], "by": "composer"})
                    w, why = 0, f"exempt: {p['whtExempt'][:80]}"
                if w is None:
                    rate, why = domestic_wht(D, p["src"], p["pk"], p["toCompany"])
                    if rate is None:
                        w, why = 0, f"no withholding known for {p['src']} {p['pk']} (wht.json)"
                        self.notes.append(f"flow {p['i']}: {why}")
                    else:
                        w = p["amount"] * rate // 10000
                        self.wcharges.setdefault(n.id, []).append(
                            {"oecd": oe, "tax": "withholding at source", "event": f"flow {p['i']} ({p['kind']})",
                             "bearer": "withheld", "due": w, "statute": why, "by": "composer"})
                sr = xrule(D, "sourceRules", p["src"], self.date)
                if w and sr and p["pk"] in sr.get("kinds", []) and int(n.spec.get("activeForeignIncomeBp", 0)) >= \
                        int(sr.get("payerActiveForeignBp", 10001)):
                    self.wcharges.setdefault(n.id, []).append(
                        {"oecd": oe, "tax": "payment treated as foreign-source", "event": f"flow {p['i']} ({p['kind']})",
                         "bearer": "withheld", "due": -w, "statute": sr["statute"], "by": "composer"})
                    w, why = 0, f"foreign-source payment ({sr['statute'][:80]})"
                if self.treaties and w:
                    cap, cw = treaty_cap(D, p["src"], p["res"], p["pk"], p["toCompany"], p["stakeBp"], self.date,
                                         p.get("recip"), directives=self.sc.get("directives") is not False, fee_facts=p.get("feeFacts"),
                                         held=p.get("heldDays"))
                    if cap is not None and w > p["amount"] * cap // 10000:
                        adj = p["amount"] * cap // 10000 - w
                        self.wcharges.setdefault(n.id, []).append(
                            {"oecd": oe, "tax": "treaty relief at source", "event": f"flow {p['i']} ({p['kind']})",
                             "bearer": "withheld", "due": adj, "statute": cw, "by": "composer"})
                        w += adj
                        why += f"; capped at {cap / 100:g} % by {cw}"
                    elif cap is None and cw:
                        why += f"; {cw}"
                bypair[p["i"]] = (w, why)
                if w_model_ and w != w_model_ and not off("eng11wl"):
                    # ENG11: what is left of the model's withheld lines of this payment after the composer's relief
                    if not hasattr(self, "wl11"):
                        self.wl11 = {}
                    self.wl11.setdefault(n.id, []).append((ev_model_, w_model_, w))
        for fr in self.sc.get("_outside_pay", []):
            if fr.get("stated") and not off("eng3c"):
                continue
            rate, why = domestic_wht(D, fr["src"], fr["pk"], fr["toCompany"])
            w = fr["amount"] * rate // 10000 if rate is not None else 0
            if self.treaties and w:
                cap, cw = treaty_cap(D, fr["src"], fr["res"], fr["pk"], fr["toCompany"], fr["stakeBp"], self.date,
                                     fr.get("recip"), directives=self.sc.get("directives") is not False, fee_facts=fr.get("feeFacts"),
                                     held=fr.get("heldDays"))
                if cap is not None and w > fr["amount"] * cap // 10000:
                    w, why = fr["amount"] * cap // 10000, f"{why}; capped by {cw}"
            bypair[fr["i"]] = (w, why)
            if w:
                self.wcharges.setdefault("outside:" + fr["src"], []).append(
                    {"oecd": "1100" if not fr["toCompany"] else "1200", "tax": "withholding at source",
                     "event": f"flow {fr['i']} ({fr['kind']})", "bearer": "withheld", "due": w, "statute": why,
                     "by": "composer"})
        srcw = {}
        for nid, j, lid, s in self.src_lines:
            o = res.get(lid, {})
            srcw[(nid, j)] = _itax(o) if "error" not in o else 0
        for n in self.nodes.values():
            for fr in n.foreign:
                if fr.get("pe"):
                    pn = self.nodes[fr["pe"]]
                    if pn.zero is not None:
                        fr["withheld"] = max(0, fr["amount"]) * pn.zero[0] // 10000
                    else:
                        o = res.get(self.lid(pn, "p1"), {})
                        fr["withheld"] = cv(_itax(o), pn.cc, n.cc) if "error" not in o else 0
                    fr["whtWhy"] = f"tax of the branch in {fr['src']}"
                elif fr.get("srcRun") is not None:
                    w = srcw.get((n.id, fr["srcRun"]), 0)
                    sh = [x for x in n.foreign if x.get("srcRun") == fr["srcRun"] and not x.get("pe")]
                    if len(sh) > 1:      # several flows in one source return: its tax shared by amount
                        tot = sum(x["amount"] for x in sh)
                        w = w * fr["amount"] // tot if tot else w // len(sh)
                    fr["withheld"] = cv(w, fr["src"], n.cc)
                    fr["whtWhy"] = f"tax of {fr['src']} on the non-resident's income"
                elif fr.get("i") is not None and fr["i"] in bypair:
                    w, why = bypair[fr["i"]]
                    w = cv(w, fr["src"], n.cc)
                    fr["withheld"] = w * fr.get("shareBp", 10000) // 10000 if "via" in fr else w
                    fr["whtWhy"] = why
                elif fr.get("stated") and not off("eng3c"):
                    fr["withheld"] = int(fr.get("foreignTaxRes", 0))
                    fr["whtWhy"] = "foreign tax stated by the scenario"
        self.source_gains()
        self.cfc(res)
        self._eng9_join()
        self._eng9_ptep()
        self.digital()
        self.credits()

    # -------------------------------------------------------------------- rules between lines (data/xrules.json)
    def source_gains(self):
        """non-residents' gains on shares taxed where the company (direct) or its assets (indirect) are, unless the
        treaty with the seller's state gives the gain to that state (grandfathering by acquisition date, LOB/PPT)"""
        D, X = self.D, self.D["x"].get("sourceGains") or {}
        for n in self.nodes.values():
            for fr in n.foreign:
                g = fr.get("gainSource")
                if not g or fr.get("srcRun") is not None:     # F3: a gain already taxed on a non-resident return there
                    continue
                asset, gain = g["asset"], max(0, g["gain"])
                issuer = cc_norm(asset.get("issuerCountry") or "")
                tax_total = 0
                cases = []
                if issuer and issuer != n.cc:
                    key = "partnershipInterest" if asset.get("kind") == "partnershipInterest" else "shares"
                    cases.append((issuer, key, 10000))
                for c, v in (asset.get("localValueBp") or {}).items():
                    c = cc_norm(c)
                    if c not in (issuer, n.cc):
                        cases.append((c, "indirect", int(v)))
                for c, key, share in cases:
                    r = next((x for x in (X.get(c) or {}).get(key) or [] if in_window(x, self.date)), None)
                    if not r:
                        continue
                    if key == "indirect" and share < int(r.get("minLocalValueBp", 0)):
                        continue
                    t = treaty(D, c, n.cc, self.date)
                    ok, why = treaty_benefit_ok(t, n.spec if n.kind != "household" else {})
                    tg = (t or {}).get("gains") or {}
                    if t and ok and self.treaties:
                        if key == "indirect" and tg.get("indirect", "residence") == "residence":
                            self.notes.append(f"{n.id}: indirect gain in {c} left to {n.cc} by treaty "
                                              f"({t.get('source', '')[:80]})")
                            continue
                        if key != "indirect" and (tg.get("shares") == "residence" or (
                                tg.get("grandfatheredBefore") and asset.get("acquired") and
                                str(asset["acquired"]) < tg["grandfatheredBefore"])):
                            self.notes.append(f"{n.id}: gain on {c} shares left to {n.cc} by treaty "
                                              f"({t.get('source', '')[:80]})")
                            continue
                    elif t and not ok:
                        self.notes.append(f"{n.id}: treaty {c}-{n.cc} not available for the gain: {why}")
                    base = cv(gain, n.cc, c) * share // 10000
                    due = base * int(r["rateBp"]) // 10000
                    tax_total += cv(due, c, n.cc)
                    extra_entry(self.sc, f"gains@{c}", c, cur_of(c),
                                {"oecd": "1100" if n.treat == "household" else "1200", "event": f"flow {fr.get('i')}",
                                 "tax": "tax on a non-resident's gain" + (" (indirect transfer)" if key == "indirect"
                                                                          else ""),
                                 "bearer": "entity", "base": base, "due": due, "statute": r["statute"],
                                 "by": "composer"})
                fr["withheld"] = tax_total
                fr["whtWhy"] = "source tax on the gain" if tax_total else "no source tax on the gain"

    def cfc(self, res):
        """controlled foreign company: the controlling owner's country includes the entity's (passive) income when
        it is taxed below the rule's threshold, with credit for the entity's tax (data/xrules.json cfc)"""
        D, X = self.D, dict(self.D["x"].get("cfc") or {})
        if not off("eng2c"):        # ENG2 patch 3: countries tabled in data/cfc_rules.json (xrules.json wins)
            for k2, v2 in ((self.D.get("cfc2") or {}).get("rules") or {}).items():
                X.setdefault(k2, v2)
        for s in list(self.nodes.values()):
            if s.treat not in ("opaque", "model") or s.kind == "household":
                continue
            line = self.line(s, "p1", drop=range(len(s.foreign))) if s.id in self.keys else None
            co = (line or {}).get("company") or dict(s.spec.get("company") or {})
            prof = int(co.get("profit", 0))
            if s.zero is not None:
                prof = int((s.spec.get("company") or {}).get("profit", 0)) + s.add.get("profit", 0) + \
                    sum(int(fr.get("amount", 0)) for fr in s.foreign if not fr.get("pe"))
            if prof <= 0:
                continue
            if s.zero is not None:
                tax = prof * s.zero[0] // 10000
            else:
                o = res.get(self.lid(s, "p1"), {})
                tax = _itax(o) if "error" not in o else 0
            etr = tax * 10000 // prof
            if s.spec.get("statedTaxRateBp") is not None and not off("eng18r"):
                etr = int(s.spec["statedTaxRateBp"])      # ENG18: the case states the company's own tax rate
            passive = int(s.spec.get("passiveIncome", -1))
            if passive < 0:
                passive = sum(int(x.get("amount", 0)) for x in s.spec.get("incomes") or []
                              if x.get("kind") in ("interest", "royalty", "dividend", "dividends", "rent")) + \
                    int(getattr(s, "passive_in", 0)) + \
                    sum(int(fr.get("amount", 0)) for fr in s.foreign
                        if fr.get("char") in ("interest", "royalty", "dividend", "rent") and not fr.get("pe"))
            owners = list(s.owners)
            direct = {self.alias.get(o, (o,))[0] for o, _ in s.owners}
            # owners up a chain of companies with a model: the product of the stakes (indirect holdings count)
            frontier, seen, ind = list(s.owners), {s.id}, {}
            for _ in range(6):
                nxt = []
                for o, sh in frontier:
                    a = self.alias.get(o)
                    M = self.nodes.get(a[0]) if a else None
                    # F4: the chain also runs through an intermediate without company tax (M.zero) and through a
                    # transparent one: control is counted through any entity (e.g. ITAA 1936 s. 349 ff. indirect control
                    # interests; IRC s. 958 (a) (2); AStG s. 7 (2))
                    if M is None or M.id in seen or M.kind == "household" or \
                            M.treat not in ("opaque", "model", "transparent", "pe") and not off("f4"):
                        continue
                    if off("f4") and (M.treat not in ("opaque", "model") or M.zero is not None):
                        continue
                    seen.add(M.id)
                    for o2, sh2 in M.owners:
                        eff = sh * sh2 // 10000
                        nxt.append((o2, eff))
                        k2 = self.alias.get(o2, (o2,))[0]
                        if k2 not in direct and k2 != s.id:
                            ind[o2] = ind.get(o2, 0) + eff
                frontier = nxt
                if not frontier:
                    break
            owners += sorted(ind.items())
            for owner, share in owners:
                a = self.alias.get(owner)
                O = self.nodes.get(a[0]) if a else None
                if O is None or O.cc == s.cc or O.treat in ("nowhere", "transparent", "exempt"):
                    continue
                key = O.cc if O.kind != "household" else f"{O.cc}-IIT"
                r = next((x for x in (X.get(key) or []) if in_window(x, self.date)), None)
                if not r:
                    continue
                # ENG24 (switch eng24c): `income: "spf"`: the rule of ATAD art. 7 (2) (b) and 8 (2). Only the
                # undistributed income that arises from assets and risks run by the controlling company's people is
                # attributed, by the owner's share, and only when the scenario states that amount on the controlled
                # company (`controllerFunctionsIncome`); the low-tax test is the row's own
                # (`lowTaxBelowShareOfDomesticBp`: the tax paid against that share of the tax the owner's state
                # would charge on the same profit); exemptions `exemptProfitMax` (with `exemptNonTradingMax`) and
                # `exemptMarginMaxBp` (profit against operating costs)
                spf24 = r.get("income") == "spf"
                if spf24 and off("eng24c"):
                    continue
                if "ownerMinBp" in r and not off("eng4o"):
                    # ENG4 patch 7: control by the residents of the owner's state together, and a lower threshold
                    # for the owner's own share
                    def _cc(o_):
                        a_ = self.alias.get(o_)
                        n_ = self.nodes.get(a_[0]) if a_ else None
                        return n_.cc if n_ is not None else None
                    nd_ = len(s.owners)
                    tot_ = max(sum(sh_ for o_, sh_ in owners[:nd_] if _cc(o_) == O.cc),
                               sum(sh_ for o_, sh_ in owners[nd_:] if _cc(o_) == O.cc), share)
                    if tot_ < int(r.get("controlBp", 5001)) or share < int(r["ownerMinBp"]):
                        continue
                elif share < int(r.get("controlBp", 5001)):
                    continue
                low = True
                if "lowTaxBelowBp" in r:
                    low = etr < int(r["lowTaxBelowBp"])
                if "lowTaxBelowRatioBp" in r:
                    low = etr < int(r["domesticRateBp"]) * int(r["lowTaxBelowRatioBp"]) // 10000
                if "lowTaxBelowShareOfDomesticBp" in r and not off("eng24c"):
                    dom24 = int(r.get("domesticRateBp") or cit_rate_bp(D, O.cc, self.Y, self.date) or 0)
                    low = dom24 > 1 and etr * 10000 < dom24 * int(r["lowTaxBelowShareOfDomesticBp"])
                if r.get("listed") and listed(D, r["listed"], s.cc, "lowTax", self.date):
                    low = True
                if not low:
                    continue
                # ENG2 patch 3: a minimum share of passive income; states whose companies are not attributed
                if "passiveShareMinBp" in r and passive * 10000 < prof * int(r["passiveShareMinBp"]) and                         ("passiveShareMaxAmount" not in r or
                         cv(passive, s.cc, O.cc) <= int(r["passiveShareMaxAmount"])):
                    continue
                if iso(s.cc) in (r.get("exemptStates") or []):
                    continue
                sub = (s.spec.get("substance") or {}).get("economicActivity")
                if sub and (r.get("substanceExempt") or (r.get("substanceExemptEU") and s.cc in EU) or
                            (r.get("substanceExemptEEA") and s.cc in EEA)):
                    s.notes.append(f"CFC rule of {O.cc} not applied: substantive economic activity")
                    continue
                st24 = None
                if spf24:
                    st24 = s.spec.get("controllerFunctionsIncome")
                    if st24 is None:
                        s.notes.append(f"CFC rule of {O.cc} not applied: the scenario does not state the income that "
                                       f"arises from functions carried out by the controlling company")
                        continue
                    if "exemptProfitMax" in r and cv(prof, s.cc, O.cc) <= int(r["exemptProfitMax"]) and \
                            ("exemptNonTradingMax" not in r or
                             cv(max(0, passive), s.cc, O.cc) <= int(r["exemptNonTradingMax"])):
                        s.notes.append(f"CFC rule of {O.cc} not applied: profit within the exempt amount")
                        continue
                    cs24 = int((s.spec.get("company") or {}).get("turnover", 0)) - \
                        int((s.spec.get("company") or {}).get("profit", 0))
                    if "exemptMarginMaxBp" in r and cs24 > 0 and prof * 10000 <= cs24 * int(r["exemptMarginMaxBp"]):
                        s.notes.append(f"CFC rule of {O.cc} not applied: profit within the exempt share of costs")
                        continue
                ok = r.get("ownerKeys")
                if ok and O.kind != "household" and O.treat in ("opaque", "model"):
                    # the owner's model computes the inclusion, deduction and credit from these keys
                    pas = max(0, min(passive, prof)) * share // 10000
                    oth = max(0, prof - passive) * share // 10000
                    tp, tt = tax * pas // prof, tax * oth // prof
                    got = []
                    for k, v in ((ok.get("income"), pas - tp), (ok.get("taxes"), tp), (ok.get("testedIncome"), oth - tt),
                                 (ok.get("testedTaxes"), tt)):
                        if k and v > 0:
                            O.cattrs[k] = O.cattrs.get(k, 0) + cv(v, s.cc, O.cc)
                            got.append(k)
                    s.notes.append(f"controlled foreign company of {O.id}: income and taxes passed to its line "
                                   f"({', '.join(got) or 'nothing'}; ETR {etr / 100:.1f} %)")
                    if got:     # the owner's line is re-run with the keys (phase 2 runs lines with foreign items)
                        O.foreign.append({"i": None, "kind": "cfc", "char": "business", "amount": 0, "src": s.cc,
                                          "res": O.cc, "pk": None, "person": a[1], "stakeBp": share, "withheld": 0,
                                          "relief": "credit", "cfc": s.id, "whtWhy": "CFC income passed as keys"})
                    continue
                base24 = passive if r.get("income") == "passive" else prof
                if spf24:
                    base24 = max(0, min(prof, int(st24)))
                inc = base24 * share // 10000
                wtax = tax * inc // prof
                ts = r.get("tested")
                if ts and r.get("income") == "passive":
                    # the other income is included in part (a deduction on it at the owner), with a partial credit
                    oth = max(0, prof - passive) * share // 10000
                    inc_t = oth * int(ts.get("inclusionBp", 10000)) // 10000
                    wtax += tax * inc_t // prof * int(ts.get("creditBp", 10000)) // 10000
                    inc += inc_t
                if inc <= 0:
                    continue
                O.foreign.append({"i": None, "kind": "cfc",
                                  "char": r.get("char") or ("dividend" if O.kind == "household" else "business"),
                                  "amount": cv(inc, s.cc, O.cc),
                                  "src": s.cc, "res": O.cc, "pk": None, "person": a[1], "stakeBp": share,
                                  "withheld": cv(wtax, s.cc, O.cc), "relief": "credit", "cfc": s.id,
                                  "whtWhy": f"tax of {s.id} on the income attributed ({r['statute'][:90]})"})
                s.notes.append(f"controlled foreign company of {O.id}: {inc} attributed (ETR {etr / 100:.1f} %)")

    def _eng9_ptep(self):
        """ENG9 (switch eng9d): IRC s. 960 (d) (4) (P.L. 119-21 s. 70312 (b)): no credit for 10 % of the foreign income
        taxes on an amount excluded under s. 959 (a) by reason of a s. 951A inclusion. A flow to a US company with
        `previouslyTaxedTestedIncome: true`: the tax withheld on it that the credit route would credit is cut."""
        if off("eng9d"):
            return
        r9 = xrule(self.D, "cfcDetail", "US", self.date) or {}
        if r9.get("ptepDisallowBp") is None or str(self.date) < str(r9.get("ptepFrom", "")):
            return
        fl = self.sc.get("flows") or []
        for O in self.nodes.values():
            if O.cc != "US" or O.kind == "household":
                continue
            for fr in O.foreign:
                i9 = fr.get("i")
                f9 = fl[i9] if isinstance(i9, int) and 0 <= i9 < len(fl) else {}
                w9 = int(fr.get("withheld") or 0)
                if f9.get("previouslyTaxedTestedIncome") and w9 > 0 and "_ptep9" not in fr:
                    cut = w9 * int(r9["ptepDisallowBp"]) // 10000
                    fr["withheld"], fr["_ptep9"] = w9 - cut, cut
                    O.notes.append(f"flow {i9}: {cut} of the {w9} foreign tax on a distribution of previously taxed "
                                   f"tested income is not creditable ({str(r9.get('ptepStatute', ''))[:90]})")

    def _eng9_join(self):
        """ENG9 (switch eng9j; parts eng9jc, eng9jf; a scenario's `detail.memoOnly` or a part's `memoOnly`): the
        figures of the scenario section `detail` enter the holder's line through the engine's own routes.
        * A CFC inclusion becomes the foreign item Plan.cfc itself makes (kind cfc, relief credit; the foreign tax
          attributable to the holder is the tax to credit, and phase 2 limits the credit to the tax the item bears).
          Where the holder's CFC rule passes owner keys (US corporate holder) the tested income and its taxes go to
          the owner's line as those keys and the model computes the inclusion, deduction and deemed-paid credit.
          An attribution Plan.cfc made for the same company (the part's `entity`) is replaced, not added to.
        * An individual's foreign items that bear foreign tax become foreign income items with that tax to credit."""
        if off("eng9j") or (self.sc.get("detail") or {}).get("memoOnly"):
            return
        X = dict(self.D["x"].get("cfc") or {})
        if not off("eng2c"):
            for k2, v2 in ((self.D.get("cfc2") or {}).get("rules") or {}).items():
                X.setdefault(k2, v2)
        for O in list(self.nodes.values()):
            for jn in getattr(O, "d9join", None) or []:
                amt, cr = int(round(jn["amount"])), int(round(jn["credit"]))
                if O.id not in self.keys:
                    O.notes.append(f"detail {jn['mode']} {jn.get('name') or ''}: the holder has no model line: "
                                   f"memo lines only: FLAG detailMemoOnly")
                    continue
                if jn["mode"] in ("cfc", "tested", "subpartF"):
                    if off("eng9jc"):
                        continue
                    if jn.get("entity"):
                        O.foreign[:] = [fr for fr in O.foreign
                                        if not (fr.get("kind") == "cfc" and fr.get("cfc") == jn["entity"])]
                    key = O.cc if O.kind != "household" else f"{O.cc}-IIT"
                    r = next((x for x in (X.get(key) or []) if in_window(x, self.date)), None) or {}
                    ok = r.get("ownerKeys")
                    tag = jn.get("entity") or f"detail:{jn.get('name') or 'cfc'}"
                    if ok and O.kind != "household" and O.treat in ("opaque", "model"):
                        ki, kt = (ok.get("testedIncome"), ok.get("testedTaxes")) if jn["mode"] == "tested" else \
                            (ok.get("income"), ok.get("taxes"))
                        net = amt if jn["mode"] in ("tested", "subpartF") else amt - cr
                        got = []
                        for k, v in ((ki, net), (kt, cr)):
                            if k and v > 0:
                                O.cattrs[k] = O.cattrs.get(k, 0) + v
                                got.append(k)
                        if got:
                            O.foreign.append({"i": None, "kind": "cfc", "char": "business", "amount": 0,
                                              "src": jn["src"], "res": O.cc, "pk": None, "person": jn["person"],
                                              "stakeBp": 10000, "withheld": 0, "relief": "credit", "cfc": tag,
                                              "whtWhy": "detail.cfc: income and taxes passed as keys"})
                        O.notes.append(f"detail.cfc {jn.get('name') or ''}: passed to the holder's line as keys "
                                       f"({', '.join(got) or 'nothing'})")
                        continue
                    if amt <= 0:
                        continue
                    O.foreign.append({"i": None, "kind": "cfc",
                                      "char": r.get("char") or ("dividend" if O.kind == "household" else "business"),
                                      "amount": amt, "src": jn["src"], "res": O.cc, "pk": None,
                                      "person": jn["person"], "stakeBp": 10000, "withheld": cr, "relief": "credit",
                                      "cfc": tag, "whtWhy": f"detail.cfc: foreign tax attributable to the holder "
                                                            f"({jn['statute'][:80]})"})
                    O.notes.append(f"detail.cfc {jn.get('name') or ''}: {amt} included in the holder's line, "
                                   f"foreign tax {cr} to credit")
                elif jn["mode"] == "item":
                    ch = {"dividends": "dividend", "royalties": "royalty", "rents": "rent"}.get(jn["char"], jn["char"])
                    if off("eng9jf") or O.kind != "household" or amt <= 0:
                        continue
                    if ch not in ("dividend", "interest"):      # a household line lands no royalty or rent item
                        O.notes.append(f"detail.foreignTaxCredit {jn.get('name') or ch}: a {ch} item is not "
                                       f"landed on a household line: memo lines only: FLAG detailMemoOnly")
                        continue
                    O.foreign.append({"i": None, "kind": ch, "char": ch, "amount": amt, "src": jn["src"],
                                      "res": O.cc, "pk": None, "person": jn["person"], "stakeBp": 0, "withheld": cr,
                                      "relief": "credit", "detail": True,
                                      "whtWhy": "detail.foreignTaxCredit: foreign tax stated by the scenario"})
                    O.notes.append(f"detail.foreignTaxCredit {jn.get('name') or ch}: {amt} in the holder's line, "
                                   f"foreign tax {cr} to credit")

    def digital(self):
        """taxes on digital revenue earned in a country without a permanent establishment there"""
        X = self.D["x"].get("digital") or {}
        for n in self.nodes.values():
            mr = n.spec.get("marketRevenue") if n.kind != "household" else None
            if not mr:
                continue
            world = int(n.spec.get("groupRevenueEur", 0))
            for c, rev in mr.items():
                c = cc_norm(c)
                if c == n.cc:
                    continue
                r = next((x for x in X.get(c) or [] if in_window(x, self.date)), None)
                if not r or (r.get("noPEOnly") and f"{n.id}#pe{c}" in self.nodes):
                    continue
                rev = int(rev)
                rev_eur = rev / (FX.get(cur_of(c)) or 1) * FX.get("EUR", 0.885)
                if world < int(r.get("worldRevenueEur", 0)) or rev_eur < int(r.get("localRevenueEur", 0)):
                    continue
                base = max(0, rev - int(r.get("allowanceLocal", 0)))
                extra_entry(self.sc, f"digital@{c}", c, cur_of(c),
                            {"oecd": "5120" if c != "KE" else "1200", "tax": "tax on digital revenue",
                             "event": n.id, "bearer": "entity", "base": base,
                             "due": base * int(r["rateBp"]) // 10000, "statute": r["statute"], "by": "composer"})

    def credits(self):
        """entity inputs: research credits (data/xrules.json rd) and other income-tax credits ('taxCredits')"""
        X = self.D["x"].get("rd") or {}
        for n in self.nodes.values():
            if n.kind == "household" or n.id not in self.keys:
                continue
            rd = int(n.spec.get("rdCosts", 0))
            if rd:
                r = next((x for x in X.get(n.cc) or [] if in_window(x, self.date)), None)
                if r:
                    base = rd - (0 if r.get("reimbursedQualify") else int(n.spec.get("rdReimbursed", 0)))
                    cr = max(0, base) * int(r["rateBp"]) // 10000
                    if cr:
                        self.wcharges.setdefault(n.id, []).append(
                            {"oecd": "1200", "tax": "research credit", "event": "year", "bearer": "entity", "due": -cr,
                             "statute": r["statute"], "by": "composer", "refundable": True})
            for c in n.spec.get("taxCredits") or []:
                self.wcharges.setdefault(n.id, []).append(
                    {"oecd": "1200", "tax": "income-tax credit (input)", "event": "year", "bearer": "entity",
                     "due": -int(c.get("amount", 0)), "statute": c.get("statute", "entity input taxCredits"),
                     "by": "composer", "refundable": bool(c.get("refundable"))})

    def phase2(self, res):
        """recipients of foreign income: the residence line with each item as the model reads it, plus the line
        without the credited items (the limitation of a credit the model does not give itself)"""
        out = []
        for n in self.nodes.values():
            if not n.foreign or n.id not in self.keys:
                continue
            who = "individual" if n.treat == "household" else "company"
            mode, credit, exempt = {}, [], []
            for j, fr in enumerate(n.foreign):
                dated = self.sc.get("lawBefore") or self.sc.get("law") or (self.sc.get("lawAsOf") and not off("scenario"))
                rdate = f"{fr['earnedYear']}-12-31" if fr.get("earnedYear") and not dated else self.date
                if who == "company":
                    fr["_modelTrigger"] = (fr.get("pf") or {}).get("days") is not None or any(
                        k_ in (n.spec.get("company") or {}) for k_ in ("participationHeldDays", "participationCost"))
                meth, st = relief_method(self.D, n.cc, who, fr["char"], fr, rdate)
                if fr.get("relief"):
                    meth = fr["relief"]
                if fr.get("levy") and not fr.get("_levyDone"):
                    lr = xrule(self.D, "levy", n.cc, self.date)
                    fr["_levyDone"] = True
                    if lr and lr.get("method") == "credit":
                        fr["withheld"] = int(fr.get("withheld", 0)) + fr["levy"]
                        fr["levyTreatment"] = f"credited ({lr['statute'][:80]})"
                    else:
                        fr["amount"] -= fr["levy"]
                        fr["levyTreatment"] = f"deducted ({(lr or {}).get('statute', 'no rule: deducted')[:80]})"
                if fr.get("structuredArrangement"):
                    sr = xrule(self.D, "structured", n.cc, self.date)
                    if sr and sr.get("denied"):
                        meth, st = "none", sr["statute"]
                if meth == "deduction" and not fr.get("_dedDone"):
                    # XB-02: no credit; the foreign tax is deducted from the item (taxed net), as the levy above
                    fr["_dedDone"] = True
                    w02 = max(0, min(int(fr.get("withheld", 0) or 0), int(fr.get("amount", 0) or 0)))
                    fr["amount"] -= w02
                    fr["foreignTaxDeducted"] = w02
                    fr["withheld"] = 0
                    if w02:
                        _note1(n, f"{fr['char']} from {fr['src']}: no credit, foreign tax {w02} deducted from the "
                                  f"item ({(st or 'relief.json')[:120]})")
                fr["reliefMethod"] = meth
                if st:
                    fr["reliefStatute"] = st
                fr.pop("_credShare14", None)
                if who == "company" and fr["char"] == "dividend" and meth == "credit" and not off("eng14c"):
                    # ENG14 (eng14c): a dividend the model excludes in part: the foreign tax counts in the share the
                    # statute allows (relief.json <CC>.dividendExcludedCredit)
                    dc14 = (self.D["relief"].get(n.cc) or {}).get("dividendExcludedCredit")
                    while isinstance(dc14, list):
                        dc14 = next((e14 for e14 in dc14 if in_window(e14, rdate)), None)
                    if isinstance(dc14, dict) and in_window(dc14, rdate) and not fr.get("_partExempt") and \
                            fr.get("payerPrivilegedRegime") is not True and \
                            int(fr.get("stakeBp", 0)) >= int(dc14.get("minStakeBp", 0)):
                        fr["_credShare14"] = (int(dc14["creditableShareBp"]), str(dc14.get("statute", "")))
                if meth == "remittance":
                    taxed = fr.get("remitted", True) is not False
                    if taxed and fr.get("_remitRule") == "sameYear":
                        taxed = int(fr.get("remittedYear") or self.Y) == int(fr.get("earnedYear") or self.Y)
                    fr["remittedTaxed"] = taxed
                    if not taxed:
                        exempt.append(j)
                        continue
                if meth == "exemption":
                    exempt.append(j)
                    continue
                if who == "individual" and fr["char"] in ("dividend", "interest", "royalty", "rent") and \
                        probe(n.cc, self.Y, f"incf:{fr['pk'] or fr['char']}"):
                    mode[j] = "incomes"
                    if meth == "credit" and probe(n.cc, self.Y, f"credit:{fr['pk'] or fr['char']}"):
                        fr["creditBy"] = "model"
                        continue
                if meth in ("credit", "remittance"):
                    credit.append(j)
            self.relief[n.id] = {"mode": mode, "credit": credit, "exempt": exempt}
            out.append((meta(n.cc)["exe"], self.line(n, "full", mode, drop=exempt)))
            if credit:
                out.append((meta(n.cc)["exe"], self.line(n, "nocredit", mode, drop=set(exempt) | set(credit))))
            cl = (self.D["relief"].get(n.cc) or {}).get("creditLimit") if not off("eng3c") else None
            if credit and isinstance(cl, dict) and cl.get("mode") in ("perItem", "perCountry") and \
                    in_window(cl, self.date):
                # ENG3: the credit is limited item by item, or source state by source state (relief.json creditLimit)
                gs = {}
                for j in credit:
                    gs.setdefault(str(n.foreign[j]["src"]) if cl["mode"] == "perCountry" else f"{j:04d}", []).append(j)
                if len(gs) > 1:
                    gl = [js for _, js in sorted(gs.items())]
                    for gi, js in enumerate(gl):
                        out.append((meta(n.cc)["exe"], self.line(n, f"nocredit_g{gi}", mode,
                                                                 drop=set(exempt) | set(js))))
                    self.relief[n.id]["groups"] = gl
                    self.relief[n.id]["limitStatute"] = cl.get("statute")
        return out

    def globe(self, res, notes):
        """minimum tax of a large group (scenario 'group': {revenueEur, upe}): per jurisdiction, top-up =
        (15 % - effective rate) x (GloBE income - substance-based income exclusion), collected by the jurisdiction's
        domestic minimum tax, else the parent's income inclusion rule, else an undertaxed profits rule
        (data/xrules.json globe). Covered taxes: the entities' income-tax charges; refundable credits count as income."""
        G = self.D["x"].get("globe") or {}
        grp = self.sc.get("group") or {}
        if not G or int(grp.get("revenueEur", 0)) < int(G.get("revenueEurMin", 750000000)):
            return []
        J = {}
        for n in self.nodes.values():
            if n.kind == "household" or n.treat not in ("opaque", "model", "pe"):
                continue
            if n.zero is not None:
                co = n.spec.get("company") or {}
                inc = int(n.spec.get("peProfit", co.get("profit", 0))) + n.add.get("profit", 0)
                tax = max(0, inc) * n.zero[0] // 10000
                rev = int(co.get("turnover", max(0, inc)))
            elif n.id in self.keys:
                rl = self.relief.get(n.id)
                tag = "full" if rl else "p1"
                o = res.get(self.lid(n, tag), {})
                if "error" in o:
                    continue
                ln = self.line(n, tag, rl["mode"] if rl else None, rl["exempt"] if rl else range(len(n.foreign)))
                co = ln.get("company") or {}
                inc = int(co.get("profit", 0)) - int(co.get("dividendsReceived", 0)) - sum(
                    fr["amount"] for j, fr in enumerate(n.foreign) if fr.get("pe") and not (rl and j in rl["exempt"]))
                tax = sum(int(t.get("due", 0)) for t in o.get("taxes", []) or []
                          if t.get("oecd") == "1200" and t.get("bearer", "entity") == "entity")
                rev = int(co.get("turnover", 0))
            else:
                continue
            for c in self.wcharges.get(n.id, []):
                if c.get("oecd") == "1200" and c.get("bearer") == "entity":
                    if c.get("refundable"):
                        inc += -int(c["due"])
                    else:
                        tax += int(c["due"])
            gi = n.spec.get("globe") or {}
            pay = int(gi.get("payroll", (n.spec.get("company") or {}).get("payroll", 0)))
            tang = int(gi.get("tangibleAssets", n.spec.get("tangibleAssets", 0)))
            j = J.setdefault(n.cc, {"inc": 0, "tax": 0, "pay": 0, "tang": 0, "rev": 0})
            for k, v in (("inc", inc), ("tax", tax), ("pay", pay), ("tang", tang), ("rev", rev)):
                j[k] += v
        yr = str(min(max(int(self.date[:4]), 2024), 2033))
        pr, tr = (G.get("sbie") or {}).get(yr, [500, 500])
        upe = self.nodes.get(self.alias.get(grp.get("upe"), (grp.get("upe"),))[0])
        ucc = upe.cc if upe else None
        sbs = G.get("sideBySide") or {}
        spared = bool(ucc and in_window(sbs, self.date) and (ucc in sbs.get("upeCountries", []) or
                                                            iso(ucc) in sbs.get("upeCountries", [])))
        C = G.get("countries") or {}

        def has(cc, k):
            d = (C.get(cc) or {}).get(k)
            return bool(d and d <= self.date)
        out = []
        eur = FX.get("EUR", 0.885)
        for cc, j in J.items():
            if j["inc"] <= 0:
                continue
            fx = FX.get(cur_of(cc)) or 1
            if j["rev"] / fx * eur < int(G.get("deMinimisRevenueEur", 0)) and \
                    j["inc"] / fx * eur < int(G.get("deMinimisIncomeEur", 0)):
                notes.append(f"globe {cc}: de minimis")
                continue
            etr = j["tax"] * 10000 // j["inc"]
            pct = int(G.get("minimumBp", 1500)) - etr
            if pct <= 0:
                continue
            sbie = j["pay"] * pr // 10000 + j["tang"] * tr // 10000
            top = max(0, j["inc"] - sbie) * pct // 10000
            if top <= 0:
                notes.append(f"globe {cc}: ETR {etr / 100:.2f} %, top-up nil after the substance-based exclusion "
                             f"({sbie})")
                continue
            how, at = None, None
            if has(cc, "qdmtt"):
                how, at = "domestic minimum top-up tax", cc
            elif ucc and has(ucc, "iir") and not spared and ucc != cc:
                how, at = "income inclusion rule", ucc
            else:
                ks = [k for k in J if k != cc and has(k, "utpr")] if not spared else []
                if ks:
                    how, at = "undertaxed profits rule", ks[0]
            if not how:
                notes.append(f"globe {cc}: ETR {etr / 100:.2f} %, top-up {top} not collected (no rule applies"
                             f"{'; parent spared under the side-by-side package' if spared else ''})")
                continue
            due = cv(top, cc, at)
            cur = cur_of(at)
            out.append({"id": f"globe:{cc}@{at}", "kind": "rule", "country": at, "treatment": "composer",
                        "currency": cur, "tax": due, "net": due, "byOecd": {"1200": due},
                        "composer": [{"oecd": "1200", "tax": f"minimum tax: {how}", "event": f"jurisdiction {cc}",
                                      "bearer": "entity", "base": max(0, j["inc"] - sbie), "due": due,
                                      "statute": G.get("statute"), "by": "composer",
                                      "detail": {"income": j["inc"], "coveredTaxes": j["tax"], "etrBp": etr,
                                                 "sbie": sbie, "topUpBp": pct}}],
                        "taxUsd": to_usd(at, due, cur), "netUsd": to_usd(at, due, cur)})
        return out

    def result(self, res, explain=False, lines=None):
        ents, tot_by_cc, notes = [], {}, list(self.notes)
        for n in self.nodes.values():
            notes += [f"{n.id}: {x}" for x in n.notes]

        def book(e, cc, cur):
            b = tot_by_cc.setdefault(cc, {"tax": 0, "benefits": 0, "net": 0, "currency": cur})
            b["tax"] += e["tax"]
            b["benefits"] += e.get("benefits", 0)
            b["net"] += e["net"]

        for n in self.nodes.values():
            e = {"id": n.id, "kind": n.kind, "country": n.cc, "treatment": n.treat}
            comp = list(self.wcharges.get(n.id, [])) + list(getattr(n, "chg33", None) or []) +                 list(getattr(n, "chg33x", None) or []) + \
                list(getattr(n, "memo", None) or []) + \
                list(getattr(n, "gmemo", None) or []) + list(getattr(n, "lmemo", None) or [])
            ts = []
            cur = (meta(n.cc) or {}).get("currency")
            if n.id in self.keys:
                tag = "full" if n.id in self.relief else "p1"
                o = res.get(self.lid(n, tag), {"error": "not run"})
                e["yearKey"] = self.keys[n.id]
                if "error" in o:
                    e["error"] = o["error"]
                else:
                    ts = list(o.get("taxes", []) or [])
                    cur = o.get("currency") or cur
                    e["gradeC"] = gradec(o)
                    e["benefits"] = int(o.get("benefits", 0) or 0)
                    if explain:
                        e["taxes"] = [{k: t.get(k) for k in ("oecd", "tax", "event", "bearer", "base", "due",
                                                               "statute")} for t in ts if t.get("due")]
                        for ev11, wm11, wf11 in (getattr(self, "wl11", None) or {}).get(n.id, []):
                            for t11 in e["taxes"]:
                                if t11.get("bearer") == "withheld" and str(t11.get("event", "")).startswith(ev11):
                                    t11["dueAfterRelief"] = int(round(int(t11.get("due", 0)) * wf11 / wm11))
                                    t11["relief"] = "see the entity's composer lines for this payment"
                        e["unsupported"] = (o.get("unsupported") or [])[:20]
                rl = self.relief.get(n.id)
                ss = self.sc.get("socialSecurity", "stateOfWork")
                if rl and ss == "stateOfWork" and "error" not in o and any(
                        n.foreign[j].get("srcRun") is not None and n.foreign[j]["char"] == "wages"
                        for j in rl["credit"] + rl["exempt"]) and rl["credit"]:
                    # wages taxed where the work is done: social security of that state only (Reg. (EC) 883/2004
                    # art. 11 (3) (a); the same rule in bilateral social security agreements)
                    o2 = res.get(self.lid(n, "nocredit"), {})
                    if "error" not in o2:
                        soc = ("2100", "2200", "2300", "3000")
                        ts = [t for t in ts if t.get("oecd") not in soc] + \
                             [t for t in o2.get("taxes", []) or [] if t.get("oecd") in soc]
                        ws_ = sorted({str(n.foreign[j].get("src")) for j in rl["credit"] + rl["exempt"]
                                      if n.foreign[j]["char"] == "wages" and n.foreign[j].get("src")})
                        in_ = EU | {"IS", "LI", "NO", "CH"}
                        if off("eng11ssc") or (n.cc in in_ and all(w_ in in_ for w_ in ws_)):
                            notes.append(f"{n.id}: social contributions on foreign wages left to the state of work "
                                         f"(Reg. (EC) 883/2004 art. 11 (3) (a))")
                        else:
                            # ENG11: outside the EU/EEA/CH the regulation does not apply; no agreement is tabled
                            notes.append(f"FLAG socialSecurityAgreementNotTabled: {n.id}: social contributions on "
                                         f"foreign wages left to the state of work ({', '.join(ws_) or '?'}) as under "
                                         f"a social security agreement; none is tabled for {n.cc}: {n.cc} may charge "
                                         f"its own contributions as well")
                if rl and rl["credit"] and "error" not in o:
                    o2 = res.get(self.lid(n, "nocredit"), {})
                    if "error" not in o2:
                        wsum = sum(cw14(n.foreign[j]) for j in rl["credit"])
                        names = (self.D["relief"].get(n.cc) or {}).get("creditAgainst")
                        lim = max(0, _itax(o, names) - _itax(o2, names))
                        cr = min(wsum, lim)
                        memo, how = [], ""
                        cs14 = [n.foreign[j]["_credShare14"] for j in rl["credit"] if n.foreign[j].get("_credShare14")]
                        how14 = (f"; foreign tax on a dividend excluded in part counted for {cs14[0][0] / 100:g} % "
                                 f"({cs14[0][1][:80]})") if cs14 else ""
                        if not off("eng3c"):
                            rr = self.D["relief"].get(n.cc) or {}
                            oe_ = "1100" if n.treat == "household" else "1200"
                            gs = rl.get("groups")
                            if gs:
                                lim = cr = 0
                                for gi, js in enumerate(gs):
                                    og = res.get(self.lid(n, f"nocredit_g{gi}"), {})
                                    lg = max(0, _itax(o, names) - _itax(og, names)) if "error" not in og else 0
                                    lim += lg
                                    cr += min(sum(cw14(n.foreign[j]) for j in js), lg)
                                lim0 = max(0, _itax(o, names) - _itax(o2, names))
                                lim, cr = min(lim, lim0), min(cr, lim0)    # never more than the tax on all of them
                                how = f"; limited {len(gs)} times ({str(rl.get('limitStatute'))[:80]})"
                            clp, pg = rr.get("creditLimit"), None
                            if not off("eng4c") and not gs and isinstance(clp, dict) and \
                                    clp.get("mode") == "proportional" and in_window(clp, self.date) and \
                                    ("household" if n.treat == "household" else "company") in \
                                    (clp.get("appliesTo") or ["company"]):
                                # ENG4 patch 1: the limit is a proportion of the whole tax
                                T_ = max(0, _itax(o, names))
                                W_ = 0
                                if n.treat == "household" or clp.get("denominator") == "taxBase":
                                    W_ = max([int(t.get("base", 0) or 0) for t in o.get("taxes", []) or []
                                              if t.get("oecd") == oe_ and t.get("bearer", "entity") == "entity" and
                                              int(t.get("due", 0) or 0) > 0 and
                                              (not names or any(str(t.get("tax", "")).startswith(x) for x in names))]
                                             or [0])
                                # ENG4 patch 2: the entire income as the scenario states it (before donations ...)
                                W_ = int((n.spec.get("company") or {}).get("entireIncome", 0) or 0) or W_
                                if W_ <= 0 and n.treat != "household":
                                    W_ = int((self.line(n, "full", rl["mode"], drop=rl["exempt"]).get("company")
                                              or {}).get("profit", 0) or 0)
                                if W_ > 0 and T_ > 0:
                                    pg = prop_limit(clp, n, rl["credit"], T_, W_)
                                    lim, cr = pg[0], pg[1]
                                    how = f"; {pg[2]} proportional limit(s): tax {T_} x foreign income / {W_} " \
                                          f"({str(clp.get('statute'))[:70]})"
                            cf = rr.get("creditCarryForward") if isinstance(rr.get("creditCarryForward"), dict) else None
                            if cf and not in_window(cf, self.date):
                                cf = None
                            bf = int(n.spec.get("foreignTaxCreditBroughtForward", 0) or 0)
                            if bf and cf and not gs:
                                wsum += bf
                                cr = min(cr + bf, lim) if pg else min(wsum, lim)
                                how += f"; {bf} brought forward ({cf.get('statute', '')[:60]})"
                            if cf and cf.get("kinds") and not any(
                                    (n.foreign[j].get("kind") in cf["kinds"] or n.foreign[j].get("char") in cf["kinds"])
                                    for j in rl["credit"]):
                                cf = None       # the excess of this kind of income is not carried forward
                            if gs or bf or self.sc.get("memo") or any(n.foreign[j].get("stated") for j in rl["credit"]):
                                memo = [{"oecd": oe_, "tax": "memo: foreign tax not relieved by credit",
                                         "event": "foreign income", "bearer": "memo", "base": wsum - cr, "due": 0,
                                         "statute": "foreign tax less the credit given", "by": "composer"}]
                                if cf:
                                    memo.append({"oecd": oe_, "tax": "memo: foreign tax credit carried forward",
                                                 "event": "foreign income", "bearer": "memo", "base": wsum - cr,
                                                 "due": 0, "statute": cf.get("statute"), "by": "composer"})
                        if cr or memo:
                            comp.append({"oecd": "1100" if n.treat == "household" else "1200",
                                         "tax": "foreign tax credit", "event": "foreign income", "bearer": "entity",
                                         "due": -cr, **({"base": lim} if memo else {}),
                                         "statute": f"relief.json: credit (foreign tax {wsum}, "
                                                    f"limit {lim}{how}{how14})", "by": "composer"})
                        comp += memo
                imp_ = getattr(n, "imp", None)
                if imp_ and "error" not in o and not off("eng4m"):
                    # ENG4 patch 1: the credit attached to dividends received is set against the company's tax
                    ic_, ir_ = imp_
                    left = max(0, _itax(o) + sum(int(t.get("due", 0)) for t in comp
                                                 if t.get("tax") == "foreign tax credit"))
                    use = min(ic_, left)
                    st_ = ir_.get("statute", "")
                    comp.append({"oecd": "1200", "tax": "imputation credit", "event": "dividends received",
                                 "bearer": "entity", "due": -use, "base": ic_, "statute": st_, "by": "composer"})
                    comp.append(_memo("imputationCreditExcess", ic_ - use, st_, event="dividends received"))
                    if ir_.get("companyExcess") == "loss" and ir_.get("rateBp"):
                        comp.append(_memo("lossFromExcessImputationCredits",
                                          (ic_ - use) * 10000 // int(ir_["rateBp"]), st_, event="dividends received"))
                if lines is not None:
                    lines.append(self.line(n, tag, rl["mode"] if rl else None,
                                           (rl["exempt"] if rl else range(len(n.foreign)))))
            elif n.zero is not None:
                rate, st, cur = n.zero
                co = n.spec.get("company") or {}
                prof = int(n.spec.get("peProfit", co.get("profit", 0))) + n.add.get("profit", 0) + sum(
                    fr["amount"] for fr in n.foreign)
                due = max(0, prof) * rate // 10000
                comp.append({"oecd": "1200", "tax": "corporate income tax (no model)", "event": "year",
                             "bearer": "entity", "due": due, "statute": st, "by": "composer"})
                e["treatment"] = f"{n.treat} (no_cit.json)"
            else:
                e["benefits"] = 0
            if getattr(n, "ilr_out", None):
                e["interestLimit"] = n.ilr_out
            if n.foreign:
                e["foreign"] = [{k: fr.get(k) for k in ("kind", "char", "amount", "src", "withheld", "reliefMethod", "foreignTaxDeducted",
                                                        "reliefStatute", "creditBy", "via", "pe", "whtWhy")
                                 if fr.get(k) is not None} for fr in n.foreign]
            if getattr(n, "inv_home", None):
                n.inv_fed = sum(int(t.get("due", 0)) for t in ts
                                if t.get("oecd") == "1200" and "federal" in str(t.get("tax", "")).lower())
            allc = ts + comp
            e["currency"] = cur
            e["tax"] = sum(int(t.get("due", 0)) for t in allc)
            e["byOecd"] = heads(allc)
            e["withheldOnPayments"] = sum(int(t.get("due", 0)) for t in allc if t.get("bearer") == "withheld")
            if comp:
                e["composer"] = comp
            e["net"] = e["tax"] - e.get("benefits", 0)
            e["taxUsd"] = to_usd(n.cc, e["tax"], cur)
            e["netUsd"] = to_usd(n.cc, e["net"], cur)
            ents.append(e)
            book(e, n.cc if n.zero is None else n.cc, cur)
        for n in self.nodes.values():     # IRC s. 901 (b) (1), s. 904: the s. 7874 (b) corporation's home-country tax
            hc = getattr(n, "inv_home", None)
            if not hc:
                continue
            e_us = next((x for x in ents if x["id"] == n.id), None)
            e_h = next((x for x in ents if x["id"] == f"{n.id}@{hc}"), None)
            if not e_us or not e_h or e_us.get("error") or e_h.get("error"):
                continue
            fed = int(getattr(n, "inv_fed", 0))
            ft = cv(int((e_h.get("byOecd") or {}).get("1200", 0)), hc, "US")
            cr = max(0, min(ft, fed))
            if cr:
                e_us.setdefault("composer", []).append(
                    {"oecd": "1200", "tax": "foreign tax credit", "event": "foreign income", "bearer": "entity",
                     "due": -cr, "statute": f"IRC s. 901 (b) (1), s. 904: income tax of {hc} (foreign tax {ft}, "
                                            f"US federal tax {fed})", "by": "composer"})
                e_us["tax"] -= cr
                e_us["net"] -= cr
                e_us["byOecd"]["1200"] = e_us["byOecd"].get("1200", 0) - cr
                e_us["taxUsd"] = to_usd("US", e_us["tax"], e_us.get("currency"))
                e_us["netUsd"] = to_usd("US", e_us["net"], e_us.get("currency"))
                if "US" in tot_by_cc:
                    tot_by_cc["US"]["tax"] -= cr
                    tot_by_cc["US"]["net"] -= cr
        for nid, j, lid, s in self.src_lines:   # source runs are taxes of the source country
            o = res.get(lid, {"error": "not run"})
            cur = o.get("currency") or (meta(s["cc"]) or {}).get("currency")
            ts = list(o.get("taxes", []) or []) if "error" not in o else []
            if s["kind"] == "vatRegistration":
                ts = [t for t in ts if t.get("oecd") in ("5111", "5112")]
            e = {"id": f"{nid}@{s['cc']}", "kind": "source:" + s["kind"], "country": s["cc"],
                 "treatment": "source", "currency": cur, "tax": sum(int(t.get("due", 0)) for t in ts),
                 "benefits": 0, "byOecd": heads(ts), "gradeC": gradec(o) if "error" not in o else []}
            if "error" in o:
                e["error"] = o["error"]
            if explain:
                e["taxes"] = [{k: t.get(k) for k in ("oecd", "tax", "event", "bearer", "base", "due", "statute")}
                              for t in ts if t.get("due")]
            if lines is not None:
                lines.append({"sourceRun": lid})
            e["net"] = e["tax"]
            e["taxUsd"] = e["netUsd"] = to_usd(s["cc"], e["tax"], cur)
            ents.append(e)
            book(e, s["cc"], cur)
        for k, cs in self.wcharges.items():
            if k.startswith("outside:"):
                cc = k.split(":", 1)[1]
                w = sum(c["due"] for c in cs)
                cur = (meta(cc) or {}).get("currency")
                e = {"id": k, "kind": "outside", "country": cc, "treatment": "withholding", "tax": w, "net": w,
                     "currency": cur, "byOecd": heads(cs), "composer": cs, "taxUsd": to_usd(cc, w, cur),
                     "netUsd": to_usd(cc, w, cur)}
                ents.append(e)
                book(e, cc, cur)
        ex = {}
        for x in self.sc.get("_extra", []):
            ex.setdefault((x["id"], x["country"], x["currency"]), []).append(x["charge"])
        for (eid, cc, cur), cs in ex.items():
            t = sum(int(c.get("due", 0)) for c in cs)
            e = {"id": eid, "kind": "rule", "country": cc, "treatment": "composer", "currency": cur, "tax": t,
                 "net": t, "byOecd": heads(cs), "composer": cs, "taxUsd": to_usd(cc, t, cur),
                 "netUsd": to_usd(cc, t, cur)}
            ents.append(e)
            book(e, cc, cur)
        for e in self.globe(res, notes):
            ents.append(e)
            book(e, e["country"], e["currency"])
        out = {"entities": ents, "byCountry": {}, "notes": notes}
        fl_ = [x for x in notes if isinstance(x, str) and "FLAG " in x]       # ENG6: see _eng6_prepass
        if fl_ and not off("eng6f"):
            out["flags"] = fl_
        tu = nu = bu = 0.0
        missing = []
        for cc, b in tot_by_cc.items():
            b["taxUsd"] = to_usd(cc, b["tax"], b["currency"])
            b["netUsd"] = to_usd(cc, b["net"], b["currency"])
            b["benefitsUsd"] = to_usd(cc, b["benefits"], b["currency"])
            if b["taxUsd"] is None:
                missing.append(cc)
            else:
                tu += b["taxUsd"]
                nu += b["netUsd"]
                bu += b["benefitsUsd"]
            out["byCountry"][cc] = b
        curs = {b["currency"] for b in tot_by_cc.values() if b["tax"] or b["benefits"]} or \
            {b["currency"] for b in tot_by_cc.values()}
        if len(curs) == 1:
            out["currency"] = curs.pop()
            out["tax"] = sum(b["tax"] for b in tot_by_cc.values())
            out["benefits"] = sum(b["benefits"] for b in tot_by_cc.values())
            out["net"] = sum(b["net"] for b in tot_by_cc.values())
        out["taxUsd"], out["benefitsUsd"], out["netUsd"] = round(tu, 2), round(bu, 2), round(nu, 2)
        if missing:
            out["usdMissing"] = missing
        out["errors"] = [f"{e['id']}: {e['error']}" for e in ents if e.get("error")] + ([self.err] if self.err else [])
        out["gradeC"] = sorted({f"{e['country']}:{h}" for e in ents for h in e.get("gradeC", [])})
        return out


def estate_validation(ys):
    """One estate cannot acquire a new allowance from another input record or year."""
    records = []
    for s in ys:
        if cc_norm(s.get("country", "")) not in ("UK", "PH"):
            continue
        hh = s.get("household") or {}
        containers = [s, hh, hh.get("household") or {}] + list(s.get("entities") or [])
        for obj in containers:
            records += [t for t in obj.get("transfers") or [] if t.get("kind") == "inheritance"]
        records += [f for f in s.get("flows") or [] if f.get("kind") == "inheritance"]
    if len(records) < 2:
        return
    ids = [r.get("estateId") for r in records]
    if any(not x for x in ids) or len(set(ids)) != len(ids):
        for s in ys:
            s["_estateValidationError"] = "multiple inheritance records require distinct estateId values; aggregate a single estate before composing"


def _scen_years(sc, year):
    if sc.get("years"):
        out = []
        for k, y in enumerate(sc["years"]):
            s = _dc(y)
            fs = ["country", "household", "entities", "flows", "treaties", "date", "residenceDate", "lawBefore",
                  "law", "group", "socialSecurity"]
            if not off("scenario"):     # every other scenario key (lawAsOf, ...) is inherited by each year too
                fs += [f for f in sc if f not in fs and f not in ("years", "id", "year")]
            for f in fs:
                if f not in s and f in sc:
                    s[f] = _dc(sc[f])
            s.setdefault("year", (sc.get("year") or year) + k)
            out.append(s)
        estate_validation(out)
        return out
    s = _dc(sc)
    s.setdefault("year", year)
    estate_validation([s])
    return [s]


# ---- ENG44: typed scenario facts (new optional field `typedFacts` on any record; table data/facts.json; switch
# eng44f). Each stated fact is checked against its type and, when a country of the scenario declares it in
# owners/<CC>/facts_schema.json, written on the record under its input key, which the registry pass-through then
# carries to the kernel line of that record. Anything else is dropped with a note. Without the field: old path.
_ENG44_SCHEMA = {}


def _eng44_reads(cc):
    if cc not in _ENG44_SCHEMA:
        r = set()
        try:
            with open(os.path.expanduser(f"global/owners/{cc}/facts_schema.json")) as f:
                r = {str(x) for x in (json.load(f).get("reads") or [])}
        except Exception:
            pass
        _ENG44_SCHEMA[cc] = r
    return _ENG44_SCHEMA[cc]


def _eng44_ok(spec, v):
    t = spec.get("type")
    if t == "flag":
        return isinstance(v, bool)
    if t in ("count", "bp"):
        return isinstance(v, int) and not isinstance(v, bool) and v >= 0 and (t == "count" or v <= 10000)
    if t == "date":
        return isinstance(v, str) and bool(re.fullmatch(r"\d{4}-\d{2}-\d{2}", v))
    if t == "enum":
        return isinstance(v, str) and (v in spec["values"] if spec.get("values")
                                       else bool(re.fullmatch(r"[a-z][A-Za-z0-9]{0,39}", v)))
    return False


def _eng44_has(x):
    if isinstance(x, dict):
        return isinstance(x.get("typedFacts"), dict) or any(_eng44_has(v) for v in x.values())
    return isinstance(x, list) and any(_eng44_has(v) for v in x)


def _eng44_facts(scenarios):
    """(scenarios with every `typedFacts` block resolved, notes per scenario) or (scenarios, None) on the old path"""
    if "eng44f" in {x.strip() for x in os.environ.get("COVER_PASS_OFF", "").split(",")} or \
            "all" in {x.strip() for x in os.environ.get("COVER_PASS_OFF", "").split(",")} or \
            not any(_eng44_has(s) for s in scenarios):
        return scenarios, None
    try:
        with open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "data", "facts.json")) as f:
            table = json.load(f).get("facts") or {}
    except Exception:
        table = {}
    out, notes = [], []
    for sc in scenarios:
        if not _eng44_has(sc):
            out.append(sc)
            notes.append([])
            continue
        sc = _dc(sc)
        ccs, blocks, ns = set(), [], []

        def walk(x):
            if isinstance(x, dict):
                for k in ("country", "cc", "residence", "payerCountry", "recipientCountry"):
                    if isinstance(x.get(k), str) and re.fullmatch(r"[A-Za-z]{2}", x[k]):
                        ccs.add(x[k].upper())
                if isinstance(x.get("typedFacts"), dict):
                    blocks.append(x)
                for k, v in x.items():
                    if k != "typedFacts":
                        walk(v)
            elif isinstance(x, list):
                for v in x:
                    walk(v)
        walk(sc)
        for rec in blocks:
            tf = rec.pop("typedFacts")
            for name, v in tf.items():
                spec = table.get(name)
                if not spec:
                    ns.append(f"ENG44: typedFacts.{name} is not a fact of data/facts.json: not passed")
                    continue
                if not _eng44_ok(spec, v):
                    ns.append(f"ENG44: typedFacts.{name} = {v!r} is not of type {spec.get('type')}: not passed")
                    continue
                readers = sorted(c for c in ccs if name in _eng44_reads(c))
                if not readers:
                    ns.append(f"ENG44: typedFacts.{name} stated but no model of this scenario ({', '.join(sorted(ccs))}) "
                              f"declares it in owners/<CC>/facts_schema.json: not passed")
                    continue
                rec.setdefault(spec["key"], v)
                for r in spec.get("records") or []:
                    ENG44_EXTRA.setdefault(r, {}).setdefault(spec["key"], {"type": spec["type"], "readers": set()})[
                        "readers"].update(readers)
        out.append(sc)
        notes.append(ns)
    return out, notes


def compose_all(scenarios, year=2026, jobs=4, explain=False, lines=False, treaties=True):
    """ENG44: resolve `typedFacts` first; scenarios without them go to the earlier compose_all unchanged"""
    sc44, notes44 = _eng44_facts(scenarios)
    if notes44 is None:
        return _compose_all44(scenarios, year, jobs, explain, lines, treaties)
    try:
        outs = _compose_all44(sc44, year, jobs, explain, lines, treaties)
    finally:
        ENG44_EXTRA.clear()
    for o, ns in zip(outs, notes44):
        if ns and isinstance(o, dict):
            o["notes"] = list(o.get("notes") or []) + ns
    return outs


def _compose_all44(scenarios, year=2026, jobs=4, explain=False, lines=False, treaties=True):
    """compose many scenarios; a scenario carrying `holdings`, `solve` or `accounts` (composer 2.3, ledger.py) is
    written out first; without them this is the earlier path unchanged"""
    if not any(isinstance(s, dict) and (s.get("holdings") is not None or s.get("solve") is not None
                                        or bool(s.get("accounts"))) for s in scenarios):
        return _compose_core(scenarios, year, jobs, explain, lines, treaties)
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import ledger
    return ledger.run(sys.modules[__name__], scenarios, year, jobs, explain, lines, treaties)


# ---- ENG42: an entity two states classify differently (entity field `viewedAs`: {"<CC>": "opaque"|"transparent"}).
# Each state computes its tax on its own view: the scenario is composed once per differing view ("world") and each
# state's lines are taken from its own world. Transparent in a state: the existing pass-through path runs there
# (income is the owners' in the year earned) and payments between the entity and its owners are removed from that
# state's world (disregarded). Opaque: the existing company path (distributions are dividends). Deductions for a
# payment BY the entity are read in its own state's world. A view is honoured only for a state that sees the
# entity (own, owner's, payer's) and has an `entity` row in data/classification.json; otherwise the whole field of
# that entity is refused with a note. Without the field, or with COVER_PASS_OFF eng42, the old path runs.
ENG42_VIEWS = ("opaque", "transparent")
ENG42_DEDUCTED = ("interest", "royalty", "services", "managementFee", "rent", "premium")


def _eng42_on(sc):
    return isinstance(sc, dict) and any(isinstance(e, dict) and isinstance(e.get("viewedAs"), dict) and e["viewedAs"]
                                        for e in (sc.get("entities") or []) if True)


def _eng42_worlds(D, T, sc, year):
    """[(state or None, scenario copy)], notes, views. The first world is the base: every entity on its own
    state's view."""
    import copy
    notes, views = [], {}
    ents = [e for e in (sc.get("entities") or []) if isinstance(e, dict)]
    byid = {e.get("id"): e for e in ents}
    home = cc_norm(sc.get("country") or "")
    try:
        date = law_date(sc, int(sc.get('year') or year), f"{int(sc.get('year') or year)}-12-31")
    except Exception:
        date = f"{year}-12-31"
    date = str(date)[:10]

    def cc_of(i):
        e = byid.get(i)
        return cc_norm(e.get("country") or home) if e is not None else home

    def erow(c):
        return (T.get(c) or {}).get("entity") or None
    hyb = {}
    for e in ents:
        v = e.get("viewedAs")
        if not isinstance(v, dict) or not v:
            continue
        eid, own, kind = e.get("id"), cc_norm(e.get("country") or home), e.get("kind")
        dflt = e.get("treatment") or treatment(D, own, kind)
        owners = [(o.get("of"), int(o.get("shareBp", 0))) for o in (e.get("owners") or []) if isinstance(o, dict)]
        seen = {own} | {cc_of(o) for o, _ in owners} | {cc_of(f.get("from")) for f in (sc.get("flows") or [])
                                                        if isinstance(f, dict) and f.get("to") == eid}
        vv, bad = {}, None
        if sc.get("years"):
            bad = "a scenario of several years is not supported"
        for k, view in v.items():
            c = cc_norm(k)
            row = erow(c)
            if bad:
                break
            if view not in ENG42_VIEWS:
                bad = f"{c}={view}: a view is opaque or transparent"
            elif row is None:
                bad = f"no entity row in classification.json for {c}"
            elif c not in seen:
                bad = f"{c} does not see the entity (not its state, an owner's or a payer's)"
            elif c == own and view != dflt and kind not in (row.get("election") or []):
                bad = (f"{c} treats its own {kind} as {(row.get('kinds') or {}).get(kind, dflt)} and the row states "
                       f"no election ({str(row.get('statute'))[:80]})")
            elif c != own and row.get("foreign") == "followsOther" and view != v.get(own, v.get(iso(own), dflt)):
                bad = f"{c} follows the entity's own state ({str(row.get('statute'))[:80]})"
            vv[c] = view
        if bad:
            notes.append(f"{eid}: viewedAs refused: {bad} (single treatment kept)")
            continue
        hyb[eid] = {"own": own, "kind": kind, "dflt": dflt, "v": vv, "owners": owners, "base": vv.get(own, dflt)}
        for c in vv:
            if c != own and not (erow(c) or {}).get("foreign"):
                notes.append(f"{eid}: {c}'s view of a foreign entity is the scenario's: the row states no test for it")
    states = sorted({c for h in hyb.values() for c, w in h["v"].items() if c != h["own"] and w != h["base"]})
    worlds = []
    for S in [None] + states:
        w = _dc(sc)
        w["id"] = f"{sc.get('id')}~{S or 'base'}"
        drop = set()
        wn = []
        for e in w.get("entities") or []:
            h = hyb.get(e.get("id")) if isinstance(e, dict) else None
            if isinstance(e, dict):
                e.pop("viewedAs", None)
            if h is None:
                continue
            eid, own = e["id"], h["own"]
            here = S or own
            view = h["v"].get(here, h["base"])
            orow = erow(own) or {}
            ah = orow.get("antiHybrid") or {}
            own_ids = {o for o, _ in h["owners"]}
            opq_bp = sum(bp for o, bp in h["owners"] if h["v"].get(cc_of(o)) == "opaque" and cc_of(o) != own)
            tr_owner = {o for o, _ in h["owners"] if h["v"].get(cc_of(o)) == "transparent" and cc_of(o) != own}
            if S is None and view == "transparent" and opq_bp >= 5000:
                # reverse hybrid: transparent at home, a company for owners holding half or more
                rh = ah.get("reverseHybrid")
                if rh and str(rh.get("from", "0000")) <= date:
                    view = "opaque"
                    wn.append(f"{eid}: reverse hybrid taxed as a resident company in {own} "
                              f"({str(rh.get('statute'))[:110]})")
                elif rh:
                    wn.append(f"{eid}: reverse-hybrid rule of {own} not in force on {date} (from {rh.get('from')})")
                else:
                    wn.append(f"{eid}: anti-hybrid rule not modelled: {own} (reverse hybrid)")
            if S is None and view != "transparent" and tr_owner:
                # hybrid entity: a company at home, looked through by an owner's state: its deductible payments to
                # that owner are disregarded there
                fl = [f for f in (w.get("flows") or []) if isinstance(f, dict) and f.get("from") == eid and
                      f.get("to") in tr_owner and f.get("kind") in ENG42_DEDUCTED and f.get("deductible") is None]
                if fl:
                    xr = xrule(D, "antihybrid", own, date)
                    dp = ah.get("disregardedPayment")
                    if ah.get("notModelled"):
                        wn.append(f"{eid}: anti-hybrid rule not modelled: {own} (disregarded payment)")
                    elif dp and str(dp.get("from", "0000")) <= date and xr and xr.get("deny"):
                        tot = sum(int(f.get("amount", 0)) for f in fl)
                        dual = max(0, int(((e.get("company") or {}).get("profit")) or 0))
                        if tot > dual:
                            for f in fl:
                                f["deductible"] = False
                            wn.append(f"{eid}: deduction denied in {own}: payment disregarded by the owner's state, "
                                      f"{tot} above dual-inclusion income {dual}; denied in full, partial denial not "
                                      f"modelled ({str(dp.get('statute'))[:100]})")
                        else:
                            wn.append(f"{eid}: deduction kept in {own}: disregarded payment {tot} within "
                                      f"dual-inclusion income {dual} ({str(dp.get('statute'))[:100]})")
                    elif dp:
                        wn.append(f"{eid}: disregarded-payment rule of {own} not in force on {date}")
                    else:
                        wn.append(f"{eid}: anti-hybrid rule not modelled: {own} (disregarded payment)")
            if here in h["v"] and view == "transparent":
                drop |= {id(f) for f in (w.get("flows") or []) if isinstance(f, dict) and (
                    f.get("from") == eid and f.get("to") in own_ids or
                    f.get("to") == eid and f.get("from") in own_ids)}
            if view != h["dflt"]:
                e["treatment"] = view
            views.setdefault(here, {})[eid] = view
        if drop:
            w["flows"] = [f for f in w["flows"] if id(f) not in drop]
            wn.append(f"{len(drop)} payment(s) between a transparent entity and its owners disregarded in {S or 'the entity state'}")
        notes += [f"[{S or 'base'}] {x}" for x in wn]
        for c in ([S] if S else sorted({h["own"] for h in hyb.values()})):
            if ((T.get(c) or {}).get("entity") or {}).get("antiHybrid", {}).get("notModelled"):
                notes.append(f"anti-hybrid rule not modelled: {c}")
        worlds.append((S, w))
    if not hyb:
        worlds = worlds[:1]
    return worlds, notes, views


def _eng42_merge(sc, worlds, outs, notes, views):
    import copy
    res = _dc(outs[0])
    res["id"] = sc.get("id")
    bn = list(res.get("notes") or [])
    for (S, _), o in zip(worlds[1:], outs[1:]):
        bc = o.get("byCountry") or {}
        if S in bc:
            res.setdefault("byCountry", {})[S] = _dc(bc[S])
        else:
            (res.get("byCountry") or {}).pop(S, None)
        res["entities"] = [x for x in (res.get("entities") or []) if x.get("country") != S] + \
            [_dc(x) for x in (o.get("entities") or []) if x.get("country") == S]
        bn += [f"[{S}] {x}" for x in (o.get("notes") or []) if x not in (outs[0].get("notes") or [])]
        res["errors"] = list(res.get("errors") or []) + [x for x in (o.get("errors") or []) if x not in (res.get("errors") or [])]
        res["gradeC"] = sorted(set(res.get("gradeC") or []) | set(o.get("gradeC") or []))
    if len(worlds) > 1:
        B = res.get("byCountry") or {}
        for k in ("taxUsd", "benefitsUsd", "netUsd"):
            res[k] = round(sum(b.get(k) or 0 for b in B.values()), 2)
        curs = {b.get("currency") for b in B.values() if b.get("tax") or b.get("benefits")} or \
            {b.get("currency") for b in B.values()}
        for k in ("tax", "benefits", "net", "currency"):
            res.pop(k, None)
        if len(curs) == 1:
            res["currency"] = curs.pop()
            for k in ("tax", "benefits", "net"):
                res[k] = sum(b.get(k) or 0 for b in B.values())
    res["notes"] = bn + [f"ENG42: {x}" for x in notes]
    res["views"] = views
    res["worlds"] = [S or "base" for S, _ in worlds]
    return res


def _compose_core(scenarios, year=2026, jobs=4, explain=False, lines=False, treaties=True):
    """ENG42: scenarios with an entity `viewedAs` are composed once per state view; all others take the old path"""
    global _MM
    prev, _MM = _MM, {}
    try:
        return _compose_core_inner(scenarios, year, jobs, explain, lines, treaties)
    finally:
        _MM = prev


def _compose_core_inner(scenarios, year=2026, jobs=4, explain=False, lines=False, treaties=True):
    """ENG48: the body of _compose_core, with _MM already set"""
    if "eng42" in {x.strip() for x in os.environ.get("COVER_PASS_OFF", "").split(",")} or \
            not any(_eng42_on(s) for s in scenarios):
        return _compose_core0(scenarios, year, jobs, explain, lines, treaties)
    plain = [s for s in scenarios if not _eng42_on(s)]
    po = iter(_compose_core0(plain, year, jobs, explain, lines, treaties) if plain else [])
    D, T = data(), _eng41_table()
    plans, batch = [], []
    for s in scenarios:
        if _eng42_on(s):
            w, n, v = _eng42_worlds(D, T, s, year)
            plans.append((s, w, n, v, len(batch)))
            batch += [x for _, x in w]
        else:
            plans.append(None)
    bo = _compose_core0(batch, year, jobs, explain, lines, treaties)
    return [next(po) if pl is None else _eng42_merge(pl[0], pl[1], bo[pl[4]:pl[4] + len(pl[1])], pl[2], pl[3])
            for pl in plans]


def _compose_core0(scenarios, year=2026, jobs=4, explain=False, lines=False, treaties=True):
    """compose many scenarios; each exe runs once per phase over every line of every scenario"""
    global REG, PASS_OFF
    PASS_OFF = {x.strip() for x in os.environ.get("COVER_PASS_OFF", "").split(",") if x.strip()}
    REG = _reg_cached(f"{COVER}/registry/inputs.jsonl")
    D = data()
    plans = []
    for k, sc in enumerate(scenarios):
        sid = str(sc.get("id", f"s{k}"))
        ys = _scen_years(sc, year)
        plans.append((sc, [Plan(D, s, int(s["year"]), f"{sid}#{j}", treaties) for j, s in enumerate(ys)]))
    allp = [p for _, ps in plans for p in ps]

    def batch(pairs):
        b = {}
        for exe, l in pairs:
            b.setdefault(exe, []).append(l)
        return b
    res = run_batches(batch([x for p in allp for x in p.phase1()]), jobs)
    for p in allp:
        p.withholding(res)
    res.update(run_batches(batch([x for p in allp for x in p.phase2(res)]), jobs))
    outs = []
    for sc, ps in plans:
        per = []
        for p in ps:
            L = [] if lines else None
            r = p.result(res, explain, L)
            r["year"] = p.Y
            if lines:
                r["lines"] = L
            per.append(r)
        o = {"id": sc.get("id"), "country": sc.get("country"), "schema": "cover/2", "composer": VERSION}
        if len(per) == 1:
            o.update(per[0])
        else:
            o["year"] = [r["year"] for r in per]
            o["years"] = per
            for k in ("taxUsd", "benefitsUsd", "netUsd"):
                o[k] = round(sum(r[k] for r in per), 2)
            if all("tax" in r for r in per) and len({r.get("currency") for r in per}) == 1:
                o["currency"] = per[0]["currency"]
                for k in ("tax", "benefits", "net"):
                    o[k] = sum(r[k] for r in per)
            o["errors"] = [e for r in per for e in r["errors"]]
            o["gradeC"] = sorted({g for r in per for g in r["gradeC"]})
            if any(r.get("flags") for r in per):
                o["flags"] = [x for r in per for x in r.get("flags", [])]
        outs.append(o)
    return outs


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--year", type=int, default=2026, help="year of scenarios that give none (default 2026)")
    ap.add_argument("--jobs", type=int, default=4, help="exes run at once (at most 4 on the build server)")
    ap.add_argument("--explain", action="store_true", help="list each entity's charges and unsupported notes")
    ap.add_argument("--lines", action="store_true", help="include the kernel lines that were run")
    ap.add_argument("--no-treaties", action="store_true", help="domestic withholding only (no treaty caps)")
    ap.add_argument("--version", action="store_true")
    a = ap.parse_args(argv)
    if a.version:
        print(json.dumps({"composer": VERSION}))
        return 0
    scen = [json.loads(l) for l in sys.stdin if l.strip()]
    for o in compose_all(scen, a.year, min(4, a.jobs), a.explain, a.lines, not a.no_treaties):
        print(json.dumps(o, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
