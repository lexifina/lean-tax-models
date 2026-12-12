#!/usr/bin/env python3
"""cover composer helper (composer 2.3): holdings carried through the years, accounts, and one amount solved for a
target. Used by compose.compose_all only for scenarios that carry `holdings`, `solve` or `accounts`; every other
scenario takes the earlier path unchanged.

holdings  {"schema": "holdings/1", "assets": [...], "debts": [...], "cash": {...}, "terminal": "hold"|"sell"} with
          `events` in each element of `years`: the composer keeps each asset's owner, basis, value and acquisition date
          and each debt's principal from year to year and writes the flows of each year from them (sales with the basis
          carried, gifts and inheritances with the successor's basis by the rule of data/xrules.json `successorBasis`,
          interest on the debts). Nothing here computes a tax: the lines do.
accounts  true: what each entity paid and received in flows, its tax, and the employer-borne charges.
solve     {"vary": <path>, "measure": <entity>.<measure>, "target": <number>|{"scenario": <id>}, "lo", "hi"}: the
          integer at `vary` for which the measure equals the target (bisection; the measure must not fall as it grows).
"""
import copy
import re

SCHEMA = "holdings/1"
ASSET_STRUCT = {"id", "owner", "cost", "value", "acquired", "growthBp", "valueByYear", "lossBasis"}
REMUN = {"salary", "bonus", "commission", "pensionContribution"}
NEW_KEYS = ("holdings", "solve", "accounts")
IMMOVABLE = ("realEstate", "land", "home")     # F3: kinds a state taxes because they lie in it


class LedgerError(ValueError):
    pass


def wanted(sc):
    return isinstance(sc, dict) and (sc.get("holdings") is not None or sc.get("solve") is not None
                                     or bool(sc.get("accounts")))


def _date_ok(s):
    return isinstance(s, str) and re.fullmatch(r"\d{4}-\d{2}-\d{2}", s) is not None


def _months(a, b):
    ya, ma, da = (int(x) for x in a.split("-"))
    yb, mb, db = (int(x) for x in b.split("-"))
    return max(0, (yb - ya) * 12 + (mb - ma) - (1 if db < da else 0))


def _int(x, what, lo=0):
    if isinstance(x, bool) or not isinstance(x, int):
        raise LedgerError(f"{what}: a whole amount is required")
    if lo is not None and x < lo:
        raise LedgerError(f"{what}: below {lo}")
    return x


def _part(total, bp):
    return total * bp // 10000


class State:
    """assets (lots), debts and cash of one scenario, carried from year to year"""

    def __init__(self, C, D, sc, year):
        self.C, self.D, self.sc = C, D, sc
        H = sc["holdings"]
        if not isinstance(H, dict) or H.get("schema", SCHEMA) != SCHEMA:
            raise LedgerError(f"holdings: an object of schema {SCHEMA} is required")
        self.terminal = H.get("terminal", "hold")
        if self.terminal not in ("hold", "sell"):
            raise LedgerError("holdings.terminal: hold or sell")
        self.lots, self.debts, self.cash = [], {}, {}
        seen = set()
        for a in H.get("assets") or []:
            i = a.get("id")
            if not isinstance(i, str) or not i or i in seen:
                raise LedgerError(f"holdings.assets: ids must be distinct strings ({i!r})")
            seen.add(i)
            if not _date_ok(a.get("acquired")):
                raise LedgerError(f"asset {i}: acquired (a date) is required")
            lot = {"id": i, "owner": a.get("owner"), "kind": a.get("kind", "other"),
                   "basis": _int(a.get("cost"), f"asset {i} cost"), "value": _int(a.get("value"), f"asset {i} value"),
                   "lossBasis": None if a.get("lossBasis") is None else _int(a["lossBasis"], f"asset {i} lossBasis"),
                   "acquired": a["acquired"], "longTerm": False, "growthBp": int(a.get("growthBp", 0)),
                   "valueByYear": {str(k): _int(v, f"asset {i} valueByYear") for k, v in
                                   (a.get("valueByYear") or {}).items()},
                   "attrs": {k: copy.deepcopy(v) for k, v in a.items() if k not in ASSET_STRUCT and k != "kind"}}
            if not isinstance(lot["owner"], str):
                raise LedgerError(f"asset {i}: owner is required")
            self.lots.append(lot)
        for d in H.get("debts") or []:
            i = d.get("id")
            if not isinstance(i, str) or not i or i in self.debts:
                raise LedgerError(f"holdings.debts: ids must be distinct strings ({i!r})")
            if not isinstance(d.get("borrower"), str):
                raise LedgerError(f"debt {i}: borrower is required")
            self.debts[i] = {"id": i, "borrower": d["borrower"], "lender": d.get("lender", "outside"),
                             "principal": _int(d.get("principal", 0), f"debt {i} principal"),
                             "rateBp": _int(d.get("rateBp", 0), f"debt {i} rateBp"),
                             **({"securedOn": d["securedOn"]} if d.get("securedOn") else {})}
        for k, v in (H.get("cash") or {}).items():
            self.cash[k] = _int(v, f"cash {k}", None)
        self.unread = set()
        self.unread_exit, self.exits, self.caveats = set(), [], set()     # F3: changes of residence
        self.n = {"appreciation": 0, "spent": 0, "interestPaidOutside": 0, "transferredOutside": 0,
                  "priceOverValue": 0}

    # ---- who is who
    def refs(self, ysc):
        hh = ysc.get("household") if "household" in ysc else self.sc.get("household")
        ents = ysc.get("entities") if "entities" in ysc else self.sc.get("entities")
        out = {}
        cc0 = ysc.get("country") or self.sc.get("country")
        if hh:
            inner = hh.get("household") if isinstance(hh.get("household"), dict) else hh
            for p, a in enumerate(inner.get("adults") or [{}]):
                out[f"adult{p + 1}"] = self.C.cc_norm(a.get("residence") or cc0)
            out["household"] = out.get("adult1")
        for e in ents or []:
            out[str(e.get("id"))] = self.C.cc_norm(e.get("country") or cc0)
        return out

    def rule(self, cc, event, relation, date):
        r = self.C.xrule(self.D, "successorBasis", cc, date)
        e = (r or {}).get(event)
        if e and e.get("readAgainstText", (r or {}).get("readAgainstText")) is not True:
            self.unread.add(cc)
        if not e:
            raise LedgerError(f"{cc}: no successor rule tabled for a {event} on {date} "
                              f"(data/xrules.json successorBasis)")
        o = (e.get("relations") or {}).get(relation)
        return {**{k: v for k, v in e.items() if k != "relations"}, **(o or {})}

    # ---- F3: a change of residence between two years (data/xrules.json exitOnMove)
    def _local(self, lot, cc):
        loc = {self.C.cc_norm(k): int(v) for k, v in (lot["attrs"].get("localValueBp") or {}).items()}
        if loc:
            return loc.get(cc, 0) >= 5000
        return self.C.cc_norm(lot["attrs"].get("situs") or cc) == cc

    def _abroad(self, rd, refs, donor, to, lot, date):
        """F4: a gift to a person resident in another state is a disposal at market value for the donor where the
        donor's state says so (exitOnMove departure.onTransferAbroad: DE AStG s. 6 (1) Satz 1 Nr. 2, AT EStG s. 27
        (6) Z 1), under the conditions of its departure rule"""
        a, b = refs.get(donor), refs.get(to)
        if not a or not b or a == b or rd.get("transferorDisposal") == "marketValue":
            return rd
        r = self.C.xrule(self.D, "exitOnMove", a, date) or {}
        dep = r.get("departure") or {}
        if not dep.get("onTransferAbroad"):
            return rd
        mine = [x for x in self.lots if x["owner"] == donor]
        if dep.get("onTransferAbroadAnyOf"):       # the transfer has its own threshold (NO: NOK 100,000 of net gain)
            dep = dict(dep, anyOf=dep["onTransferAbroadAnyOf"])
        if not self._charged(dep, lot, mine, a, self.sc.get("country")):
            return rd
        if r.get("readAgainstText") is not True:
            self.unread_exit.add(a)
        return dict(rd, transferorDisposal="marketValue", statute=dep["onTransferAbroad"])

    def _charged(self, dep, lot, mine, cc, cur):
        """is this lot deemed disposed of when its owner leaves cc (the departure rule's own conditions)"""
        if dep.get("deemedDisposal") != "marketValue":
            return False
        kinds = dep.get("kinds")
        if kinds and lot["kind"] not in kinds:
            return False
        if dep.get("exceptLocalImmovable", True) and lot["kind"] in IMMOVABLE and self._local(lot, cc):
            return False
        if dep.get("exceptLocal") and self._local(lot, cc):
            return False      # ENG14 (eng14l): assets of the state left are excepted, whatever their kind
        if dep.get("acquiredFrom") and lot["acquired"] < dep["acquiredFrom"]:
            return False
        conds = dep.get("anyOf")
        if not conds:
            return True
        scope = [x for x in mine if not kinds or x["kind"] in kinds]
        cv = (lambda x: self.C.cv(x, cur, cc)) if cur else (lambda x: x)
        tot, gain = cv(sum(x["value"] for x in scope)), cv(sum(max(0, x["value"] - x["basis"]) for x in scope))
        for c in conds:
            if int(lot["attrs"].get("stakeBp", 0)) < int(c.get("minStakeBp", 0)):
                continue
            if tot < int(c.get("minValueTotal", 0)) or gain < int(c.get("minGainTotal", 0)):
                continue
            if cv(lot["value"]) < int(c.get("minValue", 0)):
                continue
            return True
        return False

    def moves(self, pysc, Yp, refs0, refs1):
        """adults whose country of residence differs between the year just written (pysc, year Yp) and the next: the
        departure state's deemed disposal on 31 December of Yp (a flow on the last resident line) and the arrival
        state's basis; a country without a tabled rule refuses the move"""
        C, cur, date = self.C, self.sc.get("country"), f"{Yp}-12-31"
        for who in sorted(refs0):
            a, b = refs0[who], refs1.get(who)
            if not re.fullmatch(r"adult\d+", who) or b is None or a == b:
                continue
            ra, rb = C.xrule(self.D, "exitOnMove", a, date), C.xrule(self.D, "exitOnMove", b, date)
            if not ra or not ra.get("departure"):
                raise LedgerError(f"{a}: no departure rule tabled for a change of residence on {date} "
                                  f"(data/xrules.json exitOnMove)")
            if not rb or not rb.get("arrival"):
                raise LedgerError(f"{b}: no arrival rule tabled for a change of residence on {date} "
                                  f"(data/xrules.json exitOnMove)")
            dep, arr = ra["departure"], rb["arrival"]
            for cc, r in ((a, ra), (b, rb)):
                if r.get("readAgainstText") is not True:
                    self.unread_exit.add(cc)
            mine = [lot for lot in self.lots if lot["owner"] == who]
            hit = [lot for lot in mine if self._charged(dep, lot, mine, a, cur)]
            excl = int(dep.get("exclusionGain", 0))
            if excl and cur:
                excl = C.cv(excl, a, cur)
            gains = sum(max(0, lot["value"] - lot["basis"]) for lot in hit)
            ev = {"who": who, "from": a, "to": b, "date": date, "departure": dep.get("statute"),
                  "arrival": arr.get("statute"), "deemed": [], "steppedUp": [], "trailing": []}
            for lot in hit:
                basis = self.basis_for(lot, 10000, lot["value"])
                g = max(0, lot["value"] - basis)
                if excl and gains > 0:      # an amount of gain left out (shared over the lots by their gains)
                    basis += g * min(excl, gains) // gains
                asset = dict(self.asset_of(lot, date), deemedOnEmigration=True)
                f = {"from": "outside", "to": who, "kind": "sale", "amount": lot["value"], "basis": basis,
                     "date": date, "asset": asset, "assetId": lot["id"], "deemed": "exit"}
                if cur:
                    f["currencyOf"] = cur
                pysc.setdefault("flows", []).append(f)
                ev["deemed"].append({"asset": lot["id"], "value": lot["value"], "basis": basis})
            tr = dep.get("trailing")
            for lot in mine:
                charged = lot in hit
                if tr and not charged and (not tr.get("kinds") or lot["kind"] in tr["kinds"]):
                    lot["attrs"]["formerResidenceTax"] = a
                    lot["attrs"]["formerResidenceUntil"] = Yp + int(tr.get("years", 0))
                    ev["trailing"].append(lot["id"])
                how = arr.get("basis", "carryover")
                if arr.get("kinds") and lot["kind"] not in arr["kinds"]:
                    how = "carryover"
                if int(lot["attrs"].get("stakeBp", 0)) < int(arr.get("minStakeBp", 0)):
                    how = "carryover"
                if arr.get("exceptLocalImmovable", True) and lot["kind"] in IMMOVABLE and self._local(lot, b):
                    how = "carryover"
                if arr.get("exceptLocal") and self._local(lot, b):
                    how = "carryover"      # ENG14 (eng14l): assets of the state entered keep their cost
                if how == "marketValue" or (how == "marketValueIfExitTaxed" and charged):
                    lot["basis"], lot["lossBasis"] = lot["value"], None
                    if arr.get("holdingPeriod", "restart") == "restart":
                        lot["acquired"], lot["longTerm"] = date, False
                    ev["steppedUp"].append(lot["id"])
            self.exits.append(ev)

    def nexus(self, cc, date):
        r = self.C.xrule(self.D, "inheritanceNexus", cc, date)
        if not r:
            raise LedgerError(f"{cc}: no inheritance nexus tabled for a death on {date} with the heir in another "
                              f"country (data/xrules.json inheritanceNexus)")
        return r

    def lot(self, i):
        for lot in self.lots:
            if lot["id"] == i:
                return lot
        raise LedgerError(f"asset {i!r}: not held")

    def add_cash(self, who, x):
        if who == "household":
            who = "adult1"
        self.cash[who] = self.cash.get(who, 0) + x

    def net_worth(self):
        return (sum(lot["value"] for lot in self.lots) + sum(self.cash.values())
                - sum(d["principal"] for d in self.debts.values() if d["lender"] not in self.cash_holders))

    def snapshot(self):
        return {"assets": [{"id": lot["id"], "owner": lot["owner"], "kind": lot["kind"], "value": lot["value"],
                            "basis": lot["basis"], "acquired": lot["acquired"],
                            **({"lossBasis": lot["lossBasis"]} if lot["lossBasis"] is not None else {})}
                           for lot in self.lots],
                "debts": [dict(d) for d in self.debts.values()],
                "cash": dict(sorted(self.cash.items()))}

    # ---- the records the lines read
    def asset_of(self, lot, date):
        a = {"kind": lot["kind"], **copy.deepcopy(lot["attrs"])}
        m = _months(lot["acquired"], date)
        if lot["longTerm"]:
            a["heldMonths"] = max(13, m)
        else:
            a["acquired"] = lot["acquired"]
            a["heldMonths"] = m
        return a

    @staticmethod
    def basis_for(lot, part, price):
        b = _part(lot["basis"], part)
        if lot["lossBasis"] is None or price >= b:
            return b
        return max(_part(lot["lossBasis"], part), price)

    def take(self, lot, part):
        """remove `part` of a lot; returns (value, basis, lossBasis) taken"""
        v, b = _part(lot["value"], part), _part(lot["basis"], part)
        lb = None if lot["lossBasis"] is None else _part(lot["lossBasis"], part)
        if lot.get("altBasis") is not None:
            lot["altBasis"] -= _part(lot["altBasis"], part)
        lot["value"] -= v
        lot["basis"] -= b
        if lb is not None:
            lot["lossBasis"] -= lb
        if part >= 10000:
            self.lots.remove(lot)
        return v, b, lb

    def received_lot(self, lot, new_id, to, v, b, lb, rule, date):
        """the lot a successor holds, by the rule of the successor's country"""
        if rule["recipientBasis"] == "marketValue":
            nb, nlb = v, None
        elif rule["recipientBasis"] == "carryover":
            nb = b
            nlb = min(b, v) if rule.get("lossBasis") == "lowerOfCostOrValue" else lb
            if nlb is not None and nlb >= nb:
                nlb = None
        else:
            raise LedgerError(f"successor rule: recipientBasis {rule['recipientBasis']!r}")
        hp = rule.get("holdingPeriod", "tacked" if rule["recipientBasis"] == "carryover" else "restart")
        alt = {"altBasis": None, "altUntil": None, "altAcquired": None}
        n = int(rule.get("carryoverIfSoldWithinMonths", 0))
        if n and rule["recipientBasis"] == "marketValue":      # F3: sold within n months: the transferor's basis
            y0, m0, d0 = (int(x) for x in date.split("-"))
            m1 = m0 - 1 + n
            alt = {"altBasis": b, "altUntil": f"{y0 + m1 // 12:04d}-{m1 % 12 + 1:02d}-{d0:02d}",
                   "altAcquired": lot["acquired"]}
        self.lots.append({**lot, **alt, "id": new_id, "owner": to, "value": v, "basis": nb, "lossBasis": nlb,
                          "acquired": lot["acquired"] if hp in ("tacked", "longTerm") else date,
                          "longTerm": hp == "longTerm" or (lot["longTerm"] and hp == "tacked"),
                          "attrs": copy.deepcopy(lot["attrs"]), "valueByYear": {},
                          "growthBp": lot["growthBp"]})

    def new_id(self, base):
        ids = {lot["id"] for lot in self.lots}
        k, i = 1, base
        while i in ids:
            k += 1
            i = f"{base}.{k}"
        return i

    # ---- one year
    def year(self, k, y, Y):
        C, cur = self.C, self.sc.get("country")
        ysc = {a: copy.deepcopy(b) for a, b in y.items() if a != "events"}
        ysc["year"] = Y
        flows = copy.deepcopy(y["flows"] if "flows" in y else (self.sc.get("flows") or []))
        refs = self.refs(ysc)
        self.cash_holders = set(refs)

        def inside(r):
            return r in refs

        def flow(**kw):
            f = {a: b for a, b in kw.items() if b is not None}
            if cur:
                f.setdefault("currencyOf", cur)
            flows.append(f)

        for lot in self.lots:
            if not inside(lot["owner"]):
                raise LedgerError(f"asset {lot['id']}: owner {lot['owner']!r} is not in year {Y}")
            nv = lot["valueByYear"].get(str(Y))
            if nv is None and k > 0:
                nv = lot["value"] * (10000 + lot["growthBp"]) // 10000
            if nv is not None:
                self.n["appreciation"] += nv - lot["value"]
                lot["value"] = nv
        for d in self.debts.values():
            if d["principal"] > 0 and d["rateBp"] > 0:
                amt = d["principal"] * d["rateBp"] // 10000
                flow(**{"from": d["borrower"], "to": d["lender"], "kind": "interest", "amount": amt, "debt": d["id"]})
                self.add_cash(d["borrower"], -amt)
                if inside(d["lender"]):
                    self.add_cash(d["lender"], amt)
                else:
                    self.n["interestPaidOutside"] += amt
        events = list(y.get("events") or [])
        last = k == len(self.sc.get("years") or [{}]) - 1
        prev = f"{Y}-01-01"
        i, closed = 0, False
        while True:
            if i >= len(events):
                if last and self.terminal == "sell" and not closed:
                    closed = True
                    events += [{"kind": "sell", "asset": lot["id"], "date": f"{Y}-12-31"} for lot in self.lots]
                    events.append({"kind": "_settle", "date": f"{Y}-12-31"})
                    continue
                break
            e = events[i]
            i += 1
            kind = e.get("kind")
            date = e.get("date") or max(prev, f"{Y}-07-01")
            if not _date_ok(date) or not date.startswith(str(Y)) or date < prev:
                raise LedgerError(f"event {kind} {date}: dates lie in year {Y} and do not go back")
            prev = date
            part = _int(e.get("partBp", 10000), "partBp", 1)
            if part > 10000:
                raise LedgerError("partBp: at most 10000")
            if kind == "sell":
                lot = self.lot(e.get("asset"))
                owner, buyer = lot["owner"], e.get("to", "outside")
                price = _int(e.get("price", _part(lot["value"], part)), "price")
                a = self.asset_of(lot, date)
                if a.get("formerResidenceTax") and (Y > int(a.get("formerResidenceUntil", 0)) or
                                                    refs.get(owner) == a["formerResidenceTax"]):
                    a.pop("formerResidenceTax")
                a.pop("formerResidenceUntil", None)
                basis = self.basis_for(lot, part, price)
                if lot.get("altBasis") is not None and date < lot["altUntil"]:     # F3: resale soon after a gift
                    lot0 = dict(lot, basis=lot["altBasis"], acquired=lot["altAcquired"], lossBasis=None)
                    a = {**a, **{k_: v_ for k_, v_ in self.asset_of(lot0, date).items() if k_ in ("acquired", "heldMonths")}}
                    basis = self.basis_for(lot0, part, price)
                v, b, lb = self.take(lot, part)
                flow(**{"from": buyer, "to": owner, "kind": "sale", "amount": price, "basis": basis, "date": date,
                        "asset": a, "assetId": lot["id"]})
                self.add_cash(owner, price)
                if inside(buyer):
                    self.add_cash(buyer, -price)
                    self.lots.append({**lot, "id": self.new_id(lot["id"]), "owner": buyer, "value": v, "basis": price,
                                      "lossBasis": None, "altBasis": None, "acquired": date, "longTerm": False, "valueByYear": {},
                                      "attrs": copy.deepcopy(lot["attrs"])})
                else:
                    self.n["priceOverValue"] += price - v
            elif kind in ("borrow", "repay"):
                d = self.debts.get(e.get("debt"))
                if d is None:
                    raise LedgerError(f"debt {e.get('debt')!r}: not in holdings.debts")
                amt = _int(e.get("amount"), f"{kind} amount")
                if kind == "repay" and amt > d["principal"]:
                    raise LedgerError(f"debt {d['id']}: repayment {amt} above the principal {d['principal']}")
                sign = 1 if kind == "borrow" else -1
                d["principal"] += sign * amt
                self.add_cash(d["borrower"], sign * amt)
                if inside(d["lender"]):
                    self.add_cash(d["lender"], -sign * amt)
                a, b = (d["lender"], d["borrower"]) if kind == "borrow" else (d["borrower"], d["lender"])
                flow(**{"from": a, "to": b, "kind": "loan" if kind == "borrow" else "loanRepayment", "amount": amt,
                        "date": date, "debt": d["id"]})
            elif kind == "_settle":
                for d in self.debts.values():
                    if d["principal"]:
                        amt = d["principal"]
                        d["principal"] = 0
                        self.add_cash(d["borrower"], -amt)
                        if inside(d["lender"]):
                            self.add_cash(d["lender"], amt)
                        flow(**{"from": d["borrower"], "to": d["lender"], "kind": "loanRepayment", "amount": amt,
                                "date": date, "debt": d["id"]})
            elif kind == "spend":
                amt = _int(e.get("amount"), "spend amount")
                self.add_cash(e.get("who", "adult1"), -amt)
                self.n["spent"] += amt
            elif kind == "give":
                lot = self.lot(e.get("asset"))
                donor, to, rel = lot["owner"], e.get("to", "outside"), e.get("relation", "unrelated")
                rd = self.rule(refs[donor], "gift", rel, date)
                rd = self._abroad(rd, refs, donor, to, lot, date)
                a = self.asset_of(lot, date)
                value = _part(lot["value"], part)
                if rd["transferorDisposal"] == "marketValue":
                    db = self.basis_for(lot, part, value)
                    if rd.get("lossRecognised") is False:
                        db = min(db, value)
                    flow(**{"from": "outside", "to": donor, "kind": "sale", "amount": value,
                            "basis": db, "date": date, "asset": a,
                            "assetId": lot["id"], "deemed": "gift"})
                v, b, lb = self.take(lot, part)
                flow(**{"from": donor, "to": to, "kind": "gift", "amount": v, "relation": rel, "date": date,
                        "asset": a, "assetId": lot["id"]})
                if inside(to):
                    self.received_lot(lot, self.new_id(lot["id"]), to, v, b, lb,
                                      self.rule(refs[to], "gift", rel, date), date)
                else:
                    self.n["transferredOutside"] += v
            elif kind == "donate":
                lot = self.lot(e.get("asset"))
                donor = lot["owner"]
                readers = (C.REG.rec.get("disposals[]", {}).get("donatedToCharity", {}) or {}).get("read_by", set())
                a = self.asset_of(lot, date)
                value = _part(lot["value"], part)
                if refs[donor] not in readers:
                    dk = C.xrule(self.D, "donationInKind", refs[donor], date)     # F3
                    if not dk:
                        raise LedgerError(f"{refs[donor]}: the model reads no disposals[].donatedToCharity and no "
                                          f"rule is tabled (data/xrules.json donationInKind)")
                    if dk.get("readAgainstText") is not True:
                        self.unread.add(refs[donor])
                    if dk.get("gain") == "marketValue":
                        flow(**{"from": "outside", "to": donor, "kind": "sale", "amount": value,
                                "basis": self.basis_for(lot, part, value), "date": date, "asset": a,
                                "assetId": lot["id"], "deemed": "donation"})
                    ded = {"marketValue": value, "cost": _part(lot["basis"], part)}.get(dk.get("deduction"), 0)
                    ded = ded * int(dk.get("deductionBp", 10000)) // 10000
                    if ded:
                        hh0 = ysc.get("household") if "household" in ysc else copy.deepcopy(self.sc.get("household"))
                        inner0 = hh0.get("household") if isinstance(hh0.get("household"), dict) else hh0
                        inner0["charitable"] = int(inner0.get("charitable", 0)) + ded
                        ysc["household"] = hh0
                else:
                    flow(**{"from": "outside", "to": donor, "kind": "sale", "amount": value,
                            "basis": self.basis_for(lot, part, value), "date": date, "asset": a,
                            "assetId": lot["id"], "deemed": "donation", "donatedToCharity": True})
                v, b, lb = self.take(lot, part)
                self.n["transferredOutside"] += v
            elif kind == "bequeath":
                dec = e.get("from", "adult1")
                heirs = e.get("heirs") or []
                if not heirs or sum(int(h.get("shareBp", 0)) for h in heirs) != 10000:
                    raise LedgerError("bequeath: heirs with shareBp summing to 10000 are required")
                rd = self.rule(refs.get(dec) or "", "death", "any", date)
                mine = [lot for lot in self.lots if lot["owner"] == dec]
                debts = [d for d in self.debts.values() if d["borrower"] == dec and d["principal"] > 0]
                cash = self.cash.pop(dec, 0)
                estate = sum(lot["value"] for lot in mine) + cash - sum(d["principal"] for d in debts)
                xo_ = (self.C.xrule(self.D, "exitOnMove", refs.get(dec) or "", date) or {})
                dp_ = xo_.get("departure") or {}
                if rd["transferorDisposal"] != "marketValue" and dp_.get("onDeathAbroad") and any(
                        refs.get(h.get("to") or h.get("who") or h.get("heir")) not in (None, refs.get(dec)) for h in heirs):
                    # F4: property passing on death to a person resident elsewhere is a disposal by the decedent
                    # under the departure conditions (JP 所得税法 第60条の3)
                    if xo_.get("readAgainstText") is not True:
                        self.unread_exit.add(refs.get(dec))
                    for lot in [x for x in mine if self._charged(dp_, x, mine, refs.get(dec), self.sc.get("country"))]:
                        flow(**{"from": "outside", "to": dec, "kind": "sale", "amount": lot["value"],
                                "basis": self.basis_for(lot, 10000, lot["value"]), "date": date,
                                "asset": self.asset_of(lot, date), "assetId": lot["id"], "deemed": "deathAbroad"})
                if rd["transferorDisposal"] == "marketValue":
                    for lot in mine:
                        flow(**{"from": "outside", "to": dec, "kind": "sale", "amount": lot["value"],
                                "basis": self.basis_for(lot, 10000, lot["value"]), "date": date,
                                "asset": self.asset_of(lot, date), "assetId": lot["id"], "deemed": "death"})
                left = {"cash": cash, **{("d", d["id"]): d["principal"] for d in debts},
                        **{("a", lot["id"]): (lot["value"], lot["basis"], lot["lossBasis"]) for lot in mine}}
                for lot in mine:
                    self.lots.remove(lot)
                eid = e.get("estateId") or f"estate-{dec}-{Y}"
                for hi, h in enumerate(heirs):
                    to, rel, bp = h.get("to", "outside"), h.get("relation", "unrelated"), int(h["shareBp"])
                    fin = hi == len(heirs) - 1
                    rr = self.rule(refs[to], "death", rel, date) if inside(to) else None
                    got = 0
                    for lot in mine:
                        tv, tb, tlb = left[("a", lot["id"])]
                        v = tv if fin else _part(lot["value"], bp)
                        b = tb if fin else _part(lot["basis"], bp)
                        lb = None if tlb is None else (tlb if fin else _part(lot["lossBasis"], bp))
                        left[("a", lot["id"])] = (tv - v, tb - b, None if tlb is None else tlb - lb)
                        got += v
                        if rr:
                            self.received_lot(lot, self.new_id(lot["id"]), to, v, b, lb, rr, date)
                        else:
                            self.n["transferredOutside"] += v
                    for d in debts:
                        p = left[("d", d["id"])] if fin else _part(d["principal"], bp)
                        left[("d", d["id"])] -= p
                        got -= p
                        if rr and p:
                            nid = d["id"] if len(heirs) == 1 else f"{d['id']}/{to}"
                            self.debts[nid] = {**d, "id": nid, "borrower": to, "principal": p}
                        elif p:
                            self.n["transferredOutside"] -= p
                    c = left["cash"] if fin else _part(cash, bp)
                    left["cash"] -= c
                    got += c
                    if rr:
                        self.add_cash(to, c)
                    else:
                        self.n["transferredOutside"] += c
                    xb = {}
                    dcc, tcc = refs.get(dec), (refs[to] if inside(to) else None)
                    if tcc is not None and dcc and tcc != dcc:      # F3: decedent and heir in different countries
                        nd, nh = self.nexus(dcc, date), self.nexus(tcc, date)
                        for cc_, r_ in ((dcc, nd), (tcc, nh)):
                            if r_.get("readAgainstText") is not True:
                                self.unread.add(cc_)
                        if not nh.get("heir"):
                            xb["character"] = "none"       # the heir's state does not tax an estate from abroad
                        if nd.get("decedent"):             # the decedent's state taxes the estate whoever inherits
                            flow(**{"from": "outside", "to": dec, "kind": "inheritance", "amount": max(0, got),
                                    "relation": rel, "date": date, "deemed": "estate",
                                    "estateId": (eid if len(heirs) == 1 else f"{eid}/{to}") + "/estate"})
                            if nh.get("heir"):
                                self.caveats.add(f"inheritance taxed by {dcc} (decedent) and {tcc} (heir): the "
                                                 f"credit for the other state's tax is not modelled")
                    flow(**{"from": dec, "to": to, "kind": "inheritance", "amount": max(0, got), "relation": rel,
                            "date": date, "estateId": eid if len(heirs) == 1 else f"{eid}/{to}", **xb,
                            **({"estateValue": estate, "heirShareBp": bp} if len(heirs) > 1 else {})})
                if len(heirs) > 1 or any(not inside(h.get("to", "outside")) for h in heirs):
                    for d in debts:
                        self.debts.pop(d["id"], None)
            else:
                raise LedgerError(f"event kind {kind!r}: sell, give, donate, bequeath, borrow, repay or spend")
        ysc["flows"] = flows
        return ysc


def expand(C, D, sc, year):
    """the scenario with `holdings` and yearly `events` written out as yearly flows, and the holdings report"""
    st = State(C, D, sc, year)
    ys = sc.get("years") or [{}]
    base = int(sc.get("year") or year)
    st.sc = dict(sc, years=ys)
    st.cash_holders = set(st.refs(ys[0]))
    rep = {"schema": SCHEMA, "opening": st.snapshot()}
    w0 = st.net_worth()
    out = []
    prev = None
    for k, y in enumerate(ys):
        Y = int(y.get("year", base + k))
        if prev is not None:        # F3: a change of residence between the two years
            st.moves(prev[0], prev[1], prev[2], st.refs({a: b for a, b in y.items() if a != "events"}))
        ysc = st.year(k, y, Y)
        out.append(ysc)
        prev = (ysc, Y, st.refs(ysc))
    rep["closing"] = st.snapshot()
    w1 = st.net_worth()
    n = st.n
    rep["wealth"] = {"opening": w0, "closing": w1, **n,
                     "unexplained": w1 - (w0 + n["appreciation"] + n["priceOverValue"] - n["spent"]
                                          - n["interestPaidOutside"] - n["transferredOutside"]),
                     "latentGain": sum(lot["value"] - lot["basis"] for lot in st.lots)}
    if st.exits:
        rep["exits"] = st.exits
    if st.unread_exit:
        rep["exitRulesNotReadAgainstText"] = sorted(st.unread_exit)
    if st.caveats:
        rep["caveats"] = sorted(st.caveats)
    if st.unread:      # successor rules written from the statute's known terms, not yet read against its text
        rep["successorRulesNotReadAgainstText"] = sorted(st.unread)
    s2 = {k: copy.deepcopy(v) for k, v in sc.items() if k not in NEW_KEYS and k != "years"}
    s2["years"] = out
    return s2, rep


# ---- paths, measures, accounts
_TOK = re.compile(r"([A-Za-z_]\w*)|\[(\d+)\]|\[id=([^\]]+)\]|(\.)")


def set_path(obj, path, value):
    toks = [m for m in _TOK.finditer(path) if not m.group(4)]
    if not toks or "".join(m.group(0) for m in _TOK.finditer(path)) != path:
        raise LedgerError(f"path {path!r}: name, [index] and [id=...] steps separated by dots")
    cur = obj
    for j, m in enumerate(toks):
        name, idx, ident = m.group(1), m.group(2), m.group(3)
        fin = j == len(toks) - 1
        try:
            if name is not None:
                if fin:
                    cur[name] = value
                else:
                    cur = cur[name]
            elif idx is not None:
                if fin:
                    cur[int(idx)] = value
                else:
                    cur = cur[int(idx)]
            else:
                hit = [x for x in cur if isinstance(x, dict) and str(x.get("id")) == ident]
                if len(hit) != 1 or fin:
                    raise KeyError(ident)
                cur = hit[0]
        except (KeyError, IndexError, TypeError):
            raise LedgerError(f"path {path!r}: nothing at {m.group(0)!r}")


def _adult(r):
    return isinstance(r, str) and (r == "household" or re.fullmatch(r"adult\d+", r) is not None)


def _is_hh(e):
    return e.get("kind") == "household" and "@" not in str(e.get("id"))


def accounts(C, sc2, out, year):
    """per year and entity: flows paid and received, tax, benefits, and charges borne by the employer on the
    households' lines (needs an output composed with explain)"""
    ys = C._scen_years(copy.deepcopy(sc2), year)
    per = out["years"] if isinstance(out.get("years"), list) else [out]
    acc = []
    for s, r in zip(ys, per):
        a = {}
        for f in s.get("flows") or []:
            amt = int(f.get("amount", 0))
            if f.get("deemed"):
                continue
            for side, key in (("from", "paid"), ("to", "received")):
                who = f.get(side)
                if who not in (None, "outside", "third"):
                    who = "household" if _adult(who) else who
                    a.setdefault(who, {"paid": 0, "received": 0})[key] += amt
        for e in r.get("entities") or []:
            t = a.setdefault(str(e.get("id")), {"paid": 0, "received": 0})
            t["tax"], t["benefits"] = e.get("tax", 0), e.get("benefits", 0)
            if isinstance(t["benefits"], list):
                t["benefits"] = sum(int(b.get("amount", 0)) for b in t["benefits"] if isinstance(b, dict))
            if _is_hh(e):
                t["employerCharges"] = sum(int(x.get("due", 0)) for x in e.get("taxes") or []
                                           if x.get("bearer") == "employer")
        acc.append(a)
    return acc


def measure(C, name, sc2, out, year):
    who, _, what = str(name).rpartition(".")
    per = out["years"] if isinstance(out.get("years"), list) else [out]
    if out.get("errors") or any(e.get("error") for r in per for e in r.get("entities") or []):
        raise LedgerError(f"measure {name}: the scenario has errors")
    if who == "total":
        v = out.get(what)
        if isinstance(v, bool) or not isinstance(v, (int, float)):
            raise LedgerError(f"measure {name}: no such total")
        return v
    if what in ("tax", "net", "benefits", "taxUsd", "netUsd"):
        v, hit = 0, False
        for r in per:
            for e in r.get("entities") or []:
                i = str(e.get("id"))
                if i == who or i.startswith(who + "@"):
                    x = e.get(what)
                    if isinstance(x, (int, float)) and not isinstance(x, bool):
                        v, hit = v + x, True
        if not hit:
            raise LedgerError(f"measure {name}: no such entity")
        return v
    if what not in ("remunerationCost", "remunerationValue"):
        raise LedgerError(f"measure {name}: tax, net, benefits, taxUsd, netUsd, remunerationCost, remunerationValue")
    ys = C._scen_years(copy.deepcopy(sc2), year)
    total = 0
    for s, r in zip(ys, per):
        fl = s.get("flows") or []
        hh = [e for e in r.get("entities") or [] if _is_hh(e)]
        emp = sum(int(x.get("due", 0)) for e in hh for x in e.get("taxes") or [] if x.get("bearer") == "employer")
        wages = [f for f in fl if f.get("kind") in ("salary", "bonus") and _adult(f.get("to"))]
        if what == "remunerationCost":
            mine = sum(int(f.get("amount", 0)) for f in fl if f.get("from") == who and
                       ((_adult(f.get("to")) and f.get("kind") in REMUN) or _adult(f.get("for"))))
            w_all = sum(int(f.get("amount", 0)) for f in wages)
            w_me = sum(int(f.get("amount", 0)) for f in wages if f.get("from") == who)
            total += mine + (emp * w_me // w_all if w_all else 0)
        else:
            if not _adult(who):
                raise LedgerError(f"measure {name}: of household or an adult")
            got = sum(int(f.get("amount", 0)) for f in fl if _adult(f.get("to")) and f.get("kind") in REMUN)
            got += sum(int(f.get("privateValue", f.get("amount", 0))) for f in fl if _adult(f.get("for")))
            total += got - (sum(int(e.get("net", 0)) for e in hh) - emp)
    return total


def _strip(sc):
    return {k: v for k, v in sc.items() if k not in NEW_KEYS}


def run(C, scenarios, year, jobs, explain, lines, treaties):
    D = C.data()
    C.REG = C.Reg(f"{C.COVER}/registry/inputs.jsonl")
    items = []
    for k, sc in enumerate(scenarios):
        items.append({"k": k, "sc": sc, "new": wanted(sc), "err": None, "val": None, "info": None})

    def materialise(it, value=None):
        s = copy.deepcopy(it["sc"])
        if value is not None:
            set_path(s, it["sc"]["solve"]["vary"], value)
        if s.get("holdings") is not None:
            return expand(C, D, s, year)
        return _strip(s), None

    def compose(batch, ex, ln=False):
        return C._compose_core(batch, year, jobs, ex, ln, treaties) if batch else []

    by_id = {str(it["sc"].get("id")): it for it in items if isinstance(it["sc"], dict)}
    # ---- solving: every scenario with `solve` moves one bisection step per composer pass
    active = []
    for it in items:
        sp = it["sc"].get("solve") if it["new"] else None
        if sp is None:
            continue
        try:
            if not isinstance(sp, dict) or not isinstance(sp.get("vary"), str) or not sp.get("measure"):
                raise LedgerError("solve: vary (a path) and measure are required")
            it["lo"], it["hi"] = _int(sp.get("lo", 0), "solve.lo", None), _int(sp.get("hi"), "solve.hi", None)
            if it["lo"] >= it["hi"]:
                raise LedgerError("solve: lo below hi is required")
            it["tol"] = sp.get("tolerance", 1)
            active.append(it)
        except LedgerError as ex:
            it["err"] = str(ex)

    def evaluate(pairs, mname=None):
        """[(item, value)] -> [measure or LedgerError]"""
        built, res = [], []
        for it, v in pairs:
            try:
                built.append(materialise(it, v))
            except LedgerError as ex:
                built.append(ex)
        outs = iter(compose([b[0] for b in built if not isinstance(b, LedgerError)], True))
        for (it, v), b in zip(pairs, built):
            if isinstance(b, LedgerError):
                res.append(b)
                continue
            o = next(outs)
            try:
                res.append(measure(C, mname or it["sc"]["solve"]["measure"], b[0], o, year))
            except LedgerError as ex:
                res.append(ex)
        return res

    # targets given by another scenario of the call
    refs = []
    for it in list(active):
        t = it["sc"]["solve"].get("target")
        if isinstance(t, dict):
            src = by_id.get(str(t.get("scenario")))
            if src is None or (src["new"] and src["sc"].get("solve") is not None):
                it["err"] = "solve.target.scenario: a scenario of this call without solve is required"
                active.remove(it)
            else:
                refs.append((it, src, t.get("measure") or it["sc"]["solve"]["measure"]))
        elif isinstance(t, bool) or not isinstance(t, (int, float)):
            it["err"] = "solve.target: a number or {scenario} is required"
            active.remove(it)
        else:
            it["target"] = t
    for (it, src, m) in refs:
        r = evaluate([(src, None)], m)[0]
        if isinstance(r, LedgerError):
            it["err"] = f"solve.target: {r}"
            active.remove(it)
        else:
            it["target"] = r
    if active:
        ends = evaluate([(it, it["lo"]) for it in active] + [(it, it["hi"]) for it in active])
        n = len(active)
        for j, it in enumerate(list(active)):
            flo, fhi = ends[j], ends[n + j]
            bad = next((x for x in (flo, fhi) if isinstance(x, LedgerError)), None)
            if bad is not None:
                it["err"] = f"solve: {bad}"
            elif not (flo <= it["target"] <= fhi):
                it["err"] = (f"solve: target {it['target']} is not between the measure at lo ({flo}) and at hi "
                             f"({fhi})")
            else:
                it["flo"], it["fhi"], it["best"], it["steps"] = flo, fhi, None, 2
                for v, fv in ((it["lo"], flo), (it["hi"], fhi)):
                    if it["best"] is None or abs(fv - it["target"]) < abs(it["best"][1] - it["target"]):
                        it["best"] = (v, fv)
                continue
            active.remove(it)
    for _ in range(64):
        todo = [it for it in active if it["hi"] - it["lo"] > 1 and abs(it["best"][1] - it["target"]) > it["tol"]]
        if not todo:
            break
        mids = [(it, (it["lo"] + it["hi"]) // 2) for it in todo]
        for (it, mid), fv in zip(mids, evaluate(mids)):
            it["steps"] += 1
            if isinstance(fv, LedgerError):
                it["err"] = f"solve: {fv}"
                active.remove(it)
                continue
            if abs(fv - it["target"]) < abs(it["best"][1] - it["target"]):
                it["best"] = (mid, fv)
            if fv < it["target"]:
                it["lo"] = mid
            else:
                it["hi"] = mid
    for it in active:
        it["val"] = it["best"][0]
        it["info"] = {"vary": it["sc"]["solve"]["vary"], "value": it["best"][0],
                      "measure": it["sc"]["solve"]["measure"], "target": it["target"], "achieved": it["best"][1],
                      "passes": it["steps"]}
    # ---- the final pass
    finals = []
    for it in items:
        if not it["new"]:
            finals.append((it["sc"], None))
        elif it["err"]:
            finals.append(None)
        else:
            try:
                finals.append(materialise(it, it["val"]))
            except LedgerError as ex:
                it["err"] = str(ex)
                finals.append(None)
    outs = iter(compose([f[0] for f in finals if f is not None], explain, lines))
    need = [(it, f) for it, f in zip(items, finals) if f is not None and it["new"] and
            (it["sc"].get("accounts") or it["info"])]
    extra = {}
    if need:
        ex_outs = compose([f[0] for _, f in need], True) if not explain else None
    result = []
    for it, f in zip(items, finals):
        if f is None:
            sc = it["sc"]
            result.append({"id": sc.get("id"), "country": sc.get("country"), "schema": "cover/2",
                           "composer": C.VERSION, "errors": [it["err"]], "entities": [], "notes": []})
            continue
        o = next(outs)
        if it["new"]:
            if f[1] is not None:
                rep = f[1]
                w = rep["wealth"]
                if isinstance(o.get("net"), int) and o.get("currency"):
                    w["taxLessBenefits"], w["currency"] = o["net"], o["currency"]
                    w["closingAfterTax"] = w["closing"] - o["net"]
                o["holdings"] = rep
            if it["info"]:
                o["solve"] = it["info"]
            extra[it["k"]] = o
        result.append(o)
    if need:
        for j, (it, f) in enumerate(need):
            src = extra[it["k"]] if explain else ex_outs[j]
            extra[it["k"]]["accounts"] = accounts(C, f[0], src, year)
    return result
