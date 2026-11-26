#!/usr/bin/env python3
"""MF4 composer patch (BS9 items 3, 5, 6, 7, 8, 8b). usage: cpatch4.py <compose.py copy>"""
import sys
p = sys.argv[1]
s = open(p).read()


def rep(old, new, n=1):
    global s
    assert s.count(old) == n, (s.count(old), old[:80])
    s = s.replace(old, new)


# ---- constants: payments to a partner, distributions in kind
rep('''SOURCE_RUN_KINDS = {"salary", "bonus"}        # taxed by the source country on a non-resident's return
''', '''SOURCE_RUN_KINDS = {"salary", "bonus"}        # taxed by the source country on a non-resident's return
# A transparent entity's payment to one of its own partners for work (and, where the statute says so, for a loan or
# for letting an asset) is that partner's share of the profit, allocated to the partner ahead of the others: not a
# salary, fee or rent of the partner (a partner is not an employee of the firm). Default: kinds for work. DE: EStG
# s. 15 (1) sentence 1 no. 2 (payments for services, loans and letting of assets); AT: EStG 1988 s. 23 no. 2 (same).
# UK: ITTOIA 2005 s. 850 (the firm's profit shared among the partners); US: IRC s. 707 (c) (guaranteed payments,
# income from the partnership's business; payments under s. 707 (a), such as rent, keep their character).
PARTNER_WORK = {"salary", "bonus", "commission", "managementFee", "services", "premium", "profitShare"}
PARTNER_ALL = {"DE": PARTNER_WORK | {"interest", "rent", "royalty"}, "AT": PARTNER_WORK | {"interest", "rent", "royalty"}}
''')

# ---- apply_flows: company gift to its owner = distribution; salary to an entity = services; partner payments
rep('''        if kind == "supply":
            supply_flow(D, sc, i, f, P, R, Y, date, notes, fcc)
            continue
        basis = int(f.get("basis", 0))
''', '''        if kind == "supply":
            supply_flow(D, sc, i, f, P, R, Y, date, notes, fcc)
            continue
        if kind == "gift" and P is not None and P.treat in ("opaque", "model") and R is not None and \\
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
        if P is not None and P.treat == "transparent" and R is not None and not f.get("character") and \\
                kind in PARTNER_ALL.get(P.cc, PARTNER_WORK):
            to_partner = next((o for o, _ in P.owners if alias.get(o) == dst), None)
        basis = int(f.get("basis", 0))
''')

rep('''                if P.treat == "transparent":
                    if ded in ("deductible", "nondeductible"):
                        P.ledger.append(("business", -amt if ded == "deductible" else 0, {"flow": i}))
''', '''                if P.treat == "transparent" and to_partner is not None:
                    # the partner's share of the profit allocated ahead of the others (PARTNER_WORK, PARTNER_ALL)
                    P.ledger.append(("business", -amt, {"flow": i}))
                    if not hasattr(P, "pref"):
                        P.pref = []
                    P.pref.append((to_partner, amt, i))
                    P.notes.append(f"flow {i}: {kind} to partner {to_partner} is that partner's share of the profit")
                elif P.treat == "transparent":
                    if ded in ("deductible", "nondeductible"):
                        P.ledger.append(("business", -amt if ded == "deductible" else 0, {"flow": i}))
''')

# the partner's payment passes through pass_through (as profit share), not as a separate inflow
rep('''        pk = PAYKIND.get(kind)
        recip = R.spec if R is not None and R.kind != "household" else (f.get("recipient") or {})
''', '''        if to_partner is not None:
            continue
        pk = PAYKIND.get(kind)
        recip = R.spec if R is not None and R.kind != "household" else (f.get("recipient") or {})
''')

# ---- source runs: one per person, source country and kind of wages; rent at source
rep('''        if cross and kind in SOURCE_RUN_KINDS and R is not None and R.treat == "household":
            R.src.append({"kind": "wages", "cc": pcc, "amount": amt, "person": dst[1], "flow": i,
                          **({"attrs": REG.attrs("adult", [(f, True)])} if REG is not None and not off("flows")
                             else {})})
        elif cross and pk and kind not in ("loan", "loanRepayment", "capitalReturn", "gift", "inheritance", "sale",
                                           "contributionInKind"):
''', '''        src_ix = None
        if cross and kind in SOURCE_RUN_KINDS and R is not None and R.treat == "household":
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
        elif cross and pk and kind not in ("loan", "loanRepayment", "capitalReturn", "gift", "inheritance", "sale",
                                           "contributionInKind"):
''')

rep('''            if kind in SOURCE_RUN_KINDS and R.treat == "household":
                fr["srcRun"] = len(R.src) - 1
''', '''            if src_ix is not None:
                fr["srcRun"] = src_ix
''')

# ---- pass_through: partners' shares allocated ahead; PE test for a transparent entity abroad
rep('''        items += n.ledger
        tot = sum(s for _, s in n.owners)
''', '''        items += n.ledger
        date_ = law_date(sc, Y, sc.get("date") or f"{Y}-07-01")
        pres = {cc_norm(k): v for k, v in (e.get("presence") or {}).items()}.get(n.cc)
        # business profit of a transparent entity is taxed in its country only through a permanent establishment
        # there (OECD MTC arts. 5 and 7): `presence.<its country>` as for companies; without it the owners'
        # shares of the business profit are taxed where the owners are
        n_pe = pe_test(D, n.cc, n.cc, pres, date_) if pres else (False, "no presence given in its country")
        tot = sum(s for _, s in n.owners)
''')

rep('''            for char, amt, m in items:
                part = amt * share // 10000
                if part == 0:
                    continue
                if char == "foreign":
''', '''            own = [(char, amt * share // 10000, m) for char, amt, m in items] + \\
                [("business", a2, {"flow": fi}) for o2, a2, fi in getattr(n, "pref", []) if alias.get(o2) == a]
            for char, part, m in own:
                if part == 0:
                    continue
                if char == "foreign":
''')

rep('''                if O.cc != n.cc:   # a transparent entity abroad: its country taxes the owner's share as source
''', '''                if O.cc != n.cc and char == "business" and not n_pe[0]:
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
''')

# ---- withholding: a source return shared by several flows is credited to each by its amount
rep('''                elif fr.get("srcRun") is not None:
                    fr["withheld"] = cv(srcw.get((n.id, fr["srcRun"]), 0), fr["src"], n.cc)
''', '''                elif fr.get("srcRun") is not None:
                    w = srcw.get((n.id, fr["srcRun"]), 0)
                    sh = [x for x in n.foreign if x.get("srcRun") == fr["srcRun"] and not x.get("pe")]
                    if len(sh) > 1:      # several flows in one source return: its tax shared by amount
                        tot = sum(x["amount"] for x in sh)
                        w = w * fr["amount"] // tot if tot else w // len(sh)
                    fr["withheld"] = cv(w, fr["src"], n.cc)
''')

open(p, "w").write(s)
print("patched")
