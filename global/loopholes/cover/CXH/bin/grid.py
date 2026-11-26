"""CXH compat grid (lines without any concept key) and evidence pairs (one plain line, one with the concept)."""
import copy


def _u(fx):
    return lambda usd: int(round(usd * fx))


def households(fx):
    U = _u(fx)
    return [
        {"adults": [{"age": 40, "wages": 0}], "married": False, "children": []},
        {"adults": [{"age": 40, "wages": U(15000)}], "married": False, "children": []},
        {"adults": [{"age": 40, "wages": U(45000)}], "married": False, "children": []},
        {"adults": [{"age": 40, "wages": U(120000)}], "married": False, "children": []},
        {"adults": [{"age": 40, "wages": U(400000)}], "married": False, "children": []},
        {"adults": [{"age": 45, "wages": U(60000)}, {"age": 43, "wages": U(20000)}], "married": True,
         "children": [{"age": 4}, {"age": 12}]},
        {"adults": [{"age": 67, "wages": 0, "pension": U(30000)}], "married": False, "children": []},
        {"adults": [{"age": 50, "wages": 0, "selfEmployment": U(80000)}], "married": False, "children": []},
        {"adults": [{"age": 35, "wages": U(50000)}], "married": False, "children": [{"age": 2}]},
        {"adults": [{"age": 55, "wages": U(90000), "selfEmployment": U(20000)}], "married": False, "children": [],
         "interest": U(5000), "dividends": U(8000), "capitalGains": U(20000), "rentalIncome": U(12000),
         "charitable": U(2000), "pensionContributions": U(4000)},
        {"adults": [{"age": 30, "wages": U(40000)}, {"age": 31, "wages": U(40000)}], "married": False,
         "cohabiting": True, "children": []},
        {"adults": [{"age": 70, "wages": 0, "pension": U(15000)}, {"age": 68, "wages": 0, "pension": U(10000)}],
         "married": True, "children": []},
    ]


def lines(fx):
    U = _u(fx)
    out = []
    for i, h in enumerate(households(fx)):
        out.append({"id": f"cxh-g{i}", "schema": "global/2.0", "household": dict(h, id=f"cxh-g{i}")})
    disp = [{"kind": "listedShares", "proceeds": U(50000), "cost": U(20000), "heldMonths": 30, "listed": True},
            {"kind": "home", "proceeds": U(400000), "cost": U(250000), "heldMonths": 120, "mainHome": True},
            {"kind": "realEstate", "proceeds": U(300000), "cost": U(200000), "heldMonths": 40},
            {"kind": "unlistedShares", "proceeds": U(500000), "cost": U(100000), "heldMonths": 80, "stakeBp": 5000}]
    tr = [{"kind": "inheritance", "value": U(300000), "relation": "child", "recipientAge": 40},
          {"kind": "gift", "value": U(100000), "relation": "unrelated", "recipientAge": 30}]
    assets = [{"kind": "home", "value": U(400000)}, {"kind": "deposits", "value": U(100000)},
              {"kind": "listedShares", "value": U(200000)}]
    inc = [{"kind": "dividend", "amount": U(10000)}, {"kind": "interest", "amount": U(3000), "foreign": True, "withheld": U(300)}]
    hs = households(fx)
    for i, (d, t) in enumerate([(disp[:1], []), (disp[1:2], tr[:1]), (disp[2:], tr[1:]), (disp, tr)]):
        h = dict(hs[(i * 3 + 2) % len(hs)], id=f"cxh-x{i}")
        out.append({"id": f"cxh-x{i}", "schema": "global/2.0", "household": h, "disposals": d, "transfers": t,
                    "assets": assets if i % 2 == 0 else [], "incomes": inc if i > 1 else []})
    out.append({"id": "cxh-p0", "schema": "global/2.0", "household": dict(hs[5], id="cxh-p0"),
                "property": {"marketValue": U(350000), "ownerOccupied": True, "use": "residential"}})
    out.append({"id": "cxh-c0", "entity": "company", "company": {"turnover": U(2000000), "profit": U(300000), "payroll": U(500000)}})
    out.append({"id": "cxh-c1", "entity": "company", "company": {"turnover": U(200000), "profit": U(-20000), "payroll": U(50000)}})
    out.append({"id": "cxh-d0", "date": "2026-03-01", "household": dict(hs[3], id="cxh-d0")})
    return out


def legacy_lines(fx):
    out = []
    for i, h in enumerate(households(fx)):
        out.append(dict(h, id=f"cxh-l{i}", year=2025))
    return out


def pairs(fx, keys):
    U = _u(fx)
    def hh(adults, children=None, married=False, **kw):
        return {"adults": adults, "married": married, "children": children or [], **kw}
    T = {
        "terminationPayment": (hh([{"age": 58, "wages": U(60000)}]),
                               hh([{"age": 58, "wages": U(60000), "terminationPayment": U(80000), "serviceYears": 15}])),
        "retirementLumpSum": (hh([{"age": 66, "wages": 0, "pension": U(20000)}]),
                           hh([{"age": 66, "wages": 0, "pension": U(20000), "retirementLumpSum": U(100000)}])),
        "employerPensionContribution": (hh([{"age": 40, "wages": U(80000)}]),
                                        hh([{"age": 40, "wages": U(80000), "employerPensionContribution": U(15000)}])),
        "companyCarListPrice": (hh([{"age": 40, "wages": U(70000)}]),
                                hh([{"age": 40, "wages": U(70000), "companyCarListPrice": U(45000), "carCo2": 130,
                                     "carFuelType": "petrol", "companyCarEngineCc": 1998}])),
        "employeeShareBenefit": (hh([{"age": 40, "wages": U(90000)}]),
                                 hh([{"age": 40, "wages": U(90000), "employeeShareBenefit": U(30000)}])),
        "farmIncome": (hh([{"age": 50, "wages": U(20000)}]), hh([{"age": 50, "wages": U(20000), "farmIncome": U(40000)}])),
        "businessRevenue": (hh([{"age": 40, "wages": 0}]),
                            hh([{"age": 40, "wages": 0, "businessRevenue": U(60000), "businessCosts": U(10000),
                                 "simplifiedRegime": True}])),
        "homeLoanInterest": (hh([{"age": 40, "wages": U(70000)}]),
                             hh([{"age": 40, "wages": U(70000)}], homeLoanInterest=U(8000), homeLoanBalance=U(250000))),
        "homeLoanBalance": (hh([{"age": 40, "wages": U(70000)}]),
                            hh([{"age": 40, "wages": U(70000)}], homeLoanBalance=U(250000), homeLoanInterest=U(8000))),
        "investmentLoanInterest": (hh([{"age": 40, "wages": U(70000)}], dividends=U(10000)),
                                   hh([{"age": 40, "wages": U(70000)}], dividends=U(10000), investmentLoanInterest=U(6000))),
        "tuitionPaid": (hh([{"age": 48, "wages": U(70000)}], [{"age": 19}]),
                        hh([{"age": 48, "wages": U(70000)}], [{"age": 19}], tuitionPaid=U(5000))),
        "childInvestmentIncome": (hh([{"age": 45, "wages": U(100000)}], [{"age": 10}]),
                                  hh([{"age": 45, "wages": U(100000)}], [{"age": 10, "childInvestmentIncome": U(8000)}])),
        "childEarnings": (hh([{"age": 45, "wages": 0, "selfEmployment": U(100000)}], [{"age": 16}]),
                          hh([{"age": 45, "wages": 0, "selfEmployment": U(100000)}],
                             [{"age": 16, "childEarnings": U(10000), "childEmployedByParent": True}])),
        "employerHousingValue": (hh([{"age": 40, "wages": U(60000)}]),
                                 hh([{"age": 40, "wages": U(60000), "employerHousingValue": U(18000)}])),
    }
    D = {
        "buyerConnected": ({"kind": "unlistedShares", "proceeds": U(100000), "cost": U(50000), "heldMonths": 60, "stakeBp": 3000},
                           {"buyerConnected": True, "marketValueAtDisposal": U(300000)}),
        "acquiredBy": ({"kind": "listedShares", "proceeds": U(300000), "cost": U(100000), "heldMonths": 60, "listed": True},
                       {"acquiredBy": "inheritance", "valueWhenAcquired": U(280000), "priorOwnerCost": U(100000)}),
        "donatedToCharity": ({"kind": "listedShares", "proceeds": U(50000), "cost": U(10000), "heldMonths": 60, "listed": True},
                             {"donatedToCharity": True}),
    }
    out = {}
    for k in keys:
        if k in T:
            p, w = T[k]
            out[k] = ({"schema": "global/2.0", "household": copy.deepcopy(p)}, {"schema": "global/2.0", "household": copy.deepcopy(w)})
        elif k in D:
            d, extra = D[k]
            base = hh([{"age": 50, "wages": U(150000)}])
            out[k] = ({"schema": "global/2.0", "household": copy.deepcopy(base), "disposals": [dict(d)]},
                      {"schema": "global/2.0", "household": copy.deepcopy(base), "disposals": [dict(d, **extra)]})
    return out
