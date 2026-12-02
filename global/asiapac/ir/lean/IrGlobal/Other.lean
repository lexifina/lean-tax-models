import IrGlobal.Pit

/-!
# Iran 2025: other taxes and cited absences (P7)

Generated from the R3 registry for every P3-P7 heading that no other family file models, cites or
lists: a cited absence where the registry records the tax as not levied, a C entry (not modelled) where it is levied.
-/

namespace IrGlobal.Other
open TaxKernel TaxKernel.Global

/-- Corrected 2 Dec 2026 (X-2da8a2ea, X-ecf6eda5). Direct Taxes Act ماده ۱۴۳ مکرر, Persian text republished by the
Ministry of Economic Affairs and Finance in 1404 (https://www.mefa.ir/news/731658/,
SHA-256 5841f1df…): "از هر نقل و انتقال سهام و حق تقدم سهام شرکتها اعم از ایرانی و خارجی در بورسها یا بازارهای خارج از
بورس دارای مجوز، مالیات مقطوعی به میزان نیم‌درصد (۰. ۵%) ارزش فروش سهام و حق تقدم سهام وصول خواهد شد": a final 0.5 % of
the sale value of listed shares, whatever the gain. A `listedShares` disposal is read as a sale on a licensed exchange;
market makers and funds (the article's exceptions) are not in the inputs. -/
def shareTransferTax (d : Disposal) : Int := (pos d.proceeds * 5 + 500) / 1000

def famShares : Family :=
  { name := "4400 share transfer tax", covers := [.transactions],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      (g.disposals.zipIdx.filter fun (d, _) => d.kind == .listedShares && d.proceeds > 0).map fun (d, i) =>
        flatCharge .transactions "مالیات نقل و انتقال سهام (ماده ۱۴۳ مکرر)" (shareTransferTax d)
          (event := s!"disposal {i + 1}") (statute := "Direct Taxes Act art. 143 bis: 0.5 % of the sale value") (base := pos d.proceeds) }

def families : List Family := [famShares]

def absent : List Absent :=
  [{ oecd := .payroll, why := "Payroll taxes: not levied in 2025 (R3 registry, registry/ASIA_PACIFIC.json: none); no statute text read for the negative" },
   { oecd := .wealth, why := "Net wealth tax: not levied in 2025 (R3 registry, registry/ASIA_PACIFIC.json: none); no statute text read for the negative" }]

def notes : List String := ["IR P7: 2 cited absences, 5 levied taxes not modelled"]

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []

#guard absent.length == 2

end IrGlobal.Other
