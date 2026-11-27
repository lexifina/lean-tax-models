import InTax.Basic

-- Income-tax Act 2025 s. 19(1), Table 2(a), effective 2026-04-01:
-- "₹ 75000 or the salary, whichever is less, where income-tax is computed under section 202(1)".
-- https://egazette.gov.in/WriteReadData/2025/265620.pdf, Gazette 2025-08-21,
-- SHA256 7acfb16fd7f3db8b4f85fc532b6d6924478ef86fa2e5b7683d282f8825f8017c.
def legacyMain (args : List String) : IO UInt32 :=
  TaxKernel.worldMain
    { InTax.country with
      computeWith := fun runArgs c =>
        InTax.compute (c.year != 2026 && runArgs.contains "--sd-literal") c } args
