import TaxKernel.Global

/-! # Ge: headings not levied (P7, cited absences; generated from the registry) -/

namespace GeGlobal
open TaxKernel TaxKernel.Global

def otherAbsent : List Absent := [
   { oecd := .payroll, why := "3000: no payroll or workforce tax: Tax Code art. 2(1) (the tax legislation is the Constitution, treaties, this Code and acts under it), art. 6(5) (national taxes: income tax, profit tax, VAT, excise tax, import duty) and 6(6) (property tax the only local tax); matsne.gov.ge document 1043717 (English), copy of 2025-12-21" },
   { oecd := .wealth, why := "4200: no net wealth tax: Tax Code art. 2(1) (the tax legislation is the Constitution, treaties, this Code and acts under it), art. 6(5) (national taxes: income tax, profit tax, VAT, excise tax, import duty) and 6(6) (property tax the only local tax); matsne.gov.ge document 1043717 (English), copy of 2025-12-21" },
   { oecd := .transactions, why := "4400: no tax on property transfers or financial transactions: Tax Code art. 2(1) (the tax legislation is the Constitution, treaties, this Code and acts under it), art. 6(5) (national taxes: income tax, profit tax, VAT, excise tax, import duty) and 6(6) (property tax the only local tax); matsne.gov.ge document 1043717 (English), copy of 2025-12-21" }]

end GeGlobal
