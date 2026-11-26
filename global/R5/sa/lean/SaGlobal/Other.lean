import TaxKernel.Global

/-! # Sa: headings not levied (P7, cited absences; generated from the registry) -/

namespace SaGlobal
open TaxKernel TaxKernel.Global

def otherAbsent : List Absent := [
   { oecd := .wealth, why := "4200: no net wealth tax: Basic Law of Governance (Royal Order A/90 of 1992) art. 20: taxes and fees are imposed, amended, abolished or remitted only in accordance with the law (Constitute Project English text); no law levies it; tax laws read: Income Tax Law (M/1 of 1425), zakat regulations, VAT Law (M/113), Excise Tax Law, Real Estate Transaction Tax regulations, White Land Fees Law. convention R5-3k-G (Gulf state, no closed list of taxes): the constitution reserves taxes to law and no law in force levies this tax (the state's tax laws read in this build are listed); (text read), the negative rests on that convention." },
   { oecd := .estate, why := "4300: no inheritance, estate or gift tax: Basic Law of Governance (Royal Order A/90 of 1992) art. 20: taxes and fees are imposed, amended, abolished or remitted only in accordance with the law (Constitute Project English text); no law levies it; tax laws read: Income Tax Law (M/1 of 1425), zakat regulations, VAT Law (M/113), Excise Tax Law, Real Estate Transaction Tax regulations, White Land Fees Law. convention R5-3k-G (Gulf state, no closed list of taxes): the constitution reserves taxes to law and no law in force levies this tax (the state's tax laws read in this build are listed); (text read), the negative rests on that convention." }]

end SaGlobal
