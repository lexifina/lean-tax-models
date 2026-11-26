import TaxKernel.Global

/-! # Om: headings not levied (P7, cited absences; generated from the registry) -/

namespace OmGlobal
open TaxKernel TaxKernel.Global

def otherAbsent : List Absent := [
   { oecd := .wealth, why := "4200: no net wealth tax: Basic Statute of the State (Royal Decree 6/2021) art. 14 (economic principles): public taxes are created, amended and abolished only by law (Arabic text qanoon.om/p/2021/rd2021006/); no law levies it; tax laws read: Income Tax Law (RD 28/2009 as amended by RD 9/2017), VAT Law (RD 121/2020), Excise Tax Law (RD 23/2019), MD 570/2025 (registration fees). convention R5-3k-G (Gulf state, no closed list of taxes): the constitution reserves taxes to law and no law in force levies this tax (the state's tax laws read in this build are listed); (text read), the negative rests on that convention." },
   { oecd := .estate, why := "4300: no inheritance, estate or gift tax: Basic Statute of the State (Royal Decree 6/2021) art. 14 (economic principles): public taxes are created, amended and abolished only by law (Arabic text qanoon.om/p/2021/rd2021006/); no law levies it; tax laws read: Income Tax Law (RD 28/2009 as amended by RD 9/2017), VAT Law (RD 121/2020), Excise Tax Law (RD 23/2019), MD 570/2025 (registration fees). convention R5-3k-G (Gulf state, no closed list of taxes): the constitution reserves taxes to law and no law in force levies this tax (the state's tax laws read in this build are listed); (text read), the negative rests on that convention." }]

end OmGlobal
