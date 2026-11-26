import TaxKernel.Global

/-! # Qa: headings not levied (P7, cited absences; generated from the registry) -/

namespace QaGlobal
open TaxKernel TaxKernel.Global

def otherAbsent : List Absent := [
   { oecd := .propertyRecurrent, why := "4100: no recurrent property tax: Permanent Constitution of the State of Qatar (2003) art. 43: taxes are imposed only by a law (Constitute Project English text); no law levies it; tax laws read (MoJ Al Meezan): Income Tax Law 24/2018, Excise Tax Law 25/2018. convention R5-3k-G (Gulf state, no closed list of taxes): the constitution reserves taxes to law and no law in force levies this tax (the state's tax laws read in this build are listed); (text read), the negative rests on that convention." },
   { oecd := .wealth, why := "4200: no net wealth tax: Permanent Constitution of the State of Qatar (2003) art. 43: taxes are imposed only by a law (Constitute Project English text); no law levies it; tax laws read (MoJ Al Meezan): Income Tax Law 24/2018, Excise Tax Law 25/2018. convention R5-3k-G (Gulf state, no closed list of taxes): the constitution reserves taxes to law and no law in force levies this tax (the state's tax laws read in this build are listed); (text read), the negative rests on that convention." },
   { oecd := .estate, why := "4300: no inheritance, estate or gift tax: Permanent Constitution of the State of Qatar (2003) art. 43: taxes are imposed only by a law (Constitute Project English text); no law levies it; tax laws read (MoJ Al Meezan): Income Tax Law 24/2018, Excise Tax Law 25/2018. convention R5-3k-G (Gulf state, no closed list of taxes): the constitution reserves taxes to law and no law in force levies this tax (the state's tax laws read in this build are listed); (text read), the negative rests on that convention." },
   { oecd := .other, why := "6000: no zakat or other tax outside the taxes listed: Permanent Constitution of the State of Qatar (2003) art. 43: taxes are imposed only by a law (Constitute Project English text); no law levies it; tax laws read (MoJ Al Meezan): Income Tax Law 24/2018, Excise Tax Law 25/2018. convention R5-3k-G (Gulf state, no closed list of taxes): the constitution reserves taxes to law and no law in force levies this tax (the state's tax laws read in this build are listed); (text read), the negative rests on that convention." }]

end QaGlobal
