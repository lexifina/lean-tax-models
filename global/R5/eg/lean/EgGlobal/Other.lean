import TaxKernel.Global

/-! # Eg: headings not levied (P7, cited absences; generated from the registry) -/

namespace EgGlobal
open TaxKernel TaxKernel.Global

def otherAbsent : List Absent := [
   { oecd := .wealth, why := "4200: no net wealth tax: Constitution of the Arab Republic of Egypt (2014, as amended 2019) art. 38: public taxes cannot be established, modified or cancelled except by law (Constitute Project English text); no law levies it; tax laws read: Income Tax Law 91/2005, VAT Law 67/2016, Social Insurance Law 148/2019. convention R5-3k-G (extended to states without a closed list of taxes): the constitution reserves taxes to law and no law in force levies this tax (the state's tax laws read in this build are listed); (text read), the negative rests on that convention." },
   { oecd := .estate, why := "4300: no inheritance, estate or gift tax: Constitution of the Arab Republic of Egypt (2014, as amended 2019) art. 38: public taxes cannot be established, modified or cancelled except by law (Constitute Project English text); no law levies it; tax laws read: Income Tax Law 91/2005, VAT Law 67/2016, Social Insurance Law 148/2019. convention R5-3k-G (extended to states without a closed list of taxes): the constitution reserves taxes to law and no law in force levies this tax (the state's tax laws read in this build are listed); (text read), the negative rests on that convention." },
   { oecd := .other, why := "6000: no zakat or other tax outside the taxes listed: Constitution of the Arab Republic of Egypt (2014, as amended 2019) art. 38: public taxes cannot be established, modified or cancelled except by law (Constitute Project English text); no law levies it; tax laws read: Income Tax Law 91/2005, VAT Law 67/2016, Social Insurance Law 148/2019. convention R5-3k-G (extended to states without a closed list of taxes): the constitution reserves taxes to law and no law in force levies this tax (the state's tax laws read in this build are listed); (text read), the negative rests on that convention." }]

end EgGlobal
