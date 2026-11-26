import TaxKernel.Global2

/-!
# BO 13: Impuesto a las Transacciones Financieras (ITF) (6000), generated (2026-11-23)

Kind `flat_on_base`, input `attr`. (2026-11-23): PwC Periscopio / WWTS Bolivia 17.7.2025 and 21.7.2026; Correo del Sur (Ley 1717 in force 11.4.2026).
2025: RW2: ITF (Ley 3446 of 21.7.2006, extended and raised to 0.30 % of the gross amount of the taxed transactions: PwC Periscopio): charged on credits and debits of current and savings accounts and on payments and transfers, on foreign-currency operations (Ley 3446 art. 2 text: foreign currency and national currency with value maintenance); paid by the account holder through the bank as withholding agent; savings-account deposits and withdrawals of individuals with balances of USD 2,000 or less exempt (art. 9, original text; the 2025 threshold after the extensions not re-read). Ley 1717 (promulgated 10.4.2026, in the Gaceta 11.4.2026, in force 11.4.2026 per Correo del Sur) abrogates Ley 3446: the ITF is not charged from 11.4.2026. 2025: 0.30 %; 2026: 0.30 % to 10.4.2026 then none. The rate in some press ("0,30 por mil") is a typing slip against PwC and the statute text (0.15 % originally). Law 1717 text not read.
2026: RW2: ITF (Ley 3446 of 21.7.2006, extended and raised to 0.30 % of the gross amount of the taxed transactions: PwC Periscopio): charged on credits and debits of current and savings accounts and on payments and transfers, on foreign-currency operations (Ley 3446 art. 2 text: foreign currency and national currency with value maintenance); paid by the account holder through the bank as withholding agent; savings-account deposits and withdrawals of individuals with balances of USD 2,000 or less exempt (art. 9, original text; the 2025 threshold after the extensions not re-read). Ley 1717 (promulgated 10.4.2026, in the Gaceta 11.4.2026, in force 11.4.2026 per Correo del Sur) abrogates Ley 3446: the ITF is not charged from 11.4.2026. 2025: 0.30 %; 2026: 0.30 % to 10.4.2026 then none. The rate in some press ("0,30 por mil") is a typing slip against PwC and the statute text (0.15 % originally). Law 1717 text not read.
Parameters:
* ITF rate and period: 0.30 % (2025) -> 0.30 % to 10.4.2026, then abrogated (Ley 1717) (2026, from 2026-04-11); Ley 3446; Ley 1717 (abrogation, in force 11.4.2026)

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace BoGlobal.K4Attr13
open TaxKernel TaxKernel.Global

def name : String := "6000 Impuesto a las Transacciones Financieras (ITF) (K4)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def levies25 : List FxFlowLevy :=
  [{ levy := { flow := .bankDebits, oecd := .other, tax := "Impuesto a las Transacciones Financieras (ITF)", rateNum := 3, rateDen := 1000, exemptFlow := some .savingsDebits, entity := some .household, statute := "Ley 3446 de 21.7.2006 arts. 2, 6 (as extended, FY 2023-2028): 0.30 % of the debits (withdrawals, payments and transfers) of accounts in foreign currency or in national currency with value maintenance, withheld by the bank; individuals' savings-account movements taken as exempt (art. 9 (3): exempt only for balances up to USD 2,000; the balance is not an input)" } },
   { levy := { flow := .bankCredits, oecd := .other, tax := "Impuesto a las Transacciones Financieras (ITF)", rateNum := 3, rateDen := 1000, exemptFlow := some .savingsCredits, entity := some .household, statute := "Ley 3446 de 21.7.2006 arts. 2, 6 (as extended, FY 2023-2028): 0.30 % of the credits (deposits) of accounts in foreign currency or in national currency with value maintenance, withheld by the bank; individuals' savings-account movements taken as exempt (art. 9 (3): exempt only for balances up to USD 2,000; the balance is not an input)" } },
   { levy := { flow := .bankDebits, oecd := .other, tax := "Impuesto a las Transacciones Financieras (ITF)", rateNum := 3, rateDen := 1000, entity := some .company, statute := "Ley 3446 de 21.7.2006 arts. 2, 6 (as extended, FY 2023-2028): 0.30 % of the debits (withdrawals, payments and transfers) of accounts in foreign currency or in national currency with value maintenance, withheld by the bank" } },
   { levy := { flow := .bankCredits, oecd := .other, tax := "Impuesto a las Transacciones Financieras (ITF)", rateNum := 3, rateDen := 1000, entity := some .company, statute := "Ley 3446 de 21.7.2006 arts. 2, 6 (as extended, FY 2023-2028): 0.30 % of the credits (deposits) of accounts in foreign currency or in national currency with value maintenance, withheld by the bank" } }]

def family25 : Family := { fxFlowFamily name levies25 with name := name }
def notes25 (g : CanonGlobal) : List String := fxFlowNotes levies25 g

def levies26 : List FxFlowLevy :=
  [{ levy := { flow := .bankDebits, oecd := .other, tax := "Impuesto a las Transacciones Financieras (ITF)", rateNum := 3, rateDen := 1000, exemptFlow := some .savingsDebits, validTo := "2026-04-11", entity := some .household, statute := "Ley 3446 de 21.7.2006 arts. 2, 6 (as extended, FY 2023-2028): 0.30 % of the debits (withdrawals, payments and transfers) of accounts in foreign currency or in national currency with value maintenance, withheld by the bank; individuals' savings-account movements taken as exempt (art. 9 (3): exempt only for balances up to USD 2,000; the balance is not an input); abrogated by Ley 1717 from 11.4.2026" } },
   { levy := { flow := .bankCredits, oecd := .other, tax := "Impuesto a las Transacciones Financieras (ITF)", rateNum := 3, rateDen := 1000, exemptFlow := some .savingsCredits, validTo := "2026-04-11", entity := some .household, statute := "Ley 3446 de 21.7.2006 arts. 2, 6 (as extended, FY 2023-2028): 0.30 % of the credits (deposits) of accounts in foreign currency or in national currency with value maintenance, withheld by the bank; individuals' savings-account movements taken as exempt (art. 9 (3): exempt only for balances up to USD 2,000; the balance is not an input); abrogated by Ley 1717 from 11.4.2026" } },
   { levy := { flow := .bankDebits, oecd := .other, tax := "Impuesto a las Transacciones Financieras (ITF)", rateNum := 3, rateDen := 1000, validTo := "2026-04-11", entity := some .company, statute := "Ley 3446 de 21.7.2006 arts. 2, 6 (as extended, FY 2023-2028): 0.30 % of the debits (withdrawals, payments and transfers) of accounts in foreign currency or in national currency with value maintenance, withheld by the bank; abrogated by Ley 1717 from 11.4.2026" } },
   { levy := { flow := .bankCredits, oecd := .other, tax := "Impuesto a las Transacciones Financieras (ITF)", rateNum := 3, rateDen := 1000, validTo := "2026-04-11", entity := some .company, statute := "Ley 3446 de 21.7.2006 arts. 2, 6 (as extended, FY 2023-2028): 0.30 % of the credits (deposits) of accounts in foreign currency or in national currency with value maintenance, withheld by the bank; abrogated by Ley 1717 from 11.4.2026" } }]

def family26 : Family := { fxFlowFamily name levies26 with name := name }
def notes26 (g : CanonGlobal) : List String := fxFlowNotes levies26 g

#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"flows\":{\"bankDebits\":1000000,\"bankCredits\":2000000,\"foreignCurrencyBp\":2500}}") == [750, 1500]
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"flows\":{\"bankDebits\":1000000,\"bankCredits\":2000000,\"foreignCurrencyBp\":2500}}") == [205, 410]
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"flows\":{\"bankDebits\":1000000,\"bankCredits\":2000000,\"foreignCurrencyBp\":2500},\"date\":\"2026-03-01\"}") == [750, 1500]
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"flows\":{\"bankDebits\":1000000,\"bankCredits\":2000000,\"foreignCurrencyBp\":2500},\"date\":\"2026-05-01\"}") == []
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"flows\":{\"bankDebits\":1000000,\"savingsDebits\":400000,\"bankCredits\":0,\"foreignCurrencyBp\":10000}}") == [1800, 0]
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"flows\":{\"bankDebits\":1000000,\"bankCredits\":2000000}}") == []
#guard (notes25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"flows\":{\"bankDebits\":1000000,\"bankCredits\":2000000}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"flows\":{\"bankDebits\":1000000,\"bankCredits\":2000000}}") == []
#guard (notes26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"flows\":{\"bankDebits\":1000000,\"bankCredits\":2000000}}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"flows\":{\"bankDebits\":1000000,\"foreignCurrencyBp\":10000}}") == [3000]
#guard (notes25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]},\"flows\":{\"bankDebits\":1000000,\"foreignCurrencyBp\":10000}}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"k4c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2025,\"company\":{\"turnover\":1000000,\"profit\":100000},\"flows\":{\"bankDebits\":1000000,\"savingsDebits\":400000,\"bankCredits\":0,\"foreignCurrencyBp\":5000}}") == [1500, 0]
#guard dues family25 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]}}") == []
#guard dues family25 (gl "{\"id\":\"k4c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2025,\"company\":{\"turnover\":1000000,\"profit\":100000}}") == []
#guard dues family26 (gl "{\"id\":\"k4\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"k4\",\"adults\":[{\"age\":40}]}}") == []
#guard dues family26 (gl "{\"id\":\"k4c\",\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":2026,\"company\":{\"turnover\":1000000,\"profit\":100000}}") == []

end BoGlobal.K4Attr13
