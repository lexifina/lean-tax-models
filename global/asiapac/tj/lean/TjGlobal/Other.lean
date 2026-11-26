import TjGlobal.Pit

/-!
# Tajikistan 2025: other taxes and cited absences (P7)

Generated from the R3 registry for every P3-P7 heading that no other family file models, cites or
lists: a cited absence where the registry records the tax as not levied, a C entry (not modelled) where it is levied.
-/

namespace TjGlobal.Other
open TaxKernel TaxKernel.Global

def families : List Family := []

def absent : List Absent :=
  [{ oecd := .payroll, why := "Payroll taxes: not levied in 2025: Кодекси андози ҶТ (2022) моддаи 8 қ. 2 and моддаи 24 (closed list: national taxes 1)-6) income, VAT, excise, natural resources, social tax, sales tax on primary aluminium; local: property tax), моддаи 25 (special regimes): \"Ба ҳеҷ шахс наметавонад уҳдадории пардохти андоз, ки мутобиқи Кодекси мазкур муқаррар нашудааст ... вогузор карда шавад.\" (andoz.tj Tax Code edition 14.05.2025, copy of 2025-06-13, in force in 2025; the 17.12.2025 edition is identical for arts 8, 24, 25)" },
   { oecd := .wealth, why := "Net wealth tax: not levied in 2025: Кодекси андози ҶТ (2022) моддаи 8 қ. 2 and моддаи 24 (closed list: national taxes 1)-6) income, VAT, excise, natural resources, social tax, sales tax on primary aluminium; local: property tax), моддаи 25 (special regimes): \"Ба ҳеҷ шахс наметавонад уҳдадории пардохти андоз, ки мутобиқи Кодекси мазкур муқаррар нашудааст ... вогузор карда шавад.\" (andoz.tj Tax Code edition 14.05.2025, copy of 2025-06-13, in force in 2025; the 17.12.2025 edition is identical for arts 8, 24, 25)" },
   { oecd := .estate, why := "Inheritance, estate and gift taxes: not levied in 2025: Кодекси андози ҶТ (2022) моддаи 8 қ. 2 and моддаи 24 (closed list: national taxes 1)-6) income, VAT, excise, natural resources, social tax, sales tax on primary aluminium; local: property tax), моддаи 25 (special regimes): \"Ба ҳеҷ шахс наметавонад уҳдадории пардохти андоз, ки мутобиқи Кодекси мазкур муқаррар нашудааст ... вогузор карда шавад.\" (andoz.tj Tax Code edition 14.05.2025, copy of 2025-06-13, in force in 2025; the 17.12.2025 edition is identical for arts 8, 24, 25)" }]

def notes : List String := ["TJ P7: 3 cited absences, 1 levied taxes not modelled", "TJ 4400: securities transaction tax not levied in 2025 (Кодекси андози ҶТ (2022) моддаи 8 қ. 2 and моддаи 24, closed list of taxes); the 4400 state duty on notarised transfers of property is levied and not modelled"]

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []

#guard absent.length == 3
#guard absent.all (fun a => (a.why.splitOn "andoz.tj Tax Code edition 14.05.2025").length == 2)
#guard notes.length == 2

end TjGlobal.Other
