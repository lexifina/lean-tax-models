import R4Common

/-! # AO 2025: Social (P3-P7; generated from specs/pkgs/ao.json)

INSS employer contribution (8 %) (Decreto Presidencial n.º 227/18 de 27 de Setembro art. 12.º n.º 1 (files.lex.ao gazette scan, OCR por) [text version: Decreto Presidencial n.º 227/18 as published in the Diário da República, I Série, 27 September 2018 (files.lex.ao gazette scan); no later rate decree located (flag)]): art. 12.º (Fixação e actualização da taxa contributiva) 1: 'A taxa contributiva é fixada em 8 % para a Entidade Empregadora e 3 % para o trabalhador, do total das remunerações' (no ceiling). -/

namespace AoGlobal
open TaxKernel TaxKernel.Global

def inss : Family :=
  R4.payrollCapFamily .sscEmployer "INSS employer contribution (8 %)" 800 (-1) "Decreto Presidencial n.º 227/18 de 27 de Setembro art. 12.º n.º 1 (files.lex.ao gazette scan, OCR por) [text version: Decreto Presidencial n.º 227/18 as published in the Diário da República, I Série, 27 September 2018 (files.lex.ao gazette scan); no later rate decree located (flag)]" (level := .social)

def inssT : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 1000000, employees := 1 } }
#guard ((inss.run [] inssT []).map (·.due)) == [80000]

def socialNotes (g : CanonGlobal) : List String :=
  []

end AoGlobal
