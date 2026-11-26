import TaxKernel.Global2

/-!
# MG 12: Taxe sur les contrats d'assurance (4400), generated (2026-11-23)

Kind `table_by_class`, input `records`. (B; 2026 unknown): Code des impôts (LFI 2024) arts. 02.05.01-02.06.12.
2025: Madagascar Code des impots as updated for the 2024 finance law (research src mg/rs/cgi2024.txt) arts. 02.05.01-02.06.12 read. The general stamp tariff (dimension, effects, receipts) is gone: arts. 02.05.02 to 02.05.05 (mode de perception, prohibitions, tarif des droits) are all marked Abroge. What remains of chapter 02.05 are delivery stamps (visas, firearm permit Ar 20 000) and, in chapter 02.06, the insurance contract tax (the only per-document tax on a policy): 4 % marine, river and air; fire 7 % for business property and 20 % other; 3 % life; 5 % life annuities; 4.5 % all other, on the premium and accessories; the tax is collected by the insurer. LF 2025 and LFR 2025/2026 (Loi 2026-004) were not read, so 2025 is and the 2026 status stays unknown. The insurance tax covers the registration of the contract (enregistrement gratis).
2026: Madagascar Code des impots as updated for the 2024 finance law (research src mg/rs/cgi2024.txt) arts. 02.05.01-02.06.12 read. The general stamp tariff (dimension, effects, receipts) is gone: arts. 02.05.02 to 02.05.05 (mode de perception, prohibitions, tarif des droits) are all marked Abroge. What remains of chapter 02.05 are delivery stamps (visas, firearm permit Ar 20 000) and, in chapter 02.06, the insurance contract tax (the only per-document tax on a policy): 4 % marine, river and air; fire 7 % for business property and 20 % other; 3 % life; 5 % life annuities; 4.5 % all other, on the premium and accessories; the tax is collected by the insurer. LF 2025 and LFR 2025/2026 (Loi 2026-004) were not read, so 2025 is and the 2026 status stays unknown. The insurance tax covers the registration of the contract (enregistrement gratis). The 2025 and 2026 finance laws were not read: no 2026 charge is computed.
Parameters:
* insurance contract tax: marine, river and air navigation risks: 4 (2025) -> None (2026, from 2026-01-01); Code des impôts art. 02.06.02 1
* insurance contract tax: fire, business property: 7 (2025) -> None (2026, from 2026-01-01); Code des impôts art. 02.06.02 2
* insurance contract tax: fire, other property: 20 (2025) -> None (2026, from 2026-01-01); Code des impôts art. 02.06.02 2
* insurance contract tax: life insurance and assimilated: 3 (2025) -> None (2026, from 2026-01-01); Code des impôts art. 02.06.02 3
* insurance contract tax: life annuities: 5 (2025) -> None (2026, from 2026-01-01); Code des impôts art. 02.06.02 4
* insurance contract tax: all other insurance: 4.5 (2025) -> None (2026, from 2026-01-01); Code des impôts art. 02.06.02 5
* : None (2025) -> None (2026); Code des impôts art. 02.06.02 (finance laws 2025-26 not read)

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace MgGlobal.K4Records12
open TaxKernel TaxKernel.Global

def name : String := "4400 Taxe sur les contrats d'assurance (W1)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def levies25 : List RecordLevy :=
  [{ list := .documents, oecd := .transactions, tax := "Taxe sur les contrats d'assurance", kinds := ["insurancePolicy"], conds := [.text "class" ["marine"]], rate := { bands := [{ rateNum := 1 }], rateDen := 25 }, statute := "Code des impôts art. 02.06.02 1: 4 % de la prime et accessoires (\"class\": \"marine\")" },
   { list := .documents, oecd := .transactions, tax := "Taxe sur les contrats d'assurance", kinds := ["insurancePolicy"], conds := [.text "class" ["fireBusiness"]], rate := { bands := [{ rateNum := 7 }], rateDen := 100 }, statute := "Code des impôts art. 02.06.02 2: 7 % de la prime et accessoires (\"class\": \"fireBusiness\")" },
   { list := .documents, oecd := .transactions, tax := "Taxe sur les contrats d'assurance", kinds := ["insurancePolicy"], conds := [.text "class" ["fireOther"]], rate := { bands := [{ rateNum := 1 }], rateDen := 5 }, statute := "Code des impôts art. 02.06.02 2: 20 % de la prime et accessoires (\"class\": \"fireOther\")" },
   { list := .documents, oecd := .transactions, tax := "Taxe sur les contrats d'assurance", kinds := ["insurancePolicy"], conds := [.text "class" ["life"]], rate := { bands := [{ rateNum := 3 }], rateDen := 100 }, statute := "Code des impôts art. 02.06.02 3: 3 % de la prime et accessoires (\"class\": \"life\")" },
   { list := .documents, oecd := .transactions, tax := "Taxe sur les contrats d'assurance", kinds := ["insurancePolicy"], conds := [.text "class" ["annuity"]], rate := { bands := [{ rateNum := 1 }], rateDen := 20 }, statute := "Code des impôts art. 02.06.02 4: 5 % de la prime et accessoires (\"class\": \"annuity\")" },
   { list := .documents, oecd := .transactions, tax := "Taxe sur les contrats d'assurance", kinds := ["insurancePolicy"], conds := [.text "class" ["other"]], rate := { bands := [{ rateNum := 9 }], rateDen := 200 }, statute := "Code des impôts art. 02.06.02 5: 4,5 % de la prime et accessoires (\"class\": \"other\")" }]
def levies26 : List RecordLevy :=
  [{ list := .documents, oecd := .transactions, tax := "Taxe sur les contrats d'assurance", kinds := ["insurancePolicy"], unpriced := some "the 2026 insurance contract tax (finance laws 2025 and 2026) was not read: 2026 not computed", statute := "Code des impôts art. 02.06.02 (finance laws 2025-26 not read)" }]

def family25 : Family := recordLevyFamily name levies25
def family26 : Family := recordLevyFamily name levies26
def notes25 (g : CanonGlobal) : List String := recordLevyNotes levies25 g
def notes26 (g : CanonGlobal) : List String := recordLevyNotes levies26 g

#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"insurancePolicy\",\"amount\":2000000,\"class\":\"marine\",\"date\":\"2025-03-01\"}]}") == [80000]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"insurancePolicy\",\"amount\":2000000,\"class\":\"fireBusiness\",\"date\":\"2025-03-01\"}]}") == [140000]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"insurancePolicy\",\"amount\":1000000,\"class\":\"fireOther\",\"date\":\"2025-03-01\"}]}") == [200000]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"insurancePolicy\",\"amount\":3000000,\"class\":\"life\",\"date\":\"2025-03-01\"}]}") == [90000]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"insurancePolicy\",\"amount\":3000000,\"class\":\"annuity\",\"date\":\"2025-03-01\"}]}") == [150000]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"insurancePolicy\",\"amount\":2000000,\"class\":\"other\",\"date\":\"2025-03-01\"}]}") == [90000]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}") == []
#guard (notes25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}")).length == 0
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}") == []
#guard (notes26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}")).length == 0

end MgGlobal.K4Records12
