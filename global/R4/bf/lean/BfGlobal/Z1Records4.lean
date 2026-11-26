import TaxKernel.Global2

/-!
# BF 4: Droit de timbre (4400), generated (2026-11-23)

Kind `table_by_class`, input `records`. official CGI 2023 arts. 505-525; LF 2026 art. 26 (art. 520).
2025: official DGI CGI 2023 (updated to LF 2023; research src bf/rs/cgi2023.txt) arts. 505-525 read. R5 screened LF 2025 and LF 2026 (among the stamp articles only art. 520 is amended, by LF 2026 art. 26) but the LF 2024 and LFR 2025 texts were not read, so the tariff is. Dimension stamp 400 F per A4 sheet, 800 F above A4 (art. 509); bills 3 F per 1 000 F or part (art. 510); cheques and transfer orders exempt from the bill stamp, cheque forms 25 F each borne by the requester (art. 521); receipts borne by the debtor (art. 519): bands, no stamp below 1 000 F; art. 520 exempts receipts for sums paid by cheque, bank or postal transfer, salary receipts, public accountants. LF 2026 art. 26 rewrites art. 520 and adds receipts of deposits or payments made by electronic money from 1.1.2026.
2026: official DGI CGI 2023 (updated to LF 2023; research src bf/rs/cgi2023.txt) arts. 505-525 read. R5 screened LF 2025 and LF 2026 (among the stamp articles only art. 520 is amended, by LF 2026 art. 26) but the LF 2024 and LFR 2025 texts were not read, so the tariff is. Dimension stamp 400 F per A4 sheet, 800 F above A4 (art. 509); bills 3 F per 1 000 F or part (art. 510); cheques and transfer orders exempt from the bill stamp, cheque forms 25 F each borne by the requester (art. 521); receipts borne by the debtor (art. 519): bands, no stamp below 1 000 F; art. 520 exempts receipts for sums paid by cheque, bank or postal transfer, salary receipts, public accountants. LF 2026 art. 26 rewrites art. 520 and adds receipts of deposits or payments made by electronic money from 1.1.2026.
Parameters:
* timbre de dimension, A4 sheet: {'fixed': 400} (2025) -> {'fixed': 400} (2026); CGI art. 509
* timbre de dimension, sheet above A4: {'fixed': 800} (2025) -> {'fixed': 800} (2026); CGI art. 509
* timbre proportionnel on bills of exchange, notes and orders: 0.3 (2025) -> 0.3 (2026); CGI art. 510
* receipt stamp bands, sum receipted up to 50 000 F (the debtor bears it), 2025: {'bands': [[999, 0, 0], [5000, 0, 30], [10000, 0, 50], [50000, 0, 100]], 'whole': True} (2025) -> {'bands': [[999, 0, 0], [5000, 0, 30], [10000, 0, 50], [50000, 0, 100]], 'whole': True} (2026); CGI art. 519 s. 1
* receipt stamp bands, sum receipted up to 50 000 F, 2026 (electronic-money receipts exempt, LF 2026 art. 26): {'bands': [[999, 0, 0], [5000, 0, 30], [10000, 0, 50], [50000, 0, 100]], 'whole': True} (2025) -> {'bands': [[999, 0, 0], [5000, 0, 30], [10000, 0, 50], [50000, 0, 100]], 'whole': True} (2026); CGI art. 519 s. 1, art. 520 (LF 2026 art. 26)
* stamp on a receipt of a cash deposit at a bank, financial institution or securities broker: {'fixed': 50} (2025) -> {'fixed': 50} (2026); CGI art. 519 s. 2
* : None (2025) -> None (2026); CGI art. 519 s. 1
* cheque forms (not crossed and non-endorsable), per form, borne by the requester: {'fixed': 25} (2025) -> {'fixed': 25} (2026); CGI art. 521
* contracts of transport (waybills: road, rail, river, air), per consignment note: {'fixed': 500} (2025) -> {'fixed': 500} (2026); CGI art. 522
* act stamp: petitions and requests to administrations, per document: {'fixed': 200} (2025) -> {'fixed': 200} (2026); CGI art. 525
* act stamp: tender memoranda over 25 000 F, credit sales of vehicles with pledge, tax certificates: {'fixed': 500} (2025) -> {'fixed': 500} (2026); CGI art. 525
* act stamp: driving licences: {'fixed': 1000} (2025) -> {'fixed': 1000} (2026); CGI art. 525

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace BfGlobal.Z1Records4
open TaxKernel TaxKernel.Global

def name : String := "4400 Droit de timbre (Z1)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def levies25 : List RecordLevy :=
  [{ list := .documents, oecd := .transactions, tax := "Droit de timbre de dimension", kinds := ["contract", "lease", "powerOfAttorney"], conds := [.text "class" ["A4"]], base := .none, fixed := 400, perSheet := true, statute := "CGI art. 509: 400 F CFA par feuille de papier A4 (\"class\": \"A4\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre de dimension", kinds := ["contract", "lease", "powerOfAttorney"], conds := [.text "class" ["aboveA4"]], base := .none, fixed := 800, perSheet := true, statute := "CGI art. 509: 800 F CFA par feuille d'un format supérieur au A4 (\"class\": \"aboveA4\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les effets de commerce", kinds := ["bill"], rate := { bands := [{ rateNum := 3 }], rateDen := 1000 }, statute := "CGI art. 510 s. 1: 3 F pour 1 000 F ou fraction de 1 000 F (0,3 %)" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre de quittance", kinds := ["receipt"], conds := [.atMost "amount" 50000, .text "paymentMethod" ["cash", "card", "mobileMoney", "other"], .textOr "class" ["ordinary"] "ordinary", .textOr "counterparty" ["individual", "company", "bank", "nonResident", "other"] "company"], rate := { bands := [{ upTo := 999 }, { upTo := 5000, fixed := 30 }, { upTo := 10000, fixed := 50 }, { upTo := 50000, fixed := 100 }], rateDen := 1, whole := true }, statute := "CGI art. 519 s. 1: 30 F de 1 000 à 5 000 F, 50 F de 5 001 à 10 000 F, 100 F de 10 001 à 50 000 F; sans droit en dessous de 1 000 F" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre (reçu de dépôt)", kinds := ["receipt"], conds := [.text "class" ["depositReceipt"]], base := .none, fixed := 50, statute := "CGI art. 519 s. 2: 50 F CFA pour les reçus constatant un dépôt d'espèces (\"class\": \"depositReceipt\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre de quittance", kinds := ["receipt"], conds := [.above "amount" 50000, .textOr "class" ["ordinary"] "ordinary", .textOr "counterparty" ["individual", "company", "bank", "nonResident", "other"] "company"], unpriced := some "the receipt stamp above 50 000 F (art. 519: 50 F per 50 000 F fraction in addition) was not read as a computable rule: not computed", statute := "CGI art. 519 s. 1" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les formules de chèques", kinds := ["cheque"], conds := [.textOr "role" ["holder"] "issuer"], base := .none, fixed := 25, statute := "CGI art. 521: 25 F CFA pour chaque formule, à la charge du demandeur" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les lettres de voiture", kinds := ["other"], conds := [.text "class" ["waybill"]], base := .none, fixed := 500, statute := "CGI art. 522: 500 F CFA par lettre de voiture, quel que soit le format (\"class\": \"waybill\")" },
   { list := .documents, oecd := .transactions, tax := "Droit d'acte", kinds := ["other"], conds := [.text "class" ["petition"]], base := .none, fixed := 200, statute := "CGI art. 525: 200 F CFA (\"class\": \"petition\")" },
   { list := .documents, oecd := .transactions, tax := "Droit d'acte", kinds := ["other"], conds := [.text "class" ["tender", "vehicleCreditSale", "taxCertificate"]], base := .none, fixed := 500, statute := "CGI art. 525: 500 F CFA (\"class\": \"tender\", \"vehicleCreditSale\" or \"taxCertificate\")" },
   { list := .documents, oecd := .transactions, tax := "Droit d'acte", kinds := ["other"], conds := [.text "class" ["drivingLicence"]], base := .none, fixed := 1000, statute := "CGI art. 525: 1 000 F CFA (\"class\": \"drivingLicence\")" }]
def levies26 : List RecordLevy :=
  [{ list := .documents, oecd := .transactions, tax := "Droit de timbre de dimension", kinds := ["contract", "lease", "powerOfAttorney"], conds := [.text "class" ["A4"]], base := .none, fixed := 400, perSheet := true, statute := "CGI art. 509: 400 F CFA par feuille de papier A4 (\"class\": \"A4\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre de dimension", kinds := ["contract", "lease", "powerOfAttorney"], conds := [.text "class" ["aboveA4"]], base := .none, fixed := 800, perSheet := true, statute := "CGI art. 509: 800 F CFA par feuille d'un format supérieur au A4 (\"class\": \"aboveA4\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les effets de commerce", kinds := ["bill"], rate := { bands := [{ rateNum := 3 }], rateDen := 1000 }, statute := "CGI art. 510 s. 1: 3 F pour 1 000 F ou fraction de 1 000 F (0,3 %)" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre de quittance", kinds := ["receipt"], conds := [.atMost "amount" 50000, .text "paymentMethod" ["cash", "card", "other"], .textOr "class" ["ordinary"] "ordinary", .textOr "counterparty" ["individual", "company", "bank", "nonResident", "other"] "company"], rate := { bands := [{ upTo := 999 }, { upTo := 5000, fixed := 30 }, { upTo := 10000, fixed := 50 }, { upTo := 50000, fixed := 100 }], rateDen := 1, whole := true }, statute := "CGI art. 519 s. 1 et art. 520 réécrit par la LF 2026 art. 26: les reçus de dépôt ou paiement par monnaie électronique sont exemptés" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre (reçu de dépôt)", kinds := ["receipt"], conds := [.text "class" ["depositReceipt"]], base := .none, fixed := 50, statute := "CGI art. 519 s. 2: 50 F CFA pour les reçus constatant un dépôt d'espèces (\"class\": \"depositReceipt\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre de quittance", kinds := ["receipt"], conds := [.above "amount" 50000, .textOr "class" ["ordinary"] "ordinary", .textOr "counterparty" ["individual", "company", "bank", "nonResident", "other"] "company"], unpriced := some "the receipt stamp above 50 000 F (art. 519: 50 F per 50 000 F fraction in addition) was not read as a computable rule: not computed", statute := "CGI art. 519 s. 1" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les formules de chèques", kinds := ["cheque"], conds := [.textOr "role" ["holder"] "issuer"], base := .none, fixed := 25, statute := "CGI art. 521: 25 F CFA pour chaque formule, à la charge du demandeur" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les lettres de voiture", kinds := ["other"], conds := [.text "class" ["waybill"]], base := .none, fixed := 500, statute := "CGI art. 522: 500 F CFA par lettre de voiture, quel que soit le format (\"class\": \"waybill\")" },
   { list := .documents, oecd := .transactions, tax := "Droit d'acte", kinds := ["other"], conds := [.text "class" ["petition"]], base := .none, fixed := 200, statute := "CGI art. 525: 200 F CFA (\"class\": \"petition\")" },
   { list := .documents, oecd := .transactions, tax := "Droit d'acte", kinds := ["other"], conds := [.text "class" ["tender", "vehicleCreditSale", "taxCertificate"]], base := .none, fixed := 500, statute := "CGI art. 525: 500 F CFA (\"class\": \"tender\", \"vehicleCreditSale\" or \"taxCertificate\")" },
   { list := .documents, oecd := .transactions, tax := "Droit d'acte", kinds := ["other"], conds := [.text "class" ["drivingLicence"]], base := .none, fixed := 1000, statute := "CGI art. 525: 1 000 F CFA (\"class\": \"drivingLicence\")" }]

def family25 : Family := recordLevyFamily name levies25
def family26 : Family := recordLevyFamily name levies26
def notes25 (g : CanonGlobal) : List String := recordLevyNotes levies25 g
def notes26 (g : CanonGlobal) : List String := recordLevyNotes levies26 g

#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"contract\",\"class\":\"A4\",\"sheets\":3,\"date\":\"2025-03-01\"}]}") == [1200]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"lease\",\"class\":\"aboveA4\",\"sheets\":2,\"count\":2,\"date\":\"2025-03-01\"}]}") == [3200]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"bill\",\"amount\":2000000,\"date\":\"2025-03-01\"}]}") == [6000]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"amount\":7000,\"paymentMethod\":\"cash\",\"date\":\"2025-03-01\"}]}") == [50]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"amount\":700,\"paymentMethod\":\"cash\",\"date\":\"2025-03-01\"}]}") == [0]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"amount\":20000,\"paymentMethod\":\"mobileMoney\",\"date\":\"2025-03-01\"}]}") == [100]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"amount\":20000,\"paymentMethod\":\"cheque\",\"date\":\"2025-03-01\"}]}") == []
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"amount\":20000,\"paymentMethod\":\"cash\",\"counterparty\":\"state\",\"date\":\"2025-03-01\"}]}") == []
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"class\":\"depositReceipt\",\"amount\":300000,\"count\":2,\"date\":\"2025-03-01\"}]}") == [100]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"cheque\",\"role\":\"holder\",\"count\":10,\"date\":\"2025-03-01\"}]}") == [250]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"waybill\",\"count\":3,\"date\":\"2025-03-01\"}]}") == [1500]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"petition\",\"date\":\"2025-03-01\"}]}") == [200]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"taxCertificate\",\"count\":2,\"date\":\"2025-03-01\"}]}") == [1000]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"drivingLicence\",\"date\":\"2025-03-01\"}]}") == [1000]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}") == []
#guard (notes25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}")).length == 0
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"contract\",\"class\":\"A4\",\"sheets\":3,\"date\":\"2026-03-01\"}]}") == [1200]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"lease\",\"class\":\"aboveA4\",\"sheets\":2,\"count\":2,\"date\":\"2026-03-01\"}]}") == [3200]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"bill\",\"amount\":2000000,\"date\":\"2026-03-01\"}]}") == [6000]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"amount\":7000,\"paymentMethod\":\"cash\",\"date\":\"2026-03-01\"}]}") == [50]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"amount\":20000,\"paymentMethod\":\"mobileMoney\",\"date\":\"2026-03-01\"}]}") == []
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"class\":\"depositReceipt\",\"amount\":300000,\"count\":2,\"date\":\"2026-03-01\"}]}") == [100]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"cheque\",\"role\":\"holder\",\"count\":10,\"date\":\"2026-03-01\"}]}") == [250]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"waybill\",\"count\":3,\"date\":\"2026-03-01\"}]}") == [1500]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"petition\",\"date\":\"2026-03-01\"}]}") == [200]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"taxCertificate\",\"count\":2,\"date\":\"2026-03-01\"}]}") == [1000]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"drivingLicence\",\"date\":\"2026-03-01\"}]}") == [1000]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}") == []
#guard (notes26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}")).length == 0

end BfGlobal.Z1Records4
