import TaxKernel.Global2

/-!
# SN 13: Droit de timbre des quittances (4400), generated (2026-11-23)

Kind `table_by_class`, input `records`. (A, extending K3): CGI janvier 2025 art. 516; Loi 2025-17 art. 9 (JO 7853, 2.10.2025).
2025: CGI annote Janvier 2025 (SN research src r5/cgi2025.txt) arts. 512-523 read: the stamp tariff is art. 516 (the brief's arts. 514-515 are scope and exemptions); Loi 2025-17 art. 9 (JO 7853, 2.10.2025) read: rewrites only the receipt stamp. Debtor bears the stamp (art. 520). Receipts: January 2025 text exempt to 100 000 F and 1 % of the whole payment above (any form of payment); from 2.10.2025 1 % on the whole cash payment, no threshold, non-cash payments out of scope. 2026 stamp articles unchanged by the PLF 2026 (R5). Bills (effets de commerce) pay the reduced dimension stamp of 1 000 F.
2026: CGI annote Janvier 2025 (SN research src r5/cgi2025.txt) arts. 512-523 read: the stamp tariff is art. 516 (the brief's arts. 514-515 are scope and exemptions); Loi 2025-17 art. 9 (JO 7853, 2.10.2025) read: rewrites only the receipt stamp. Debtor bears the stamp (art. 520). Receipts: January 2025 text exempt to 100 000 F and 1 % of the whole payment above (any form of payment); from 2.10.2025 1 % on the whole cash payment, no threshold, non-cash payments out of scope. 2026 stamp articles unchanged by the PLF 2026 (R5). Bills (effets de commerce) pay the reduced dimension stamp of 1 000 F. The 2026 receipt stamp (1 % of every cash payment) is SN 19 on "flows"."cashPayments".
Parameters:
* droit de timbre des quittances (CGI art. 516), per receipt before Loi 2025-17: 1 (2025) -> None (2026, from 2026-01-01); CGI art. 516 (January 2025 text)
* deposit receipt stamp, cash deposits at a bank, financial institution, securities broker or the Caisse des Dépôts (per receipt): {'fixed': 200} (2025) -> {'fixed': 200} (2026); CGI art. 516 (last paragraph, kept by Loi 2025-17 art. 9)
* timbre de dimension, up to 21 x 31, per sheet: {'fixed': 2000} (2025) -> {'fixed': 2000} (2026); CGI art. 516 (Timbre de dimension)
* timbre de dimension, above 21 x 31, per sheet: {'fixed': 6000} (2025) -> {'fixed': 6000} (2026); CGI art. 516 (Timbre de dimension)
* timbre de dimension on bills of exchange and promissory notes (per instrument): {'fixed': 1000} (2025) -> {'fixed': 1000} (2026); CGI art. 516
* stamp on cheque forms not crossed and non-transferable (per form): {'fixed': 25} (2025) -> {'fixed': 25} (2026); CGI art. 516 (Timbre des formules de chèques)
* stamp on bills of lading, per original (the captain's): {'fixed': 25000} (2025) -> {'fixed': 25000} (2026); CGI art. 516 (Timbre des connaissements)
* stamp on bills of lading, coastal trade Senegal to Senegal: {'fixed': 5000} (2025) -> {'fixed': 5000} (2026); CGI art. 516 (Timbre des connaissements)
* stamp on court and arbitral acts: departmental courts: {'fixed': 5000} (2025) -> {'fixed': 5000} (2026); CGI art. 516
* stamp on court and arbitral acts: regional courts and private arbitration: {'fixed': 10000} (2025) -> {'fixed': 10000} (2026); CGI art. 516
* stamp on court and arbitral acts: appeal courts: {'fixed': 15000} (2025) -> {'fixed': 15000} (2026); CGI art. 516
* stamp on court and arbitral acts: Supreme Court: {'fixed': 20000} (2025) -> {'fixed': 20000} (2026); CGI art. 516
* stamp on acts of the private State domain: {'fixed': 50000} (2025) -> {'fixed': 50000} (2026); CGI art. 516

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace SnGlobal.K3Records13
open TaxKernel TaxKernel.Global

def name : String := "4400 Droit de timbre des quittances (K3)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def levies25 : List RecordLevy :=
  [{ list := .documents, oecd := .transactions, tax := "Droit de timbre des quittances", kinds := ["receipt"], conds := [.textOr "class" ["payment"] "payment"], above := 100000, rate := { bands := [{ rateNum := 1 }], rateDen := 100 }, validTo := "2025-10-05", statute := "CGI art. 516 (édition DGID janvier 2025): quittances exemptes jusqu'à 100 000 F, 1 % du montant total du paiement au-delà, quel que soit le mode de paiement (receipts dated before 5.10.2025; from then Loi 2025-17 art. 9 on every cash payment: SN 19)" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les quittances de dépôt", kinds := ["receipt"], conds := [.text "class" ["depositReceipt"]], base := .none, fixed := 200, statute := "CGI art. 516: reçu d'un dépôt d'espèces auprès d'une banque, d'un établissement financier, d'un intermédiaire en bourse ou de la Caisse des Dépôts, 200 F (\"class\": \"depositReceipt\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre de dimension", kinds := ["contract", "lease", "powerOfAttorney"], conds := [.text "class" ["upTo21x31"]], base := .none, fixed := 2000, perSheet := true, statute := "CGI art. 516 (édition DGID janvier 2025): jusqu'au format 21 x 31 inclus, 2 000 F par feuille (\"class\": \"upTo21x31\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre de dimension", kinds := ["contract", "lease", "powerOfAttorney"], conds := [.text "class" ["above21x31"]], base := .none, fixed := 6000, perSheet := true, statute := "CGI art. 516 (édition DGID janvier 2025): au-dessus du format 21 x 31, 6 000 F par feuille (\"class\": \"above21x31\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les effets de commerce", kinds := ["bill"], base := .none, fixed := 1000, statute := "CGI art. 516 (édition DGID janvier 2025): droit réduit à 1 000 F pour les effets de commerce, quel que soit le format" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les formules de chèques", kinds := ["cheque"], base := .none, fixed := 25, statute := "CGI art. 516 (édition DGID janvier 2025): 25 F par formule" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les connaissements", kinds := ["other"], conds := [.text "class" ["billOfLading"]], base := .none, fixed := 25000, statute := "CGI art. 516 (édition DGID janvier 2025): 25 000 F pour un seul des quatre originaux (\"class\": \"billOfLading\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les connaissements", kinds := ["other"], conds := [.text "class" ["billOfLadingCoastal"]], base := .none, fixed := 5000, statute := "CGI art. 516 (édition DGID janvier 2025): 5 000 F, cabotage Sénégal-Sénégal (\"class\": \"billOfLadingCoastal\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les actes judiciaires et arbitraux", kinds := ["other"], conds := [.text "class" ["courtActDepartmental"]], base := .none, fixed := 5000, statute := "CGI art. 516: departmental courts, 5000 F (\"class\": \"courtActDepartmental\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les actes judiciaires et arbitraux", kinds := ["other"], conds := [.text "class" ["courtActRegional"]], base := .none, fixed := 10000, statute := "CGI art. 516: regional courts and private arbitration, 10000 F (\"class\": \"courtActRegional\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les actes judiciaires et arbitraux", kinds := ["other"], conds := [.text "class" ["courtActAppeal"]], base := .none, fixed := 15000, statute := "CGI art. 516: appeal courts, 15000 F (\"class\": \"courtActAppeal\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les actes judiciaires et arbitraux", kinds := ["other"], conds := [.text "class" ["courtActSupreme"]], base := .none, fixed := 20000, statute := "CGI art. 516: Supreme Court, 20000 F (\"class\": \"courtActSupreme\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les actes du domaine privé de l'État", kinds := ["other"], conds := [.text "class" ["stateDomainAct"]], base := .none, fixed := 50000, statute := "CGI art. 516 (édition DGID janvier 2025): actes de gestion du domaine privé non affecté de l'État, 50 000 F (\"class\": \"stateDomainAct\")" }]
def levies26 : List RecordLevy :=
  [{ list := .documents, oecd := .transactions, tax := "Droit de timbre sur les quittances de dépôt", kinds := ["receipt"], conds := [.text "class" ["depositReceipt"]], base := .none, fixed := 200, statute := "CGI art. 516: reçu d'un dépôt d'espèces auprès d'une banque, d'un établissement financier, d'un intermédiaire en bourse ou de la Caisse des Dépôts, 200 F (\"class\": \"depositReceipt\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre de dimension", kinds := ["contract", "lease", "powerOfAttorney"], conds := [.text "class" ["upTo21x31"]], base := .none, fixed := 2000, perSheet := true, statute := "CGI art. 516 (édition DGID janvier 2025): jusqu'au format 21 x 31 inclus, 2 000 F par feuille (\"class\": \"upTo21x31\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre de dimension", kinds := ["contract", "lease", "powerOfAttorney"], conds := [.text "class" ["above21x31"]], base := .none, fixed := 6000, perSheet := true, statute := "CGI art. 516 (édition DGID janvier 2025): au-dessus du format 21 x 31, 6 000 F par feuille (\"class\": \"above21x31\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les effets de commerce", kinds := ["bill"], base := .none, fixed := 1000, statute := "CGI art. 516 (édition DGID janvier 2025): droit réduit à 1 000 F pour les effets de commerce, quel que soit le format" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les formules de chèques", kinds := ["cheque"], base := .none, fixed := 25, statute := "CGI art. 516 (édition DGID janvier 2025): 25 F par formule" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les connaissements", kinds := ["other"], conds := [.text "class" ["billOfLading"]], base := .none, fixed := 25000, statute := "CGI art. 516 (édition DGID janvier 2025): 25 000 F pour un seul des quatre originaux (\"class\": \"billOfLading\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les connaissements", kinds := ["other"], conds := [.text "class" ["billOfLadingCoastal"]], base := .none, fixed := 5000, statute := "CGI art. 516 (édition DGID janvier 2025): 5 000 F, cabotage Sénégal-Sénégal (\"class\": \"billOfLadingCoastal\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les actes judiciaires et arbitraux", kinds := ["other"], conds := [.text "class" ["courtActDepartmental"]], base := .none, fixed := 5000, statute := "CGI art. 516: departmental courts, 5000 F (\"class\": \"courtActDepartmental\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les actes judiciaires et arbitraux", kinds := ["other"], conds := [.text "class" ["courtActRegional"]], base := .none, fixed := 10000, statute := "CGI art. 516: regional courts and private arbitration, 10000 F (\"class\": \"courtActRegional\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les actes judiciaires et arbitraux", kinds := ["other"], conds := [.text "class" ["courtActAppeal"]], base := .none, fixed := 15000, statute := "CGI art. 516: appeal courts, 15000 F (\"class\": \"courtActAppeal\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les actes judiciaires et arbitraux", kinds := ["other"], conds := [.text "class" ["courtActSupreme"]], base := .none, fixed := 20000, statute := "CGI art. 516: Supreme Court, 20000 F (\"class\": \"courtActSupreme\")" },
   { list := .documents, oecd := .transactions, tax := "Droit de timbre sur les actes du domaine privé de l'État", kinds := ["other"], conds := [.text "class" ["stateDomainAct"]], base := .none, fixed := 50000, statute := "CGI art. 516 (édition DGID janvier 2025): actes de gestion du domaine privé non affecté de l'État, 50 000 F (\"class\": \"stateDomainAct\")" }]

def family25 : Family := recordLevyFamily name levies25
def family26 : Family := recordLevyFamily name levies26
def notes25 (g : CanonGlobal) : List String := recordLevyNotes levies25 g
def notes26 (g : CanonGlobal) : List String := recordLevyNotes levies26 g

#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"amount\":250000,\"paymentMethod\":\"cash\",\"date\":\"2025-03-01\"}]}") == [2500]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"amount\":90000,\"paymentMethod\":\"cash\",\"date\":\"2025-03-01\"}]}") == []
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"amount\":250000,\"paymentMethod\":\"transfer\",\"date\":\"2025-03-01\"}]}") == [2500]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"amount\":250000,\"class\":\"depositReceipt\",\"date\":\"2025-03-01\"}]}") == [200]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"amount\":250000,\"paymentMethod\":\"cash\",\"date\":\"2025-11-01\"}]}") == []
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"class\":\"depositReceipt\",\"amount\":500000,\"count\":2,\"date\":\"2025-03-01\"}]}") == [400]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"contract\",\"class\":\"upTo21x31\",\"sheets\":3,\"date\":\"2025-03-01\"}]}") == [6000]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"lease\",\"class\":\"above21x31\",\"sheets\":2,\"count\":2,\"date\":\"2025-03-01\"}]}") == [24000]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"bill\",\"amount\":5000000,\"count\":2,\"date\":\"2025-03-01\"}]}") == [2000]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"cheque\",\"count\":10,\"date\":\"2025-03-01\"}]}") == [250]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"billOfLading\",\"date\":\"2025-03-01\"}]}") == [25000]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"billOfLadingCoastal\",\"date\":\"2025-03-01\"}]}") == [5000]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"courtActDepartmental\",\"date\":\"2025-03-01\"}]}") == [5000]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"courtActRegional\",\"count\":2,\"date\":\"2025-03-01\"}]}") == [20000]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"courtActAppeal\",\"date\":\"2025-03-01\"}]}") == [15000]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"courtActSupreme\",\"date\":\"2025-03-01\"}]}") == [20000]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"stateDomainAct\",\"date\":\"2025-03-01\"}]}") == [50000]
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}") == []
#guard (notes25 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}")).length == 0
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"receipt\",\"class\":\"depositReceipt\",\"amount\":500000,\"count\":2,\"date\":\"2026-03-01\"}]}") == [400]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"contract\",\"class\":\"upTo21x31\",\"sheets\":3,\"date\":\"2026-03-01\"}]}") == [6000]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"lease\",\"class\":\"above21x31\",\"sheets\":2,\"count\":2,\"date\":\"2026-03-01\"}]}") == [24000]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"bill\",\"amount\":5000000,\"count\":2,\"date\":\"2026-03-01\"}]}") == [2000]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"cheque\",\"count\":10,\"date\":\"2026-03-01\"}]}") == [250]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"billOfLading\",\"date\":\"2026-03-01\"}]}") == [25000]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"billOfLadingCoastal\",\"date\":\"2026-03-01\"}]}") == [5000]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"courtActDepartmental\",\"date\":\"2026-03-01\"}]}") == [5000]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"courtActRegional\",\"count\":2,\"date\":\"2026-03-01\"}]}") == [20000]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"courtActAppeal\",\"date\":\"2026-03-01\"}]}") == [15000]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"courtActSupreme\",\"date\":\"2026-03-01\"}]}") == [20000]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[{\"kind\":\"other\",\"class\":\"stateDomainAct\",\"date\":\"2026-03-01\"}]}") == [50000]
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}") == []
#guard (notes26 (gl "{\"id\":\"z1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"z1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"documents\":[]}")).length == 0

end SnGlobal.K3Records13
