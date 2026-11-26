import TaxKernel.Global2

/-! # ML: prélèvements spécifiques of Ordonnance n° 2025-008/PT-RM du 7.2.2025, kernel 2.14.0 payment flows

Kernel maintainer K1, 2026-11-23 (ML 2025-FIX-3). Ord. 2025-008 "portant création du Fonds de soutien aux projets
d'infrastructures de base et de développement social", JO 2025-03 of 7.2.2025 pp. 91-92 (the issue of Ord. 2025-007;
):

* art. 4: "Les prélèvements spécifiques s'appliquent à tous les rechargements de crédits de téléphone et aux factures
  des abonnements et des consommations téléphoniques et internet ainsi qu'aux opérations de retrait d'argent via le
  mobile money";
* art. 5: base = the face value of the top-up, the amount of the subscription and usage bill, the amount withdrawn;
* art. 6: "10% pour les rechargements de crédits de téléphone et le montant des factures des abonnements et des
  consommations téléphoniques et internet ; 1% pour les opérations de retrait sur mobile money, indépendamment de la
  facturation ou non du service commercial de retrait";
* art. 7: collected from consumers by the operators; art. 9: rates revisable by decree; art. 10: a decree fixes the
  duration (none found's complete screen of the JO 2025-26, which shows no amendment or repeal).

The ordinance sets no other date: from 7.2.2025, its signature and JO date (as Ord. 2025-007, MlGlobal.ord2025_007).
Inputs (`"flows"`): `airtime`, `telecomBills` (10 %, heading 5120 specific services) and `mobileMoneyWithdrawals`
(1 %, heading 4400); an undated 2025 line pays 328/365 of the year's flow; all of 2026. -/

namespace MlGlobal.Flows
open TaxKernel TaxKernel.Global

def name : String := "5120 Prélèvements spécifiques (Ord. 2025-008: téléphonie, internet, retraits mobile money)"

def ord008 : String := "2025-02-07"

def st (s : String) : String :=
  "Ordonnance n° 2025-008/PT-RM du 7.2.2025 (JO 2025-03 pp. 91-92) arts. 4-6, from 7.2.2025: " ++ s

def levies : List FlowLevy :=
  [{ flow := .airtime, oecd := .goodsOther, tax := "Prélèvement spécifique téléphonie et internet (rechargements de crédit, 10 %)",
     rateNum := 10, rateDen := 100, validFrom := ord008, statute := st "10 % of the face value of each top-up" },
   { flow := .telecomBills, oecd := .goodsOther, tax := "Prélèvement spécifique téléphonie et internet (factures, 10 %)",
     rateNum := 10, rateDen := 100, validFrom := ord008, statute := st "10 % of subscription and usage bills (telephone, internet)" },
   { flow := .mobileMoneyWithdrawals, oecd := .transactions, tax := "Prélèvement spécifique retraits mobile money (1 %)",
     rateNum := 1, rateDen := 100, validFrom := ord008, statute := st "1 % of each mobile-money withdrawal" }]

def family : Family := flowFamily name levies

def notes (g : CanonGlobal) : List String := flowNotes levies g

def t (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def hh (y : Nat) (flows : String) : CanonGlobal :=
  t ("{\"id\":\"h\",\"year\":" ++ toString y ++ ",\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40}]}" ++
     (if flows == "" then "" else ",\"flows\":" ++ flows) ++ "}")
def dues (g : CanonGlobal) : List Int := (family.run [] g []).map (·.due)
-- 2026: 10 % of 73 000 airtime and 120 000 bills, 1 % of 365 000 withdrawn
#guard dues (hh 2026 "{\"airtime\":73000,\"telecomBills\":120000,\"mobileMoneyWithdrawals\":365000}") == [7300, 12000, 3650]
-- 2025: from 7.2.2025, 328/365 of each annual flow
#guard dues (hh 2025 "{\"airtime\":73000,\"mobileMoneyWithdrawals\":365000}") == [6560, 3280]
#guard dues (hh 2024 "{\"airtime\":73000}") == []
#guard dues (hh 2025 "") == []
#guard (notes (hh 2025 "")).length == 3
#guard (notes (hh 2024 "")).length == 0

end MlGlobal.Flows
