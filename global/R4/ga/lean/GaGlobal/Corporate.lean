import R4Common
import TaxKernel.Global2.WhtState
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Gabon 2025: corporate income tax (1200) and withholding on payments abroad

Source: CGI 2025 (`world/B08-central-africa-fr/ga/law/cgi2025.txt`).

* **IS** art. 16 (LF 2022): "le bénéfice imposable est arrondi au millier FCFA inférieur. Le taux est fixé à 30 %. Ce
  taux est porté à 35 % pour les entreprises du secteur pétrolier et minier."
* **IMF** art. 24 (LF 2024, LF 2025): "ne peut être inférieur à l'impôt minimum forfaitaire qui résulterait de
  l'application du taux de 1 % à la base de référence … ou à la somme de 500.000 FCFA correspondant au minimum de
  perception" (base, art. 25: the turnover).
* **Déficits** art. 11-IV: carried forward "jusqu'au cinquième exercice qui suit l'exercice déficitaire".
* **RCM** art. 109: "un prélèvement libératoire dont le taux est fixé à 20 %"; the revenues of "créances, dépôts et
  cautionnement" of persons not domiciled in Gabon: "un prélèvement dont le taux est de 20 %"; art. 116: companies 20 %.
* **Non-residents** art. 206 (LF 2024): fees, royalties, "prestations de toute nature" and interest in professional
  receipts: "Le taux de la retenue à la source est fixé à 25 % du montant brut des sommes versées hors taxe".
-/

namespace GaGlobal
open TaxKernel TaxKernel.Global

def isOf (co : Company) : CorpRegime :=
  { name := "Impôt sur les sociétés", sched := Schedule.flat (if co.flags.contains "petroleumMining" then 3500 else 3000) }

def imf : R4.MinTax := { bp := 100, floor := 500000 }

def retenues : Wht :=
  { name := "Retenue à la source (non-résidents)",
    rules := [{ kind := .dividend, rateBp := 2000, statute := "CGI art. 109, 116 (20 %)" },
              { kind := .interest, rateBp := 2000, statute := "CGI art. 109 al. 2 (20 %, non-domiciled)" },
              { kind := .royalty, rateBp := 2500, statute := "CGI art. 206 b) (25 % of the gross)" },
              { kind := .services, rateBp := 2500, statute := "CGI art. 206 a), c) (25 % of the gross)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem retenues_valid : TaxKernel.Global.Wht.wf retenues = true := by decide

/-- CGI art. 25: « La base ainsi obtenue est arrondie au millier FCFA inférieur. »
Only the IMF turnover base is rounded here; the original company remains available
to every other family. Art. 24: « taux de 1 % » and « 500.000 FCFA » minimum.
The 2026 corporate family reuses this definition; LF/LFR 2026 leave arts. 24-25 unchanged. -/
def imfCompany (co : Company) : Company :=
  { co with turnover := toMultiple .down 1000 (pos co.turnover) }

/-- CGI art. 206(d): « à l'exclusion des revenus des obligations visées à l'article 102 »;
« lorsqu'ils figurent dans les recettes professionnelles du bénéficiaire »; recipient
« n'[a] pas au Gabon une installation professionnelle permanente ». All three payment
facts must be explicit. `toCompany` alone establishes none of these conditions.
2025 DGI CGI; 2026 professional-interest rate and scope require reconciliation; source hashes and conditions:
global/owners/GA/REFEREE_NOTES.md. These are caller-supplied legal facts. -/
def professionalInterest206 (g : CanonGlobal) (i : Nat) : Bool :=
  let cj := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok c => c | .error _ => Lean.Json.null
  let pj := (TaxKernel.K.«paymentsAbroad».arr cj).toList.getD i Lean.Json.null
  TaxKernel.K.«professionalReceipt».optBool pj == some true &&
    TaxKernel.K.«article102Bond».optBool pj == some false &&
    TaxKernel.K.«permanentEstablishmentInGabon».optBool pj == some false

/-- The existing payment fact certifies an installation professionnelle permanente in Gabon. -/
def professionalInstallation206 (g : CanonGlobal) (i : Nat) : Bool :=
  let cj := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok c => c | .error _ => Lean.Json.null
  let pj := (TaxKernel.K.«paymentsAbroad».arr cj).toList.getD i Lean.Json.null
  TaxKernel.K.«permanentEstablishmentInGabon».optBool pj == some true

/-- Professional non-bond interest to a recipient with a Gabon installation:
the applicable tax is not determined from these facts. -/
def professionalInterestWithInstallation (g : CanonGlobal) (i : Nat) : Bool :=
  let cj := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok c => c | .error _ => Lean.Json.null
  let pj := (TaxKernel.K.«paymentsAbroad».arr cj).toList.getD i Lean.Json.null
  TaxKernel.K.«professionalReceipt».optBool pj == some true &&
    TaxKernel.K.«article102Bond».optBool pj == some false &&
    TaxKernel.K.«permanentEstablishmentInGabon».optBool pj == some true

/-- Art. 206: « 25 % du montant brut des sommes versées hors taxe sur le chiffre d'affaires ».
The ordinary capital-income branch remains unchanged when this scope is not established. -/
def retenuesCharges (g : CanonGlobal) : List Charge :=
  (g.company.paymentsAbroad.zipIdx.filter fun (p, i) =>
    !((g.year == 2025 && (p.kind == .services || p.kind == .royalty) &&
       professionalInstallation206 g i) ||
      (g.year == 2026 && p.kind == .interest && professionalInterest206 g i) ||
      ((g.year == 2025 || g.year == 2026) && p.kind == .interest &&
       professionalInterestWithInstallation g i))).map fun (p, i) =>
    if p.kind == .interest && professionalInterest206 g i then
      let w : Wht := { retenues with rules := [
        { kind := .interest, rateBp := 2500,
          statute := "CGI art. 206 d) (25 %; professional fixed-income receipts, excluding art. 102 bonds; no permanent professional establishment in Gabon)" }] }
      w.chargeOf p i
    else retenues.chargeOf p i

/-- CGI 26: « au titre des deux premiers exercices en cas de déficit, les
sociétés ou personnes morales nouvellement immatriculées ». The field is the
ordinal fiscal period after registration, not a calendar year. To avoid inferring
a deficit from taxable income clamped to zero, require a negative accounting
result and a negative pre-loss tax result. CGI 2025; LF/LFR 2026 do not amend
the provision. Broader article 26 exemptions remain unmodelled. -/
def imfRegistrationLossExempt (g : CanonGlobal) : Bool :=
  let cj := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok c => c | .error _ => Lean.Json.null
  let registeredPeriod := match cj.getObjVal? TaxKernel.K.«gaRegisteredFiscalPeriod».name with
    | .ok (.num n) => n.exponent == 0 && (n.mantissa == 1 || n.mantissa == 2)
    | _ => false
  registeredPeriod && g.company.profit < 0 && (isOf g.company).beforeLosses g.company < 0

/-- Article 26 removes only the minimum; regular corporate tax remains. -/
def imfFor (g : CanonGlobal) : R4.MinTax :=
  if imfRegistrationLossExempt g then {} else imf

def corporate : Family :=
  { name := "1200 impôt sur les sociétés", covers := [.cit],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      [R4.citCharge (isOf g.company) (imfFor g) (imfCompany g.company)
        (if imfRegistrationLossExempt g then
          "CGI art. 16 (30 %; 35 % oil and mining); art. 26 (newly registered legal person, first two fiscal periods with deficit: exempt from minimum corporate tax)"
        else "CGI art. 16 (30 %; 35 % oil and mining; base rounded down to 1 000 F), art. 24-25 (IMF 1 %, at least 500 000 F)") (step := 1000)]
      ++ retenuesCharges g }

def corporateNotes (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  (if g.company.lossesForward ≠ 0 then ["CGI art. 11-IV: losses carry forward 5 years; their age is not an input"] else []) ++
  (if g.year == 2025 && (g.company.paymentsAbroad.zipIdx.any fun (p, i) =>
      (p.kind == .services || p.kind == .royalty) && professionalInstallation206 g i) then
    ["CGI art. 206: permanent professional installation: other taxation not modelled"] else []) ++
  (if g.year == 2026 && (g.company.paymentsAbroad.any fun p => p.kind == .services || p.kind == .royalty) then
    ["2026 article 206 rate and installation scope require source reconciliation"] else []) ++
  (if g.year == 2026 then
    (g.company.paymentsAbroad.zipIdx.filter fun (p, i) =>
      p.kind == .interest && professionalInterest206 g i).map fun (p, i) =>
        s!"{(if p.toCompany then Oecd.cit else Oecd.pit).code} withholding on payment {i + 1} (interest): 2026 article 206 professional-interest rate and scope require source reconciliation; not computed"
   else []) ++
  (if g.year == 2025 || g.year == 2026 then
    (g.company.paymentsAbroad.zipIdx.filter fun (p, i) =>
      p.kind == .interest && professionalInterestWithInstallation g i).map fun (p, i) =>
        s!"{(if p.toCompany then Oecd.cit else Oecd.pit).code} withholding on payment {i + 1} (interest): professional interest with Gabon installation; applicable taxation not computed"
   else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard R4.corpTax (isOf {}) imf { profit := 10000999, turnover := 100000000 } 1000 == 3000000
#guard R4.corpTax (isOf { flags := ["petroleumMining"] }) imf { profit := 10000000, turnover := 1 } 1000 == 3500000
#guard R4.corpTax (isOf {}) imf { profit := 0, turnover := 10000000 } 1000 == 500000
#guard retenues.amount { kind := .services, amount := 1000000 } == 250000

end GaGlobal
