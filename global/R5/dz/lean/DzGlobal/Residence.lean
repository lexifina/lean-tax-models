import TaxKernel.Global
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import DzGlobal.ChargeIds

/-!
# DZ: an adult with no fiscal domicile in Algeria (`resident: false`) (G-gfr2c-DZ)

CIDTA art. 93 1): "Les revenus de source algérienne des personnes qui n'ont pas leur domicile fiscal en Algérie sont
déterminés selon les règles applicables aux revenus de même nature perçus par les personnes qui ont leur domicile
fiscal en Algérie": pay, rent and interest are taxed as a resident's, and the model is right on them. Dividends are the
exception: art. 104 III (CIDTA 2023, held `R5/dz/law/dgi_cidta_2023_fr.pdf`; "sans changement" in LF 2025 art. 8 and
LF 2026 (Loi 25-17) art. 11, JO 2024 n° 84 and JO 2025 n° 88, held `exchange/law/DZ/F2024084.exchange.pdf`,
`F2025088.pdf`): "Les revenus réalisés par les personnes physiques n'ayant pas leur domicile fiscal en Algérie,
donnent lieu au paiement d'une retenue à la source ... - 15%, pour les produits des actions ou parts sociales, ainsi
que les revenus assimilés, visés aux articles 45 à 48". LF 2026 art. 11 lowered the residents' rate (art. 104 II 4 a)
to 10 % libératoire from 2026; the 15 % for a non-domiciled person stands. For 2025 both rates are 15 % and nothing
changes.

Scope (anything else is computed as before): one adult stated non-resident by `resident: false` (with
`taxResident: false` the CXX concept layer already charges a non-resident), every `incomes` record paid from
Algeria, domestic dividends. The model's dividend withholding line is reversed and 15 % charged, only where the two
differ.
-/

namespace DzGlobal.Residence
open TaxKernel TaxKernel.Global Lean

def adult0 (hh : Json) : Json := (TaxKernel.K.«adults».arr hh).toList.getD 0 Json.null

/-- One adult stated non-resident by `resident: false`. `taxResident: false` is read by `DzGlobal.CxxConcepts`
already (its own non-resident lines: dividends 15 % under art. 104 III, deposit interest 10 %), so this layer leaves
that input to it and does not act a second time. -/
def nonResAdult (hh : Json) : Bool :=
  (TaxKernel.K.«adults».arr hh).size == 1 &&
    !(TaxKernel.K.«resident».bool (adult0 hh) true) && TaxKernel.K.«taxResident».bool (adult0 hh) true

def incomeRecs (g : CanonGlobal) : Array Json :=
  if (TaxKernel.K.«incomes».arr g.raw).size > 0 then TaxKernel.K.«incomes».arr g.raw else TaxKernel.K.«incomes».arr g.household.raw

def kindOf (j : Json) : String :=
  match TaxKernel.K.«kind».str j with
  | "dividends" => "dividend" | "rentalIncome" => "rent" | s => s

def foreignRec (j : Json) : Bool := TaxKernel.K.«foreign».bool j false || !(TaxKernel.K.«payerResident».bool j true)

def divs (g : CanonGlobal) : Int :=
  pos g.household.dividends +
    isum (((incomeRecs g).toList.filter (fun j => kindOf j == "dividend")).map (fun j => pos (TaxKernel.K.«amount».int j)))

def inScope (g : CanonGlobal) : Bool :=
  g.entity == .household && nonResAdult g.household.raw && !(incomeRecs g).any foreignRec && divs g > 0

/-- L057 (reviewer D16 2026-12-12): the resident final withholding on dividends, by typed id (set by its one maker in
`Capital`), not by its tax text; `#guard`s in Main.lean -/
def isDivLine (c : Charge) : Bool := c.oecd == .pit && c.isId DzGlobal.ChargeIds.DividendFinalWhtResident

def family : TaxKernel.Global.Family :=
  { name := "non-domiciled individual: dividends (CIDTA art. 104 III)", covers := [],
    run := fun _ g prev =>
      if !inScope g then [] else
      let d := divs g
      let resD := isum ((prev.filter isDivLine).map (·.due))
      let nrD := divR .down (1500 * d) BP
      if resD == nrD then [] else
      [flatCharge .pit "Retenue sur les dividendes au taux des personnes domiciliées (art. 104 II 4 a), non applicable" (-resD)
         (statute := "CIDTA art. 104 II 4 a (LF 2026 art. 11: 10 %)"),
       flatCharge .pit "IRG retenue à la source sur les dividendes d'une personne n'ayant pas son domicile fiscal en Algérie (15 %)"
         nrD (base := d) (statute := "CIDTA arts. 45-48, 93, 104 III (sans changement, LF 2025 art. 8, LF 2026 art. 11)")] }

def withNR (m : GlobalModel) : GlobalModel := { m with families := m.families ++ [family] }

def dated (d : DatedModel) : DatedModel := { d with base := withNR d.base, years := d.years.map withNR }

end DzGlobal.Residence
