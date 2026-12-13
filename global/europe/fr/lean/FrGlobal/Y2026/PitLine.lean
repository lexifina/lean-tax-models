import FrGlobal.Pit
import FrGlobal.Y2026.Pit.CompareFr
import TaxKernel.Keys

/-! # France 2026: the PIT line (the 1.x `FrTax` and `Compare/Fr.lean` copied, income-2026 parameters patched)

`copyLine` reads the year from the line (for every year but 2026 byte-identical to `FrGlobal.pitLine`); `pitLine26`
is the 2026 model's PIT: income year 2026 whatever the line says. -/

namespace FrGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def copyLine (args : List String) (j : Json) : Json :=
  match Compare.parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => reportedPit (fun h => withAfResourceBases j h
      (if args.contains "--june30" then Compare.Fr26.bmafMonthsJune30 h.year else Compare.Fr26.bmafMonths h.year)
      (fun b r n k => Compare.Fr26.monthC (Compare.Fr26.ceil1For h.year n) (Compare.Fr26.ceil2For h.year n) b r n k)
      (Compare.Fr26.out h ("fr" :: args))) c

/-- The line as of tax year 2026. A company line without a household has no PIT line (`HouseholdLine.raw` = `null`): it is
passed on unchanged (fix reviewer 2026-11-22, y2026/build/at26fix: `setObjVal!` panicked on it; the panic's value was
that same `null`, so no output changes). -/
def at2026 (j : Json) : Json :=
  match j with
  | .obj _ => j.setObjVal! TaxKernel.K.«year».name (toJson (2026 : Int))
  | _ => j
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard at2026 Json.null == Json.null
#guard (at2026 (Json.mkObj [("id", "a")])).getObjValD TaxKernel.K.«year».name == toJson (2026 : Int)

/-! ## Non-resident household (gfr1c, 2026-11-30)
Code de la sécurité sociale (LEGI via the Global law record, in force 1 January 2026) art. L. 136-6 I: "Les personnes
physiques fiscalement domiciliées en France au sens de l'article 4 B du code général des impôts sont assujetties à une
contribution sur les revenus du patrimoine ... c) Des revenus de capitaux mobiliers"; I bis: "Sont également
assujetties à la contribution les personnes physiques qui ne sont pas fiscalement domiciliées en France ... à raison du
montant net des revenus, visés au a du I de l'article 164 B" (income from French real property only); art. L. 136-7 I
(placements) likewise charges only persons "fiscalement domiciliées en France". So for a household whose every adult is
declared non-resident (`resident` or `taxResident` false), the prélèvements sociaux are those on the rent alone: the line
is run again without dividends and interest and its PrelevementsSociauxCapital is kept. Income tax is unchanged: CGI
art. 197 A a gives the scale with a 20 % / 30 % minimum unless the taxpayer shows a lower average rate on his whole
income, which for a household whose income is all French is the scale rate; dividends bear 12,8 % either way. Not
computed: the décote (art. 197 A applies only 197 I 1 and 2), the 7,5 % rate on rent for a person insured in another
EU/EEA state (L. 136-6 I ter), the French tax on a non-resident's interest (CGI art. 125 A, 164 B not read). -/

def adultNonresidentFr (a : Json) : Bool :=
  (a.getObjValAs? Bool "resident").toOption == some false ||
    (a.getObjValAs? Bool "taxResident").toOption == some false

def nrLineFr (args : List String) (j : Json) : Json :=
  let out := copyLine args (at2026 j)
  let adults := ((j.getObjValD TaxKernel.K.«adults».name).getArr?.toOption.getD #[]).toList
  if adults.isEmpty || !adults.all adultNonresidentFr then out else
  match j, out with
  | .obj _, .obj _ =>
    let j' := (j.setObjVal! TaxKernel.K.«dividends».name (toJson (0 : Int))).setObjVal! TaxKernel.K.«interest».name (toJson (0 : Int))
    let out2 := copyLine args (at2026 j')
    let ps2 := (out2.getObjValD TaxKernel.K.«surtaxes».name).getObjValD TaxKernel.K.«PrelevementsSociauxCapital».name
    let ps1 := (out.getObjValD TaxKernel.K.«surtaxes».name).getObjValD TaxKernel.K.«PrelevementsSociauxCapital».name
    if ps1 == ps2 then out else
    match out.getObjValD TaxKernel.K.«surtaxes».name with
    | .obj _ =>
      let notes := match out.getObjVal? TaxKernel.K.«unsupported».name with | .ok (.arr a) => a | _ => #[]
      (out.setObjVal! TaxKernel.K.«surtaxes».name ((out.getObjValD TaxKernel.K.«surtaxes».name).setObjVal! TaxKernel.K.«PrelevementsSociauxCapital».name ps2)).setObjVal!
        TaxKernel.K.«unsupported».name (Json.arr (notes.push (Json.str
          s!"non-resident household (CSS L. 136-6 I, I bis, L. 136-7 I): prélèvements sociaux on French rent only ({ps2.compress} instead of {ps1.compress}); décote of a non-resident (CGI art. 197 A) not removed")))
    | _ => out
  | _, _ => out

/-! ## Household insured for health in another EU/EEA state or Switzerland (2 Dec 2026)
CSS art. L. 136-6 I ter (in force since 16 February 2025): «Par dérogation aux I et I bis, ne sont pas redevables de
la contribution les personnes qui, par application des dispositions du règlement (CE) n° 883/2004 ..., relèvent en
matière d'assurance maladie d'une législation soumise à ces dispositions et qui ne sont pas à la charge d'un régime
obligatoire de sécurité sociale français» (the same derogation for investment products in art. L. 136-7 I ter; the
CRDS follows the CSG). The prélèvement de solidarité of 7,5 % (CGI art. 235 ter) stays due. With the household key
`frHealthInsuredOtherEuState` true the prélèvements sociaux on capital income are brought down to that 7,5 %: the
part on interest, dividends and gains on securities (18,6 % in 2026) and the part on rent (17,2 %) are measured by
running the line without each of them, and each is scaled to 7,5 % (to the euro). -/
def psCapitalOf (out : Json) : Int :=
  (((out.getObjValD TaxKernel.K.«surtaxes».name).getObjValD TaxKernel.K.«PrelevementsSociauxCapital».name).getInt?).toOption.getD 0

def euInsuredLineFr (args : List String) (j out : Json) : Json :=
  if (j.getObjValAs? Bool "frHealthInsuredOtherEuState").toOption != some true then out else
  match j, out.getObjValD TaxKernel.K.«surtaxes».name with
  | .obj _, .obj _ =>
    let zero := toJson (0 : Int)
    let ja := (j.setObjVal! TaxKernel.K.«dividends».name zero).setObjVal! TaxKernel.K.«interest».name zero
    let jb := ja.setObjVal! TaxKernel.K.«rentalIncome».name zero
    let ps1 := psCapitalOf out
    let psA := psCapitalOf (nrLineFr args ja)
    let psB := psCapitalOf (nrLineFr args jb)
    let ps7 : Int := ((ps1 - psA + psB) * 750 + 930) / 1860 + ((psA - psB) * 750 + 860) / 1720
    if ps1 == 0 then out else
    let notes := match out.getObjVal? TaxKernel.K.«unsupported».name with | .ok (.arr a) => a | _ => #[]
    (out.setObjVal! TaxKernel.K.«surtaxes».name ((out.getObjValD TaxKernel.K.«surtaxes».name).setObjVal! TaxKernel.K.«PrelevementsSociauxCapital».name (toJson ps7))).setObjVal!
      TaxKernel.K.«unsupported».name (Json.arr (notes.push (Json.str
        s!"frHealthInsuredOtherEuState (CSS L. 136-6 I ter, L. 136-7 I ter): no CSG or CRDS on capital income, the 7,5 % prélèvement de solidarité only ({ps7} instead of {ps1})")))
  | _, _ => out

def pitLine26 (args : List String) (j : Json) : Json := euInsuredLineFr args j (nrLineFr args j)

/-- The 2026 income tax of a household (for stacking). -/
def pitOf26 (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (pitLine26 args c.raw)

/-! Guards (builder 2, CDHR 2026): a single person with 50 000 € wages and 1 000 000 € dividends, with and without
20 000 € of gifts (art. 200). For 2026 the imputed gift reduction (4 162 €, the reductions being capped by the tax on the
scale) is added back to the tax compared (CGI art. 224 IV A 2°, loi 2026-103): the CDHR no longer takes the gift
back. For 2025 (copy, year 2025) it does. -/
def hhCdhr (g : Nat) : Json := Json.mkObj [("id", "a"), ("charitable", g), ("dividends", (1000000 : Nat)),
  ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", (50000 : Nat))]])]
def cdhrOf (j : Json) : String := ((j.getObjValD TaxKernel.K.«surtaxes».name).getObjValD TaxKernel.K.«CDHR».name).compress
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cdhrOf (pitLine26 [] (hhCdhr 20000)) == cdhrOf (pitLine26 [] (hhCdhr 0))
#guard (cdhrOf (pitLine26 [] (hhCdhr 20000)), jsonIncomeTax (pitLine26 [] (hhCdhr 20000))) == ("46236", 389210)
#guard (cdhrOf (copyLine [] (hhCdhr 20000)), jsonIncomeTax (copyLine [] (hhCdhr 20000))) == ("50399", 379374)

/-! Guards (S4 finding, build/b2/fr_patch26_af.py): allocations familiales 2026, two children aged 6 and 11. Resources
40 000: 3 x 32 % x 474,37 + 9 x 32 % x 478,16 = 1 832 (2025: 1 814). Resources 79 000: under the 2026 first ceiling
79 980 (2 children), above the 2025 one 78 565: full rate in 2026 (1 832), reduced in 2025 (1 379). -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (Compare.Fr26.allocationsY 2026 40000 [6, 11], Compare.Fr26.allocationsY 2025 40000 [6, 11]) == (1832, 1814)
#guard (Compare.Fr26.allocationsY 2026 79000 [6, 11], Compare.Fr26.allocationsY 2025 79000 [6, 11]) == (1832, 1379)
#guard (Compare.Fr26.allocationsY 2026 105000 [6, 11], Compare.Fr26.allocationsY 2025 105000 [6, 11]) == (916, 626)

end FrGlobal.Y2026
