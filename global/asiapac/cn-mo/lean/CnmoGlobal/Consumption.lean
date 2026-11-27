import CnmoGlobal.Pit
import TaxKernel.Global2

/-!
# Macao SAR 2025: consumption taxes (P1)

(R3, 2026-11-21): VAT/GST/sales tax (not levied); Imposto de consumo (tobacco, alcohol above 30 %) (incomplete). Statutes, what was tried and what would unlock each are in results/taxes/Consumption.json.
-/

namespace CnmoGlobal.Consumption
open TaxKernel TaxKernel.Global

/-! ## Imposto de consumo (5121; 2025 fix, cn-mo 1)
Regulamento do Imposto de Consumo (Lei n.º 4/99/M), Tabela Grupo III as substituted by Lei n.º 9/2015 (BO 2015/28):
cigarettes (2402.20.00, 2402.90.00) MOP 1,50 per unit; Grupo II as amended by Lei n.º 8/2008 (BO 2008/34): drinks of
30 % vol or more 10 % (of the CIF value) plus MOP 20,00 per litre; Groups I (beer, wine) and IV (fuels): no taxable
product. The DSAJ annotated Lei n.º 4/99/M (fetched 22.11.2026, notes to Lei n.º 24/2024) lists no later change to Groups
II and III. Model: cigarettes per stick; drinks of 30 % vol or more MOP 20 per litre (the 10 % on the CIF value is not
computed: the input holds no CIF value); cigars (MOP 4 326/kg) and other tobacco (MOP 600/kg) listed, not computed. -/
def rules : List ExciseRule :=
  [{ good := .cigarettes, name := "Imposto de consumo (cigarros)", perUnitNum := 150, perUnitDen := 100,
     statute := "Lei n.º 4/99/M, Tabela Grupo III (Lei n.º 9/2015): 2402.20.00, 2402.90.00 MOP 1,50/unidade" },
   { good := .spirits, name := "Imposto de consumo (bebidas alcoólicas)", perUnitNum := 20, minAbvBp := 2999,
     statute := "Lei n.º 4/99/M, Tabela Grupo II (Lei n.º 8/2008): teor alcoólico igual ou superior a 30 % vol, MOP 20,00 por litro (10 % do valor CIF não calculado)" }]

/-- Official DSAJ Law4/99/M table as8/2008 and9/2015:
https://bo.dsaj.gov.mo/bo/i/99/50/lei04.asp
For imported non-rice spirit beverages, cifValue certifies the complete legal
CIF/Macao import value; quantity is millilitres. cigarsKg and manufacturedTobaccoKg
certify the table's tobacco class and quantity in thousandths of kilogram.
The tobacco table remains in force in 2026 (official annotated act read
26 November 2026); Law 15/2026 art. 7 commences 1 September 2027. -/
def qualifiedExcise2025 (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s,x) =>
    if (g.year == 2025 || (g.year == 2026 && s.good == .tobaccoOther)) &&
       s.amount >= 0 && s.quantity >= 0 && x.imported &&
       ((s.good == .spirits && x.sub == "cifValue" && s.abvBp >= 0 && s.abvBp <= 10000) ||
        (s.good == .tobaccoOther && (x.sub == "cigarsKg" || x.sub == "manufacturedTobaccoKg"))) then
      let due := if s.good == .spirits then
          if s.abvBp < 3000 then 0 else divR .down (s.amount * 100 + s.quantity * 20) 1000
        else divR .down (s.quantity * (if x.sub == "cigarsKg" then 4326 else 600)) 1000
      [charge .excise "Imposto de consumo" (max s.amount s.quantity) id (fun _ => due)
        (event := "import release") (bearer := .consumer)
        (statute := "Law4/99/MTableGroupsII/III as8/2008art2 and9/2015art1;non-ricealcohol>=30percent:10percentCIF+20MOP/L;cigars4326MOP/kg;othermanufacturedtobacco600MOP/kg;https://bo.dsaj.gov.mo/bo/i/99/50/lei04.asp")]
    else (rules.filter (fun e => e.appliesTo g.year s x)).map (fun e => e.toCharge g.year s x)

def families : List Family :=
  [{ exciseRuleFamily "imposto de consumo" rules with run := fun _ g _ => (qualifiedExcise2025 g).filter (0 < ·.base) }]

def absent : List Absent :=
  [{ oecd := .vat, why := "no VAT or general sales tax in Macao; the Regulamento do Imposto de Consumo taxes tobacco and alcohol only" }]

def notes : List String := ["CN-MO 5121: imposto de consumo on cigarettes and on drinks of 30 % vol or more (MOP 20 per litre; the 10 % on CIF not computed), Lei n.º 4/99/M Grupos II and III"]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if (consumptionX g).any (fun (s,x) => s.good == .tobaccoOther && !((g.year == 2025 || g.year == 2026) && x.imported && (x.sub == "cigarsKg" || x.sub == "manufacturedTobaccoKg"))) then ["imposto de consumo: cigars (MOP 4 326/kg) and other manufactured tobacco (MOP 600/kg) not computed (incomplete)"] else [])
  ++ (if (consumptionX g).any (fun (s,x) => s.good == .spirits && !(g.year == 2025 && x.imported && x.sub == "cifValue")) then ["imposto de consumo: the 10 % on the CIF value of drinks of 30 % vol or more not computed (no CIF value in the input); MOP 20 per litre charged"] else [])

#guard absent.length == 1
def d (y : Nat) (s : Spend) (x : SpendX) : List Int := (rules.filter (·.appliesTo y s x)).map (·.duty y s x)
-- 200 cigarettes x MOP 1,50 = 300; 10 l of drinks: 30 % vol MOP 200, 29,99 % vol nothing
#guard d 2025 { good := .cigarettes, amount := 0, quantity := 200000 } { date := "2025-09-01" } == [300]
#guard d 2025 { good := .spirits, amount := 0, quantity := 10000, abvBp := 3000 } { date := "2025-09-01" } == [200]
#guard d 2025 { good := .spirits, amount := 0, quantity := 10000, abvBp := 2999 } { date := "2025-09-01" } == []
#guard d 2025 { good := .beer, amount := 0, quantity := 10000, abvBp := 500 } { date := "2025-09-01" } == []

end CnmoGlobal.Consumption
