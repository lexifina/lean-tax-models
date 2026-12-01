import LuGlobal.Pit

/-!
# LU 2025: Property family not reached (incomplete)

* 4400 Real-estate transfer and stamp duties (Loi du 7 août 1920 (droits d'enregistrement 6 % + transcription 1 %)): tried not read; would unlock: the act's 2025 rate articles (and the reference region's rate where regional)
* 4100 Recurrent property tax (impôt foncier (Luxembourg-ville)): tried not read; would unlock: the act and the reference municipality's 2025 rate (registry choice)


## 4400 Droits d'enregistrement et de transcription (immeubles)
Source: PwC Worldwide Tax Summaries, Luxembourg, Corporate - Other taxes, accessed 2025-08-03 (archived copy).
* sales of Luxembourg real estate: proportional registration duty including the transcription tax, 7 % in all; Luxembourg City adds a 3 % surtax
-/

namespace LuGlobal.Property
open TaxKernel TaxKernel.Global

/-- droits d'enregistrement et de transcription on sales of Luxembourg real estate: 7 % in all (acts not read) -/
def p6enr : TransferDuty := { name := "Droits d'enregistrement et de transcription (immeubles)", sched := Schedule.flat 700, kinds := [.home, .realEstate, .land] }

/-- Bëllegen Akt (loi du 30 juillet 2002, crédit d'impôt sur les actes notariés): EUR 40,000 per acquirer on the 6 % + 1 %
duties of a dwelling bought to be the buyer's own main residence (guichet.lu; cap made permanent by bill 8540);
not on an additional home; at least EUR 100 is collected on a dutiable deed. -/
def bellegenAkt (g : CanonGlobal) (p : Purchase) : Int :=
  if p.kind == .home && !p.additionalHome then 40000 * (if g.household.adults.length ≥ 2 then 2 else 1) else 0

def enrCharges (g : CanonGlobal) : List Charge :=
  (g.purchases.zipIdx.filter fun (p, _) => [AssetKind.home, .realEstate, .land].contains p.kind).map fun (p, i) =>
    charge .transactions "Droits d'enregistrement et de transcription (immeubles)" p.price id
      (fun _ => let d := p6enr.amount p; let c := bellegenAkt g p; if c > 0 && d > 0 then max (min d 100) (d - c) else d)
      (event := s!"purchase {i + 1}")
      (statute := "droits d'enregistrement et de transcription on sales of Luxembourg real estate: 7 % in all (acts not read); Bëllegen Akt: EUR 40,000 per acquirer on the own home (loi du 30 juillet 2002; guichet.lu, cap made permanent by bill 8540), EUR 100 collected at least")

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4400 Droits d'enregistrement et de transcription (immeubles)", covers := [.transactions],
     run := fun args g prev =>
       enrCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["LU 4400 Droits d'enregistrement et de transcription (immeubles): 2025-08-03"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if !g.purchases.isEmpty || g.assets.any (·.kind.isRealEstate) then ["4100 Recurrent property tax: not modelled (incomplete: not read)"] else [])
  ++ (if !g.purchases.isEmpty then ["4400 Luxembourg City surtax (3 %) not applied; the base (higher of price and value) not read"] else [])

#guard p6enr.amount { kind := .home, price := 200000 } == 14000
#guard p6enr.amount { kind := .home, price := 2000000 } == 140000
#guard p6enr.amount { kind := .vehicle, price := 100000 } == 0

end LuGlobal.Property
