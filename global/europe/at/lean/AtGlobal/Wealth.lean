import AtGlobal.Pit

/-!
# AT 2025: Wealth family not reached (grade C)

* 4300 Inheritance and gift tax (ErbStG 1955 not applied after 31.7.2008 (VfGH G 54/06): absence not cited from a text): tried not read in the P6 pass; would unlock: the act's 2025 classes, allowances and tariff (or a provision showing the tax is not levied)
* 4200 Net wealth tax (Vermögensteuer abolished 1994: absence not cited): tried not read in the P6 pass; would unlock: the act's 2025 rates and allowances (or a provision showing no wealth tax is levied)

* **4300 not levied (cited)**: Erbschafts- und Schenkungssteuergesetz 1955 § 1 (1) Z 1-3, § 34 (1) Z 13 (RIS, Fassung vom 01.07.2025): § 1 (1) Z 1 (Erwerb von Todes wegen) "aufgehoben durch VfGH, BGBl. I Nr. 9/2007", Z 2 (Schenkungen) "aufgehoben durch VfGH, BGBl. I Nr. 39/2007"; for Z 3 "Abgaben nach diesem Bundesgesetz werden ... für die die Steuerschuld nach dem 31. Juli 2008 entsteht, nicht mehr erhoben (vgl. § 34 Abs. 1 Z 13)"

* **4200 not levied (cited)**: Steuerreformgesetz 1993, BGBl. Nr. 818/1993, Art. XII (Vermögensteuergesetz 1954 § 25 a): "Außerkrafttreten § 25 a. Dieses Gesetz ist auf Sachverhalte nicht mehr anzuwenden, die nach dem 31. Dezember 1993 liegen." (BGBl. ausgegeben am 30. November 1993, 300. Stück)
-/

namespace AtGlobal.Wealth
open TaxKernel TaxKernel.Global

/- ErbStG 1955 § 1 Abs. 1 Z 2 (2025 and 2026): "aufgehoben durch VfGH, BGBl. I Nr. 39/2007".
2025-07-01 RIS SHA256 8a10f27f1bd31b5cd7a49f8fa4006aa6c79abddffcafae9944a8daf1f5342201;
2026-01-01 RIS SHA256 72f2e4d2f1d1d1ace05b3375c4768f89349b3b2c0e9a08acbb7b1947dff22c65.
https://www.ris.bka.gv.at/GeltendeFassung.wxe?Abfrage=Bundesnormen&Gesetzesnummer=10003850
This records the nil gift-tax result for gift events; other transaction duties are separate. -/
def families : List Family :=
  [{ name := "4300 Schenkung (nicht erhoben)", covers := [],
     run := fun _ g _ =>
       (g.transfers.zipIdx.filter (fun (t, _) => t.kind == .gift)).map fun (t, i) =>
         charge .estate "Schenkungssteuer (nicht erhoben)" t.statutoryValue (fun _ => 0) (fun _ => 0)
           (event := s!"gift {i + 1}")
           (statute := "ErbStG 1955 § 1 Abs. 1 Z 2: aufgehoben durch VfGH, BGBl. I Nr. 39/2007") },
   -- ErbStG 1955 § 1 Abs. 1 Z 1 (2025 and 2026):
   -- "aufgehoben durch VfGH, BGBl. I Nr. 9/2007".
   { name := "4300 Erbschaft (nicht erhoben)", covers := [],
     run := fun _ g _ =>
       (g.transfers.zipIdx.filter (fun (t, _) => t.kind == .inheritance)).map fun (t, i) =>
         charge .estate "Erbschaftsteuer (nicht erhoben)" t.statutoryValue (fun _ => 0) (fun _ => 0)
           (event := s!"inheritance {i + 1}")
           (statute := "ErbStG 1955 § 1 Abs. 1 Z 1: aufgehoben durch VfGH, BGBl. I Nr. 9/2007") },
   -- Vermögensteuergesetz 1954 § 25a, BGBl. 818/1993 Art. XII:
   -- "Dieses Gesetz ist auf Sachverhalte nicht mehr anzuwenden, die nach dem 31. Dezember 1993 liegen."
   -- L033 (reviewer D4 2026-12-12): 4200 is cited not levied (`absent` below), so this nil family claims no coverage
   -- (as the 4300 families above): it books the nil VermStG result for households with assets, nothing is computed.
   { name := "4200 Vermögensteuer (nicht erhoben)", covers := [],
     run := fun _ g _ =>
       if g.entity == .household && !g.assets.isEmpty then
         [flatCharge .wealth "Vermögensteuer (nicht erhoben)" 0 (event := "assets")
           (statute := "Vermögensteuergesetz 1954 § 25a, BGBl. Nr. 818/1993 Art. XII: seit 1994 nicht anwendbar")]
       else [] }]

/- L033 (reviewer D3 2026-12-12): 4300 is not "not levied" in Austria. ErbStG 1955 is no longer applied (§ 1 (1) Z 1, 2
"aufgehoben durch VfGH"; § 34 (1) Z 13), but the Stiftungseingangssteuer (StiftEG, BGBl. I Nr. 85/2008: 2,5 % of
gratuitous transfers to private foundations) is levied: the EStG as at 1.7.2026 (law/estg_2026-07-01.txt) presupposes
it ("dass für die Zuwendung an die ausländische Stiftung (Vermögensmasse) Stiftungseingangssteuer ... entrichtet
wurde") and the GrEStG (law/grestg_2025-07-01.html, § 7 (2)) adds a "Stiftungseingangssteueräquivalent" of 2,5 % on
land given to a foundation. The model does not compute it, so 4300 is neither covered (the two families above book
the nil ErbStG results for gifts and inheritances under 4300 but claim no coverage) nor cited absent: it is reported
not modelled. The removed absence entry read: { oecd := .estate, why := "§ 1 (1) Z 1 (Erwerb von Todes wegen) \"aufgehoben durch VfGH, BGBl. I Nr. 9/2007\", Z 2 (Schenkungen) \"aufgehoben durch VfGH, BGBl. I Nr. 39/2007\"; for Z 3 \"Abgaben nach diesem Bundesgesetz werden ... für die die Steuerschuld nach dem 31. Juli 2008 entsteht, nicht mehr erhoben (vgl. § 34 Abs. 1 Z 13)\"" }, -/
def absent : List Absent :=
  [{ oecd := .wealth, why := "\"Außerkrafttreten § 25 a. Dieses Gesetz ist auf Sachverhalte nicht mehr anzuwenden, die nach dem 31. Dezember 1993 liegen.\" (BGBl. ausgegeben am 30. November 1993, 300. Stück)" }]

def notes : List String := []

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []


end AtGlobal.Wealth
