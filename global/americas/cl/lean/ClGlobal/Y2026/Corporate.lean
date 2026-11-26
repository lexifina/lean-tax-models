import ClGlobal.Corporate

/-! # CL 2026: impuesto de primera categoría (1200), régimen art. 14 A at 27 % (y2026 S3)
Ley 21.850 (promulgada 9.10.2026, D.O. 17.10.2026; LeyChile get_norma_json?idLey=21850) art. 8 N° 3 sets LIR art. 20
to 23 %, but its art. sexto transitorio a) keeps "27%" for rentas of año comercial 2026 (2027 25,5 %, 2028 24 %, 2029+
23 %):, A. Tax year 2026 is not affected: the 2025 IDPC charge of an art. 14 A company
is reused, citing the transitional article.
Not read for 2026 (incomplete, listed in `unsupported`): the Pro Pyme rate (LIR art. 14 D N° 3 with Ley 21.755 art. 25;
builder_query: the SII FAQ of 25.5.2026 gives 12,5 % for años comerciales 2025-2027; the 2025 model charges 12,5 % since the
2025 fix of 2026-11-22), and
the impuesto adicional (LIR arts. 58 N° 2, 59, 63). -/
namespace ClGlobal.Y2026.Corporate
open TaxKernel TaxKernel.Global ClGlobal ClGlobal.Corporate

def ev2026 : String :=
  "; 2026: Ley 21.850 art. sexto transitorio a) (D.O. 17.10.2026, LeyChile idLey=21850): 27 % on rentas of año comercial 2026"

/--: LIR arts. 58, 59, 60, 63, 74 identical in the LeyChile versions 2025-07-01 and
2026-11-22: the impuesto adicional is charged for 2026 as in 2025. -/
def evAdic26 : String :=
  "; 2026: LIR arts. 58, 59, 60, 63, 74 identical in the LeyChile versions 2025-07-01 and 2026-11-22"

def proPyme26 (g : CanonGlobal) : Bool := g.entity == .company && isProPyme { g.company with lossesForward := 0 }

def corporate : Family :=
  { ClGlobal.Corporate.corporate with
    run := fun a g p =>
      (ClGlobal.Corporate.corporate.run a g p).map
        fun ch => { ch with statute := ch.statute ++ (if ch.tax.startsWith "Impuesto adicional" then evAdic26 else if proPyme26 g then "; LIR art.14 D N3; Ley21.755 art.25 and SII Circular53/2025:12.5% for2026" else ev2026) } }

def families : List Family := [corporate]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if proPyme26 g then ["ProPyme flag asserts eligibility underLIR14D N3; issuerSAC credit availability and prior-profit origins are not inferred"] else [])


def gA : CanonGlobal := { id := "g", household := { id := "g" }, entity := .company, company := { profit := 100000000 } }
def gP : CanonGlobal :=
  { id := "g", household := { id := "g" }, entity := .company,
    company := { profit := 100000000, flags := ["proPyme"], turnover := 500000000 } }

-- art. 14 A, 100 000 000 profit: 27 000 000 in 2026 (art. sexto transitorio a)) and in 2025 (art. 20 inc. 1)
#guard (corporate.run [] gA []).map (·.due) == [27000000]
#guard (ClGlobal.Corporate.corporate.run [] gA []).map (·.due) == [27000000]
-- Pro Pyme: 2026 rate not read, no charge and one grade-C line; the 2025 family charges 12,5 % (2025 fix 2026-11-22)
#guard (corporate.run [] gP []).map (·.due) == [12500000] && (unsupported [] gP).length == 1
#guard (ClGlobal.Corporate.corporate.run [] gP []).map (·.due) == [12500000]
-- statute cites the 2026 transitional article
#guard (corporate.run [] gA []).all fun ch => ch.statute.endsWith ev2026

end ClGlobal.Y2026.Corporate
