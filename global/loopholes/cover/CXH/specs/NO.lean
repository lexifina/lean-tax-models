namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## Norway (skatteloven, lov 26. mars 1999 nr. 14; folketrygdloven; lovdata.no) -/

def rules25 : List Rule := [
  { key := "employeeShareBenefit", who := .adult, name := "Fordel ved opsjoner og aksjer i arbeidsforhold",
    statute := "skatteloven § 5-14 (1) (fordel ved innløsning av opsjon er arbeidsinntekt), § 5-14 (2) (opsjoner i selskap i oppstarts- og vekstfasen: skattlegges ikke ved innløsning)",
    taxable := fun a _ => let x := num a "employeeShareBenefit"; if flag a "employeeShareScheme" then 0 else x, acts := [.add "wages" .income] },
  { key := "retirementLumpSum", who := .adult, name := "Pensjon utbetalt som engangsbeløp",
    statute := "skatteloven § 5-40 (2) (engangs- og avløsningsbeløp og andre kapitalytelser fra pensjonsordning er skattepliktig inntekt), § 12-2 b (personinntekt)",
    taxable := fun a _ => num a "retirementLumpSum", acts := [.add "pension" .pit] },
  { key := "terminationPayment", who := .adult, name := "Skatt og avgifter på sluttvederlag",
    statute := "skatteloven § 5-10 (fordel vunnet ved arbeid, herunder sluttvederlag), § 12-2 a; folketrygdloven § 23-2 (arbeidsgiveravgift)",
    taxable := fun a _ => num a "terminationPayment", acts := [.add "wages" .income] },
  { key := "employerPensionContribution", who := .adult, name := "Arbeidsgiveravgift på tilskudd til pensjonsordning",
    statute := "skatteloven § 5-15 (2) jf. FSFIN § 5-15-1 (tilskudd til kollektiv pensjonsordning i arbeidsforhold er ikke skattepliktig inntekt for arbeidstaker), § 6-46; folketrygdloven § 23-2 (4) (arbeidsgiveravgift på arbeidsgivers tilskudd til pensjonsordninger, sone I 14,1 %)",
    taxable := fun a _ => num a "employerPensionContribution",
    acts := [.levy .sscEmployer .employer .social "Arbeidsgiveravgift på tilskudd til pensjonsordning" 1410] },
  { key := "homeLoanInterest", who := .household, name := "Fradrag for gjeldsrenter i alminnelig inntekt (22 %)",
    statute := "skatteloven § 6-40 (1) (renter av gjeld er fradragsberettiget), § 15-2 (alminnelig inntekt 22 %); ikke i personinntekt",
    taxable := fun h _ => num h "homeLoanInterest", acts := [.alias "debtInterest"] },
  { key := "investmentLoanInterest", who := .household, name := "Fradrag for gjeldsrenter i alminnelig inntekt (22 %)",
    statute := "skatteloven § 6-40 (1), § 15-2",
    taxable := fun h _ => num h "investmentLoanInterest", acts := [.alias "debtInterest"] },
  { key := "childInvestmentIncome", who := .child, name := "Barns kapitalinntekt skattlagt hos foreldrene",
    statute := "skatteloven § 2-14 (1) (inntekt og formue til barn på 16 år eller yngre skattlegges sammen med foreldrene)",
    taxable := fun c _ => if num c "age" < 17 then num c "childInvestmentIncome" else 0, acts := [.add "interest" .pit] },
  { key := "childInvestmentIncome", who := .child, name := "Barnets egen skatt på kapitalinntekt (fra 17 år)",
    statute := "skatteloven § 2-14 (1) modsætningsvis (barn fra 17 år skattlegges særskilt)",
    taxable := fun c _ => if num c "age" < 17 then 0 else num c "childInvestmentIncome", acts := [.own "interest"] },
  { key := "childEarnings", who := .child, name := "Barnets egen skatt på arbeidsinntekt (13 år eller eldre)",
    statute := "skatteloven § 2-14 (4) (barn som i inntektsåret er 13 år eller eldre skattlegges særskilt for sin arbeidsinntekt); folketrygdloven § 23-3",
    taxable := fun c _ => if num c "age" ≥ 13 then num c "childEarnings" else 0, acts := [.own "wages"] },
  { key := "childEarnings", who := .child, name := "Arbeidsinntekt for barn under 13 år skattlagt hos foreldrene",
    statute := "skatteloven § 2-14 (1), (4) (barn under 13 år skattlegges sammen med foreldrene også for arbeidsinntekt)",
    taxable := fun c _ => if num c "age" < 13 then num c "childEarnings" else 0, acts := [.add "wages" .pit] },
  { key := "employerHousingValue", who := .adult, name := "Fordel ved fri bolig",
    statute := "skatteloven § 5-10, § 5-12 (fordel verdsettes til markedsverdi); folketrygdloven § 23-2",
    taxable := fun a _ => num a "employerHousingValue", acts := [.add "wages" .income] },
  { key := "taxFavouredAccountIncome", who := .household, name := "Dividends retained in a share savings account",
    statute := "skatteloven § 10-21 (2)-(4) (dividends on qualifying shares in the account are exempt when received; interest cannot accrue in the account; withdrawals above contributions are taxable)",
    taxable := fun h _ => 0 - min (pos (num h "taxFavouredAccountIncome")) (pos (num h "dividends")), acts := [.add "dividends" .income] } ]

def rules26 : List Rule := rules25

def disp25 : List DispRule := [
  { key := "acquiredBy", name := "Inngangsverdi ved arv og gave (kontinuitet)",
    statute := "skatteloven § 9-7 (1)-(3) (mottaker av arv eller gave trer inn i arvelaters eller givers inngangsverdier)",
    rw := basisRw false false false },
  { key := "donatedToCharity", name := "Gave til frivillig organisasjon",
    statute := "skatteloven § 6-50 (fradrag bare for pengegaver); gave er ikke realisasjon (§ 9-2 (3) a)",
    rw := charityRw2 true 0 } ]

def disp26 : List DispRule := disp25

end __NS__
