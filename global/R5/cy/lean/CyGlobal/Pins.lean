import CyGlobal.Y2026.Model
import CyGlobal.Consumption
import CyGlobal.CxeConcepts

/-! O9D pins for probe survivor sites in CyGlobal/Y2026/Pit/Params.lean (GESY rates and cap, 2026 key).
Source: law/gesy_89_2001_cylaw_20261119.txt (sha256 766bf2479d44dda03c457a32c8a3c97f1fdc9d05751dc9a56c906d8fe41c690c),
GHS Law 89(I)/2001 art. 19, CyLaw consolidation of 19 Nov 2026 (amendments to 61(I)/2026), in force 2026.
Conditions: rates per contributor class: modelled; cap order (β): modelled; refund proviso: not modelled. -/

namespace CYTax26

-- provenance: statute (GHS 89(I)/2001 art. 19(1)(α) "Κάθε μισθωτός σε ποσοστό 2,65% επί των αποδοχών του" = 265 bp)
theorem pin_gesyEmployee_o9d : gesyEmployee = 265 := by decide
-- provenance: statute (art. 19(1)(γ) "κάθε αυτοτελώς εργαζόμενος σε ποσοστό 4,00%" = 400 bp)
theorem pin_gesySelf_o9d : gesySelf = 400 := by decide
-- provenance: statute (art. 19(1)(δ) "κάθε συνταξιούχος σε ποσοστό 2,65%" = 265 bp)
theorem pin_gesyPension_o9d : gesyPension = 265 := by decide
-- provenance: statute (art. 19(1)(ζ) "κάθε εισοδηματίας σε ποσοστό 2,65% επί του εισοδήματός του" = 265 bp)
theorem pin_gesyIncome_o9d : gesyIncome = 265 := by decide
-- provenance: statute (art. 19(4)(α) "μόνο επί του ποσού των εκατόν ογδόντα χιλιάδων ευρώ (€180.000)" = 18 000 000 cents)
theorem pin_gesyCap_o9d : gesyCap = 18000000 := by decide

/-! SDC Law 117(I)/2002 as amended by Law 245(I)/2025, Gazette 5070 of 31.12.2025 (law/gazette5070_20251231_p1m1.txt,
sha256 75a27b1124cfd74a...), in force 1.1.2026. Conditions: resident individual: modelled (non-dom input flag);
interest refund on total income incl. interest: modelled; compensation-interest exemption: not modelled. -/
-- provenance: statute (art. 3Β(α)(i) "τόκο που λαμβάνει ή πιστώνεται, σε ποσοστό δεκαεπτά τοις εκατό (17%)" = 1700 bp)
theorem pin_sdcInterest_o9d : sdcInterest = 1700 := by decide
-- provenance: statute (art. 3Β(α)(i) second proviso "δεν υπερβαίνει το ποσό των δώδεκα χιλιάδων ευρώ (€12.000)" = 1 200 000 cents; "τρία τοις εκατό (3%)" = 300 bp)
theorem pin_sdcInterestLow_o9d : sdcInterestLowLimit = 1200000 ∧ sdcInterestLow = 300 := by decide
-- provenance: statute (art. 3(1)(α) proviso, dividends out of profits up to tax year 2025 "σε ποσοστό δεκαεπτά τοις εκατό (17%)" = 1700 bp; general rate "πέντε τοις εκατό (5%)")
theorem pin_sdcDividend_o9d : sdcDividend = 1700 ∧ sdcDividend26 = 500 := by decide

/-! ITL art. 14Β(1) as inserted by Law 244(I)/2025 art. 10 (exchange/law/CY/lw2_cy_law_244_I_2025.txt,
sha256 db47f4833cbdecc4...), from tax year 2026. Conditions: resident: modelled; family-income ceilings: modelled;
ownership of the residence and loan in a spouse's name: not modelled (inputs taken as qualifying); public grants
deducted: input net of grants; IBEC art. 48Α condition on rent: not modelled; four-year carry-forward of (γ): not modelled. -/
-- provenance: statute ((γ) "τις σαράντα χιλιάδες ευρώ (€40.000) στην περίπτωση μονήρους προσώπου" = 4 000 000 cents)
theorem pin_hbLimitSingle_o9d : hbLimitSingle = 4000000 := by decide
-- provenance: statute (deduction (β) "έως δύο χιλιάδες ευρώ (€ 2.000)" = 200 000 cents; (γ) "έως χίλια ευρώ (€1.000)" = 100 000 cents)
theorem pin_hbCaps_o9d : hbHousingCap = 200000 ∧ hbGreenCap = 100000 := by decide

end CYTax26

/-! O9D pins, 2026 corporate key (`CyGlobal.CxeConcepts.params26`). Source: ITL 118(I)/2002, CyLaw consolidation as of
9 Nov 2025 (exchange/law/CY/lw2_cy_itl_118_2002_2025-11-09.txt, sha256 0407a74e333e58b0…), in force 2026
(Law 244(I)/2025 does not change these provisions).
- Art. 8(22): "κέρδος από τη διάθεση τίτλων" is exempt, so the whole gain (10000 bp) is out of the base. Condition: the
  security kind is modelled; nothing else applies.
- Art. 9(1)(κ): "Ποσοστό ύψους ογδόντα τοις εκατόν (80%) των επιλέξιμων κερδών", so 8000 bp. The nexus fraction is an
  input flag; the waiver of the deduction is not modelled.
- Art. 13(8)-(9) group: "κατά εβδομήντα πέντε τοις εκατόν (75%) εξαρτημένη", so 7500 bp. The stake is an input. -/
-- provenance: statute (ITL 118(I)/2002 art. 8(22), 9(1)(κ), 13(8)-(9); values above)
theorem pin_cxe26_o9d :
    (CyGlobal.CxeConcepts.params26.gain.map (·.tiers)) = some [(0, (-1), 0, 10000)] ∧
    (CyGlobal.CxeConcepts.params26.ip.map (·.tiers)) = some [((-1), 8000)] ∧
    (CyGlobal.CxeConcepts.params26.grp.map (·.minStakeBp)) = some 7500 := by decide

/-! O9D pins, VAT and excise parameter records (`CyGlobal.fpa`, `CyGlobal.efk`). The 2026 key uses them (Y2026/Consumption
extends both).
- VAT Law 95(Ι)/2000 (law/cy_vat.html.txt, sha256 2d2f9f0a64a138af…, CyLaw consolidation of 1.10.2026, in force 2026):
  - art. 17 "με συντελεστή δεκαεννέα τοις εκατόν (19%) από 13 Ιανουαρίου 2014";
  - art. 18 "εννέα τοις εκατόν (9%)", "πέντε τοις εκατόν (5%)", "τρία τοις εκατόν (3%)";
  - Third Schedule "δεν υπερβαίνει τις δεκαπέντε χιλιάδες εξακόσια ευρώ (€15.600)".
  - Conditions: the class of goods is modelled; the registration threshold is applied to the turnover input.
- Excise Law 91(I)/2004 (law/cy_exc.html.txt, sha256 2100de0b99244d90…):
  - cigarettes "€1,10 τα 20 τσιγάρα και 34%", minimum "€2,43 τα 20 τσιγάρα";
  - heating gas oil "€74,73 τα 1000 λίτρα", stored as 7473 / 100000 per litre. -/
-- provenance: statute (VAT Law 95(Ι)/2000 art. 17, 18, Third Schedule; Excise Law 91(I)/2004 Schedules; values above)
theorem pin_fpa_o9d : CyGlobal.fpa.standard = 1900 ∧ CyGlobal.fpa.reduced = 900 ∧ CyGlobal.fpa.reduced2 = 500 ∧
    CyGlobal.fpa.superReduced = 300 ∧ CyGlobal.fpa.threshold = 15600 := by decide
-- provenance: statute (Excise Law 91(I)/2004 First and Third Schedules; values above)
theorem pin_efk_o9d :
    (CyGlobal.efk.rates.filter (·.good == .cigarettes)).map (fun r => (r.perUnitNum, r.perUnitDen, r.minNum, r.minDen)) = [(110, 2000, 243, 2000)] ∧
    (CyGlobal.efk.rates.filter (·.good == .heatingOil)).map (fun r => (r.perUnitNum, r.perUnitDen)) = [(7473, 100000)] := by decide
