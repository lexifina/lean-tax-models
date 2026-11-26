-- DOC
**Greece.** Κώδικας Φορολογίας Εισοδήματος (ν. 4172/2013) art. 5Γ: 50 % of the income from employment in Greece of a
person who transfers tax residence to Greece is exempt for seven tax years, if not tax resident in Greece in five of
the six years before; on application.
Disposals: the holding period (`heldMonths`) and the year acquired are counted from `acquisitionDate` to the date of sale, for the model's own holding-period rules.
-- RULES
def rules (_yr : String) : Rules :=
  { inbound := [
      { name := "Κίνητρα μεταφοράς φορολογικής κατοικίας (ΚΦΕ άρθρο 5Γ)",
        statute := "ν. 4172/2013 (ΚΦΕ) άρθρο 5Γ: 50 % of employment income exempt for seven tax years; not tax resident in five of the six previous years; on application",
        years := 7, minAbsent := 5, election := true, part := fun w _ => mulBp w 5000 }] }
