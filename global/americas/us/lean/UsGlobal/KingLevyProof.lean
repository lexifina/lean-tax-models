import UsGlobal.KingProperty
import UsGlobal.TableAnchorsKing

namespace UsGlobal.KingProperty

-- provenance: statute (expected rates parsed from the King County Assessor rate books 'Codes and Levies, King County Taxing Districts' 2025 and 2026, law/kc_ratebook25_20261212.pdf / kc_ratebook26_20261212.pdf (kingcounty.gov), pdftotext -layout; parser the build tools)
/-- Every levy code of the 2025 and 2026 rate books that `levyRate` knows has the book's total regular levy rate, and the
model knows 532 of the books' 1,007 codes, which is its number of rows (270 for 2025, 262 for 2026, counted in the file):
so every row of `levyRate` is a row of the official books. -/
theorem levyRate_matches_source :
    (UsKingLevyBook.book.filter (fun (y, c, _) => (levyRate y c).isSome)).all (fun (y, c, v) => levyRate y c == some v) = true ∧
    (UsKingLevyBook.book.filter (fun (y, c, _) => (levyRate y c).isSome)).length = 532 := by decide +kernel

end UsGlobal.KingProperty
