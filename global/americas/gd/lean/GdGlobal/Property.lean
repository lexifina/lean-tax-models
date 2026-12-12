import GdGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys

/-!
# GD property family, 2025

Cap. 257B s. 3(1), s. 4(1), s. 17 and s. 7 govern recurrent property tax;
the 2025 rate order and separate values/classes remain unread. The official
IRD tax-menu copy of 17 January 2025 (https://ird.gd/, held
americas/gd/law/ird_home_2025-01-17.html, SHA-256
248905b8cc919051c707b23acc76e6b37aad447ba8eed6964ccf605918a2d29c)
lists taxes administered but is not an exhaustive enactment index. The OECD
Revenue Statistics Grenada table (DSD_REV_LAC@DF_REVGRD v2.1, held
americas/p7t/oecd/GRD.csv, SHA-256
a72d570251491da550487c510bd8dc26e1e850fa53e1b363402bebb570a1c051)
reports 4300 revenue as zero only through 2024. Zero receipts in those years
do not establish legal absence in 2025. Neither source proves that
estate/gift or net-wealth taxes are absent under the 2025 law. Those headings
remain uncomputed until an operative, dated official provision is read.
-/

namespace GdGlobal.Property
open TaxKernel TaxKernel.Global AmerCommon GdGlobal

def families : List Family := []

def absent : List Absent := []

def notes : List String := ["GD 2025: OECD 4200 net-wealth and 4300 estate/gift tax status has not been established from the held law; treatment not computed"]

/-- A property fact describes a held property; a transfer-only record is handled by transfer tax. -/
def hasRecurrentProperty (g : CanonGlobal) : Bool :=
  match propObj? g.raw with
  | none => false
  | some p =>
      (p.getObjVal? TaxKernel.K.«marketValue».name).isOk ||
      (p.getObjVal? TaxKernel.K.«assessedValue».name).isOk ||
      (p.getObjVal? TaxKernel.K.«cadastralValue».name).isOk ||
      (p.getObjVal? TaxKernel.K.«rentalValue».name).isOk ||
      (p.getObjVal? TaxKernel.K.«landArea».name).isOk ||
      (p.getObjVal? TaxKernel.K.«builtArea».name).isOk ||
      (p.getObjVal? TaxKernel.K.«rooms».name).isOk ||
      (p.getObjVal? TaxKernel.K.«use».name).isOk ||
      (p.getObjVal? TaxKernel.K.«ownerOccupied».name).isOk

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (hasRecurrentProperty g) "4100 property tax not computed: Cap. 257B ss. 3-5, 7, 11, 13-14, 17 and S.R.O. 31/2013 require current-year rate by class, separate site and building taxable values, owner on 1 January and exemption/deduction facts; the generic property record does not establish them"


end GdGlobal.Property
