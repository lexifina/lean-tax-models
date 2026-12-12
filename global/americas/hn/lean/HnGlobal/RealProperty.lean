import TaxKernel.Global2

/-!
# Honduras: immovable-property transfer tax evidence boundary, 2025 and 2026

Official SAR Decreto 17-2010 art. 46 (La Gaceta 32,193, 22 April 2010),
https://www.sar.gob.hn/download/decreto-17-2010-no-32193-del-22-de-abril-de-2010-contentivo-de-la-ley-de-fortalecimiento-de-los-ingresos-equidad-social-y-racionalizacion-del-gasto-publico-mediante-la-cual-se-reforman-los-articu/
held `americas/hn/law/sar_decreto17-2010.pdf`, SHA256
cf241bdeefb08e49debedaff387b1d3abef8a79cba236e830125fe9626b93b59:
"Este impuesto se debe pagar sobre el valor de mercado o valor catastral, el que sea
mayor. Cuando no exista valor catastral, se debe pagar sobre el valor declarado."

Official SAR Código 152 filing aid, PDF created 29 June 2026,
https://www.sar.gob.hn/download/ayuda-declaracion-de-impuesto-sobre-tradicion-de-bienes-inmuebles-codigo-152-2/
held `owners/HN/sources/sar_152_help_2026.pdf`, SHA256
956a93e1a671ff802e0b5627cdf26138ea30a020cba21915f2556c6a23149d35:
"El monto del Impuesto de Tradición de Bienes Inmuebles será de uno y medio por
ciento (1.5%) del valor de la transacción" and "El tradente del inmueble, a cuyo cargo
estará el pago del impuesto". This is 2026 authority guidance, not a 2025 rate notice.

Conditions: an onerous immovable transfer is represented by `property.transfers`;
the entity's seller role is an input. The law's choice of market, cadastral or declared
value, the acts/contracts discussed with exemptions in Decreto 82-2004 art. 140,
and the refund after a justified rescission within six months are not all modelled.
That 2004 provision and a 2025 rate publication have not been read in full. No
buyer charge is established. Seller liability is listed without a calculated amount
on both year keys until the remaining conditions can be stated precisely.
-/

namespace HnGlobal.RealProperty
open TaxKernel TaxKernel.Global

def name : String := "4400 impuesto de tradición de inmuebles"

def pending (year : Nat) : TransferLevy :=
  { tax := "Impuesto de tradición de inmuebles"
    side := .seller
    unpriced := some (if year == 2026 then
      "seller is liable under SAR Código 152 guide; valuation and Decreto 82-2004 art. 140 exemption conditions remain unread"
      else "seller is liable under the later SAR guide; 2025 rate and exemption conditions remain unread") }

def family : Family := propertyLevyFamily name [] []

def notes (g : CanonGlobal) : List String := propertyLevyNotes [] [pending g.year] g

end HnGlobal.RealProperty
