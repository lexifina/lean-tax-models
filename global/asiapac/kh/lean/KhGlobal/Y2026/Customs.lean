import KhGlobal.Customs

/-!
# Cambodia 2026: national customs schedule under Sub-Decree255/2025
Generated from specs/customs255_2026.json.
Art1: «ពី ៧% មក ០%», «ពី ១៥% មក ០%», «ពី ១៥% មក ៧%»,
«ពី ៣៥% មក ៧%», «ពី ៣៥% មក ១៥%» on exactly63 national HS2022 lines.
Art5: «ចាប់ពីថ្ងៃទី០១ ខែមករា ឆ្នាំ២០២៦ តទៅ»; 2025 module stays unchanged.
Other tariff lines retain the earlier WTO2025 source; this is not full consolidation.
Existing unresolved ATIGA scope extends to the new lines. No preference is inferred.
Explicit dates outside2026 are incomplete on the newly sourced lines.
Excise changes under art2, valuation reliefs and other agreements are not added here.
Original pages, URL, hash and condition map
-/
namespace KhGlobal.Y2026
open TaxKernel TaxKernel.Global

def nationalLines255 : List TariffLine :=
  [
    { hs := "01051190", adValoremBp := 0, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ៧% មក ០%»; 01051190: 0% in2026" },
    { hs := "01051290", adValoremBp := 0, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ៧% មក ០%»; 01051290: 0% in2026" },
    { hs := "01051390", adValoremBp := 0, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ៧% មក ០%»; 01051390: 0% in2026" },
    { hs := "01051490", adValoremBp := 0, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ៧% មក ០%»; 01051490: 0% in2026" },
    { hs := "01051590", adValoremBp := 0, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ៧% មក ០%»; 01051590: 0% in2026" },
    { hs := "84713020", adValoremBp := 0, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ៧% មក ០%»; 84713020: 0% in2026" },
    { hs := "84713090", adValoremBp := 0, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ៧% មក ០%»; 84713090: 0% in2026" },
    { hs := "84714110", adValoremBp := 0, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ៧% មក ០%»; 84714110: 0% in2026" },
    { hs := "84714190", adValoremBp := 0, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ៧% មក ០%»; 84714190: 0% in2026" },
    { hs := "84714990", adValoremBp := 0, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ៧% មក ០%»; 84714990: 0% in2026" },
    { hs := "84715010", adValoremBp := 0, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ៧% មក ០%»; 84715010: 0% in2026" },
    { hs := "84715090", adValoremBp := 0, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ៧% មក ០%»; 84715090: 0% in2026" },
    { hs := "84716030", adValoremBp := 0, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ៧% មក ០%»; 84716030: 0% in2026" },
    { hs := "84716040", adValoremBp := 0, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ៧% មក ០%»; 84716040: 0% in2026" },
    { hs := "84716090", adValoremBp := 0, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ៧% មក ០%»; 84716090: 0% in2026" },
    { hs := "84717020", adValoremBp := 0, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ៧% មក ០%»; 84717020: 0% in2026" },
    { hs := "84717030", adValoremBp := 0, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ៧% មក ០%»; 84717030: 0% in2026" },
    { hs := "84717040", adValoremBp := 0, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ៧% មក ០%»; 84717040: 0% in2026" },
    { hs := "84717090", adValoremBp := 0, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ៧% មក ០%»; 84717090: 0% in2026" },
    { hs := "84718010", adValoremBp := 0, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ៧% មក ០%»; 84718010: 0% in2026" },
    { hs := "84718070", adValoremBp := 0, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ៧% មក ០%»; 84718070: 0% in2026" },
    { hs := "84718090", adValoremBp := 0, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ៧% មក ០%»; 84718090: 0% in2026" },
    { hs := "85232911", adValoremBp := 0, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ៧% មក ០%»; 85232911: 0% in2026" },
    { hs := "85235910", adValoremBp := 0, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ៧% មក ០%»; 85235910: 0% in2026" },
    { hs := "85291021", adValoremBp := 0, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ១៥% មក ០%»; 85291021: 0% in2026" },
    { hs := "85291029", adValoremBp := 0, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ១៥% មក ០%»; 85291029: 0% in2026" },
    { hs := "85291030", adValoremBp := 0, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ១៥% មក ០%»; 85291030: 0% in2026" },
    { hs := "85291040", adValoremBp := 0, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ១៥% មក ០%»; 85291040: 0% in2026" },
    { hs := "85291060", adValoremBp := 0, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ១៥% មក ០%»; 85291060: 0% in2026" },
    { hs := "85291093", adValoremBp := 0, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ១៥% មក ០%»; 85291093: 0% in2026" },
    { hs := "85291094", adValoremBp := 0, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ១៥% មក ០%»; 85291094: 0% in2026" },
    { hs := "85291099", adValoremBp := 0, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ១៥% មក ០%»; 85291099: 0% in2026" },
    { hs := "90279000", adValoremBp := 0, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ១៥% មក ០%»; 90279000: 0% in2026" },
    { hs := "70196100", adValoremBp := 700, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ១៥% មក ៧%»; 70196100: 7% in2026" },
    { hs := "70196300", adValoremBp := 700, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ១៥% មក ៧%»; 70196300: 7% in2026" },
    { hs := "70196400", adValoremBp := 700, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ១៥% មក ៧%»; 70196400: 7% in2026" },
    { hs := "70196500", adValoremBp := 700, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ១៥% មក ៧%»; 70196500: 7% in2026" },
    { hs := "70196600", adValoremBp := 700, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ១៥% មក ៧%»; 70196600: 7% in2026" },
    { hs := "70196900", adValoremBp := 700, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ១៥% មក ៧%»; 70196900: 7% in2026" },
    { hs := "84642020", adValoremBp := 700, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ១៥% មក ៧%»; 84642020: 7% in2026" },
    { hs := "85094000", adValoremBp := 700, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ១៥% មក ៧%»; 85094000: 7% in2026" },
    { hs := "85166010", adValoremBp := 700, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ១៥% មក ៧%»; 85166010: 7% in2026" },
    { hs := "96190011", adValoremBp := 700, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ១៥% មក ៧%»; 96190011: 7% in2026" },
    { hs := "96190012", adValoremBp := 700, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ១៥% មក ៧%»; 96190012: 7% in2026" },
    { hs := "96190013", adValoremBp := 700, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ១៥% មក ៧%»; 96190013: 7% in2026" },
    { hs := "96190014", adValoremBp := 700, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ១៥% មក ៧%»; 96190014: 7% in2026" },
    { hs := "96190019", adValoremBp := 700, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ១៥% មក ៧%»; 96190019: 7% in2026" },
    { hs := "96190092", adValoremBp := 700, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ១៥% មក ៧%»; 96190092: 7% in2026" },
    { hs := "96190093", adValoremBp := 700, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ១៥% មក ៧%»; 96190093: 7% in2026" },
    { hs := "96190099", adValoremBp := 700, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ១៥% មក ៧%»; 96190099: 7% in2026" },
    { hs := "32091050", adValoremBp := 700, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ៣៥% មក ៧%»; 32091050: 7% in2026" },
    { hs := "32100091", adValoremBp := 700, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ៣៥% មក ៧%»; 32100091: 7% in2026" },
    { hs := "85165000", adValoremBp := 1500, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ៣៥% មក ១៥%»; 85165000: 15% in2026" },
    { hs := "87021010", adValoremBp := 1500, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ៣៥% មក ១៥%»; 87021010: 15% in2026" },
    { hs := "87021060", adValoremBp := 1500, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ៣៥% មក ១៥%»; 87021060: 15% in2026" },
    { hs := "87022010", adValoremBp := 1500, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ៣៥% មក ១៥%»; 87022010: 15% in2026" },
    { hs := "87022050", adValoremBp := 1500, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ៣៥% មក ១៥%»; 87022050: 15% in2026" },
    { hs := "87023010", adValoremBp := 1500, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ៣៥% មក ១៥%»; 87023010: 15% in2026" },
    { hs := "87023050", adValoremBp := 1500, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ៣៥% មក ១៥%»; 87023050: 15% in2026" },
    { hs := "87024010", adValoremBp := 1500, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ៣៥% មក ១៥%»; 87024010: 15% in2026" },
    { hs := "87024050", adValoremBp := 1500, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ៣៥% មក ១៥%»; 87024050: 15% in2026" },
    { hs := "87029010", adValoremBp := 1500, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ៣៥% មក ១៥%»; 87029010: 15% in2026" },
    { hs := "87029040", adValoremBp := 1500, validFrom := "2026-01-01", statute := "Sub-Decree255(19December2025) art1 andart5: effective1January2026; national HS2022 lines; official GDCE PDF SHA256 5e14fde515accda9f8d56efcb5a30bf1b57d6b59a6c9c6ebd38e1e3efa948fd5; original Khmer/URL/conditions: owners/KH/CUSTOMS255_LAW.md; art1 «ពី ៣៥% មក ១៥%»; 87029040: 15% in2026" }
  ]

def lines26 :=
  (KhGlobal.Customs.tariff.lines.map fun l =>
    if l.hs == "847130" then
      { l with adValoremBp := 0, statute :=
          "Sub-Decree255(19December2025) art1 «ពី ៧% មក ០%» for84713020/84713090; art5 effective1January2026.primary text" }
    else l) ++ nationalLines255

/-- Keep unread origin preferences explicit on the added national lines, as on the prior table. -/
def preferences26 := KhGlobal.Customs.tariff.preferences.map fun p =>
  { p with hsOnly := p.hsOnly ++ nationalLines255.map (fun (l : TariffLine) => l.hs ++ "99999999") }

def tariff26 : TariffRule :=
  { KhGlobal.Customs.tariff with lines := lines26, preferences := preferences26 }

def selected255 (c : CustomsX) : Bool :=
  match hsNormalize c.hsRaw with
  | none => false
  | some hs => hs == "847130" || nationalLines255.any (fun l => hsCovers l.hs hs)

def name26 (c : CustomsX) : String :=
  if selected255 c then "Customs import duty (Sub-Decree255/2025)" else tariff26.name

def outcome26 (g : CanonGlobal) (s : Spend) (x : SpendX) (c : CustomsX) : CustomsOutcome :=
  match tariff26.outcome g s x c with
  | .due b d st =>
    if selected255 c && x.date != "" && (!validDate x.date || dateYear? x.date != some 2026) then
      .unknown "explicit import date is invalid or outside the2026 schedule; source Sub-Decree255art5"
    else .due b d st
  | result => result

def charges26 (g : CanonGlobal) : List Charge :=
  (consumptionC g).zipIdx.filterMap fun ((s, x, c), i) =>
    match outcome26 g s x c with
    | .due b d st =>
      some (charge tariff26.oecd (name26 c) b pos (fun _ => d)
        (event := s!"line {i + 1} ({s.good.name})") (level := tariff26.level)
        (bearer := .consumer) (statute := st))
    | _ => none

def customs26 : Family :=
  { name := "5123 customs import duty (WTO IDB 2025)"
    covers := [.goodsOther]
    run := fun _ g _ => charges26 g }

def customsUnsupported26 (g : CanonGlobal) : List String :=
  (consumptionC g).zipIdx.filterMap fun ((s, x, c), i) =>
    match outcome26 g s x c with
    | .unknown why => some s!"5120 {name26 c}: line {i + 1} ({s.good.name}): {why} (incomplete)"
    | _ => none

#guard nationalLines255.length == 63
#guard lines26.length == KhGlobal.Customs.tariff.lines.length + 63
end KhGlobal.Y2026
