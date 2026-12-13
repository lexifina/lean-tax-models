import UsGlobal.Place
import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import UsGlobal.FamilyIds

/-!
# King County, Washington, ordinary real-property annual levy
Sources fetched 2026-11-26.
RCW 84.52.010(1)-(3), version "Effective until January 1, 2027":
"The rate percent of all taxes ... must be determined, calculated and fixed
by the county assessors ... upon the assessed valuation ... completed tax rolls".
https://app.leg.wa.gov/RCW/default.aspx?cite=84.52.010
SHA256 2be40ec952cb3fa8298b93078cfc1d85a6858b0e9bd552956ff165a53f7df147.
RCW 84.56.010: "amount of said taxes levied and extended" on certified rolls;
"full and sufficient authority ... receive and collect all taxes" (2007 c105 s1).
https://app.leg.wa.gov/RCW/default.aspx?cite=84.56.010
SHA256 3f1a0c30f469eb6eac3e3219441416bc499ad7a052eb46da0c9caef86c6182a6.
WAC 458-19-005(2)(n), effective 2022-02-24, current for 2025 and 2026:
"Levy rate means the dollar amount per thousand dollars of assessed value
applied to taxable property within a taxing district".
https://app.leg.wa.gov/WAC/default.aspx?cite=458-19-005
SHA256 72ff33d886d5b3b0e646d49f4b05fb0f269686a1f59a01824f6f68bc938b2eca.
Each annual locally published rate below has its original quotation, URL and
response hash. 2026 rates are separately read; no 2025 rate is carried forward.

Conditions: year, King County region, real property, taxable T / ordinary
receivable R and a published levy code are modelled. Certified taxable assessed
value, applicable code, absence of senior/disability/current-use relief and
absence of omitted/new-construction adjustments are supplied facts; their
eligibility or assessment is not determined. Special assessments, penalties,
interest and payment balances are not modelled. Dollars are integer outputs;
published five-decimal rates remain exact until the final dollar truncation.
-/
namespace UsGlobal.KingProperty
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

/-- Rates are dollars per $1,000, scaled by 100,000. -/
def levyRate (year : Nat) (code : String) : Option Int :=
  match year, code with
  -- Tax Year: 2025 Levy Code: 0010 Total Levy Rate: $9.19418 Total Senior Rate: $4.21855
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1704900358
  -- SHA256 1a9d310040e8b4d44aa91401857d723a1a087b1fb2722a3c4b377969d6f24942
  | 2025, "0010" => some 919418
  -- Tax Year: 2025 Levy Code: 0011 Total Levy Rate: $9.19418 Total Senior Rate: $4.21855
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=6364001120
  -- SHA256 82a3a3462327dd2114a8fddce4c56fc93f669aa8c2e2b9e448926b0cd500ee71
  | 2025, "0011" => some 919418
  -- Tax Year: 2025 Levy Code: 0013 Total Levy Rate: $9.19418 Total Senior Rate: $4.21855
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=8129700231
  -- SHA256 143b47d9056d0bd1e8e9af18c868cfbcc1881c3a601ecd342e5e6d66e0fc9a10
  | 2025, "0013" => some 919418
  -- Tax Year: 2025 Levy Code: 0016 Total Levy Rate: $9.19418 Total Senior Rate: $4.21855
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=9357000490
  -- SHA256 7edee0e019f9707bfbe0ea9b71a6be2b2cbe3e539a65a2e48f4f28cdd5cb6d9f
  | 2025, "0016" => some 919418
  -- Tax Year: 2025 Levy Code: 0025 Total Levy Rate: $9.19418 Total Senior Rate: $4.21855
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=6414100302
  -- SHA256 b1347091dafba09aaabdc4e70a6cabd98c840c89d16b975ccc8fadad6df54f7e
  | 2025, "0025" => some 919418
  -- Tax Year: 2025 Levy Code: 0051 Total Levy Rate: $10.66734 Total Senior Rate: $4.48292
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3356405390
  -- SHA256 a81d869ae9b8df6eba93c338dfe49f1d83a93c57bac5e7be71460b3988224d7e
  | 2025, "0051" => some 1066734
  -- Tax Year: 2025 Levy Code: 0105 Total Levy Rate: $9.66924 Total Senior Rate: $5.02630
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2321049007
  -- SHA256 8fdcef08246a29b23b5db5e12f94f01434bd22e2d6f36f549da7b00fd0ce75ac
  | 2025, "0105" => some 966924
  -- Tax Year: 2025 Levy Code: 0117 Total Levy Rate: $9.66924 Total Senior Rate: $5.02630
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=9269300050
  -- SHA256 b31b6eed7ca37a0f061c05a4e3c7aa4556e868f08aa6a17ead2946d2fd75203b
  | 2025, "0117" => some 966924
  -- Tax Year: 2025 Levy Code: 0133 Total Levy Rate: $11.21072 Total Senior Rate: $5.02630
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7345200040
  -- SHA256 8a3d624d28ecb80ecf8360d1ed6ff83a5d1a2da332412ff173dc8668febba89c
  | 2025, "0133" => some 1121072
  -- Tax Year: 2025 Levy Code: 0135 Total Levy Rate: $11.04690 Total Senior Rate: $4.86248
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2154000006
  -- SHA256 c18a7648e30e3aab6b476d39e5165e73339106a46c28407234809d83f685541a
  | 2025, "0135" => some 1104690
  -- Tax Year: 2025 Levy Code: 0144 Total Levy Rate: $11.21072 Total Senior Rate: $5.02630
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2868200080
  -- SHA256 abc4d00c6ae616f3dab9c4ad5078e85acf786087c3e82e6f0034bb8811da49d1
  | 2025, "0144" => some 1121072
  -- Tax Year: 2025 Levy Code: 0150 Total Levy Rate: $11.50631 Total Senior Rate: $5.32189
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=9360600154
  -- SHA256 c901e3284c289e6d9e51159fd9ac4d4a44cdb43cf84565a5b19b0c354fa3dc83
  | 2025, "0150" => some 1150631
  -- Tax Year: 2025 Levy Code: 0202 Total Levy Rate: $9.88908 Total Senior Rate: $5.32189
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1841400120
  -- SHA256 b04f777b4ef32715d20507f52edd56bdc80f996c3de01bf0c8cdbf7e387451cc
  | 2025, "0202" => some 988908
  -- Tax Year: 2025 Levy Code: 0217 Total Levy Rate: $10.96883 Total Senior Rate: $5.02630
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1085622540
  -- SHA256 c289fad4ac1b5a5dcd915dca7b6b348392bb0742d535fa06dbde2d686ee20d02
  | 2025, "0217" => some 1096883
  -- Tax Year: 2025 Levy Code: 0330 Total Levy Rate: $7.32598 Total Senior Rate: $3.73908
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2442100585
  -- SHA256 5aa22d269e0103c597ada31e77f7926484d0807921f2bbb2cf1957e0303161fb
  | 2025, "0330" => some 732598
  -- Tax Year: 2025 Levy Code: 0345 Total Levy Rate: $7.36272 Total Senior Rate: $3.73908
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=5176300054
  -- SHA256 beb474c07fb2fa3c8c5bd6e5527de85ac18a684bf4084f612221a974df424f78
  | 2025, "0345" => some 736272
  -- Tax Year: 2025 Levy Code: 0381 Total Levy Rate: $7.62157 Total Senior Rate: $4.03467
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=6072710050
  -- SHA256 08c93a7913d35d1ae555b660e117f562d72aaaf922c71d273793c8fec1a3065a
  | 2025, "0381" => some 762157
  -- Tax Year: 2025 Levy Code: 0390 Total Levy Rate: $8.50474 Total Senior Rate: $3.73908
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=4139420080
  -- SHA256 16b472d60c1b51b586b827a8f9be253a8c20fc1b20677299465871405bc8391c
  | 2025, "0390" => some 850474
  -- Tax Year: 2025 Levy Code: 0395 Total Levy Rate: $7.85439 Total Senior Rate: $3.73908
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=9809500770
  -- SHA256 b7dd587ad49a969ccf3700b5d9b2590f0fdac8e6397cc2d183be0005482d0b43
  | 2025, "0395" => some 785439
  -- Tax Year: 2025 Levy Code: 0816 Total Levy Rate: $9.13583 Total Senior Rate: $4.03467
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3343302090
  -- SHA256 fafd04bb04fb663fe9847e69a26a576fb610fda10b6ca45de4bcbcfe8a5aaf60
  | 2025, "0816" => some 913583
  -- Tax Year: 2025 Levy Code: 0851 Total Levy Rate: $9.16317 Total Senior Rate: $4.61298
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=5056200060
  -- SHA256 5134d3e8c1654eaeff0c639f4bd12983bb9b09b4f82f4606f1b2d2f97de56578
  | 2025, "0851" => some 916317
  -- Tax Year: 2025 Levy Code: 0859 Total Levy Rate: $9.16317 Total Senior Rate: $4.61298
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7446500050
  -- SHA256 c0997d5d4a38b2f66f4868a5d092a3511dc5f925d05e8ab8e4a857d4af25a439
  | 2025, "0859" => some 916317
  -- Tax Year: 2025 Levy Code: 0860 Total Levy Rate: $9.16317 Total Senior Rate: $4.61298
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1036800630
  -- SHA256 87728ba368a96d39c19bdaa3969eae5bd4b410d2339b10d9bc497c1f16566d9c
  | 2025, "0860" => some 916317
  -- Tax Year: 2025 Levy Code: 0870 Total Levy Rate: $9.16317 Total Senior Rate: $4.61298
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=8030500130
  -- SHA256 082478426b8d6c8537acd13a84e25771086430f57091dd3c1031d32f6294b2fb
  | 2025, "0870" => some 916317
  -- Tax Year: 2025 Levy Code: 0877 Total Levy Rate: $9.27873 Total Senior Rate: $4.61298
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=8096600010
  -- SHA256 51a71ea2758264bfd2825721944c3b01684c2e6a98f006a9480ffe13669d95b6
  | 2025, "0877" => some 927873
  -- Tax Year: 2025 Levy Code: 0880 Total Levy Rate: $9.61129 Total Senior Rate: $4.14661
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=4068200016
  -- SHA256 45cf9765cec5c66b6f40f2a833ae5066bd488d8ee5136a4bca8b241191d214a1
  | 2025, "0880" => some 961129
  -- Tax Year: 2025 Levy Code: 0882 Total Levy Rate: $9.61129 Total Senior Rate: $4.14661
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0321069030
  -- SHA256 740e91474485f6bfd748584dea9c3caba6e0991ac78f097cba6c7101d6e41a91
  | 2025, "0882" => some 961129
  -- Tax Year: 2025 Levy Code: 0891 Total Levy Rate: $8.76750 Total Senior Rate: $4.44220
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=9283800275
  -- SHA256 fa126388cf7cf90fd06d33726b56af20cbf264baa0709aa4925a143902c394d3
  | 2025, "0891" => some 876750
  -- Tax Year: 2025 Levy Code: 0905 Total Levy Rate: $8.32071 Total Senior Rate: $4.14661
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1121069092
  -- SHA256 4934eb4e594c18c020e8acb785751ed603c2956ba87f87b173e60c5727611f75
  | 2025, "0905" => some 832071
  -- Tax Year: 2025 Levy Code: 0920 Total Levy Rate: $10.08914 Total Senior Rate: $4.14661
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2221069059
  -- SHA256 fea535f1851084f6dba6419d4e4a7cd8f16471c1f5798790ee2257c7f762601a
  | 2025, "0920" => some 1008914
  -- Tax Year: 2025 Levy Code: 0927 Total Levy Rate: $10.81765 Total Senior Rate: $5.23746
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3841600183
  -- SHA256 7e6cc38ccafe7b6b92ced23fb51ca651fe9e885ea9af346e18cdec8a4035a64f
  | 2025, "0927" => some 1081765
  -- Tax Year: 2025 Levy Code: 0930 Total Levy Rate: $10.81765 Total Senior Rate: $5.23746
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3028200010
  -- SHA256 c4c1948c531a44877533c1d3baa3405da11ed94600f46a3e445bd9e3216e5dea
  | 2025, "0930" => some 1081765
  -- Tax Year: 2025 Levy Code: 0932 Total Levy Rate: $10.81765 Total Senior Rate: $5.23746
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1723049023
  -- SHA256 aaed9d01a1a3fdb44d2911fa902ee1f45be0b2fda6e72d3c146262be3e7a2e1a
  | 2025, "0932" => some 1081765
  -- Tax Year: 2025 Levy Code: 0933 Total Levy Rate: $10.81765 Total Senior Rate: $5.23746
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3028200075
  -- SHA256 c1844f0abb80ecbf42806c0f5c0033dfda15eef3223cbe363397fbd4a8b2da3d
  | 2025, "0933" => some 1081765
  -- Tax Year: 2025 Levy Code: 0937 Total Levy Rate: $10.81765 Total Senior Rate: $5.23746
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2923049289
  -- SHA256 0c2e67282ff2c939d1088577e69e5c13d2e5616035a3b941eeb40e4dbcada3bc
  | 2025, "0937" => some 1081765
  -- Tax Year: 2025 Levy Code: 0941 Total Levy Rate: $10.81765 Total Senior Rate: $5.23746
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2928600275
  -- SHA256 fb94b7fdefb0d8f82ea41f1ac0194e59fe8af811da2394bbc452055e9a1cec78
  | 2025, "0941" => some 1081765
  -- Tax Year: 2025 Levy Code: 0958 Total Levy Rate: $10.66118 Total Senior Rate: $5.24072
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=8103600170
  -- SHA256 08f919d78216744df488ee19d916bf757e8d570cce9f4fd2b8d9ab532b18be62
  | 2025, "0958" => some 1066118
  -- Tax Year: 2025 Levy Code: 0960 Total Levy Rate: $10.66118 Total Senior Rate: $5.24072
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7889600395
  -- SHA256 b98f69b4860ca421949690634878bd4e1c3878cc4d8f270993f2a87a49273ad0
  | 2025, "0960" => some 1066118
  -- Tax Year: 2025 Levy Code: 0961 Total Levy Rate: $10.66118 Total Senior Rate: $5.24072
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=8944030100
  -- SHA256 8742c0645fbc75a41db4c697be3728331df4edfa727615a7ed4b13160ddc92cc
  | 2025, "0961" => some 1066118
  -- Tax Year: 2025 Levy Code: 0971 Total Levy Rate: $8.70167 Total Senior Rate: $4.76450
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1801000010
  -- SHA256 59f56565e156eee296ff8ca20f809b72c50f755bbe393b1a5596fe84f50c9bf6
  | 2025, "0971" => some 870167
  -- Tax Year: 2025 Levy Code: 1031 Total Levy Rate: $6.54381 Total Senior Rate: $3.60498
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2757000070
  -- SHA256 2fd101046e25a42f8719f75acc7533d2c34cb31ca5bec9eec3f9eee0349e22d8
  | 2025, "1031" => some 654381
  -- Tax Year: 2025 Levy Code: 1053 Total Levy Rate: $6.63997 Total Senior Rate: $3.27803
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=8907610040
  -- SHA256 1249d7c34b1f99029488b05b5564f61eba1c9806e3c696f793e8347c38affa5d
  | 2025, "1053" => some 663997
  -- Tax Year: 2025 Levy Code: 1063 Total Levy Rate: $9.04146 Total Senior Rate: $4.71616
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=8092500110
  -- SHA256 f341bc0ed650a1d060034a88b3dc90533bb96cab327feae8e0bbe97c43cbf351
  | 2025, "1063" => some 904146
  -- Tax Year: 2025 Levy Code: 1064 Total Levy Rate: $9.04146 Total Senior Rate: $4.71616
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0252000690
  -- SHA256 c43c22b0bafd7f801b8f67d3c6ee357f6840d5ebc7d775bfc2440d3feb255b5b
  | 2025, "1064" => some 904146
  -- Tax Year: 2025 Levy Code: 1067 Total Levy Rate: $9.04146 Total Senior Rate: $4.71616
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2622059061
  -- SHA256 d9534b8f28b502e26eeb7f5704bc3432aa1c41165fa480991c6304393cee13be
  | 2025, "1067" => some 904146
  -- Tax Year: 2025 Levy Code: 1074 Total Levy Rate: $9.66773 Total Senior Rate: $5.17247
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=5067400062
  -- SHA256 325d23a2577f795fa3a51f4b39e9b4e365a2978a16db03744c5eb176e19eb366
  | 2025, "1074" => some 966773
  -- Tax Year: 2025 Levy Code: 1076 Total Levy Rate: $9.66773 Total Senior Rate: $5.17247
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3295710140
  -- SHA256 931b64c067fac9c8c70085baed397582a681e997d38fe1346bfd28100b2bcaeb
  | 2025, "1076" => some 966773
  -- Tax Year: 2025 Levy Code: 1080 Total Levy Rate: $9.66773 Total Senior Rate: $5.17247
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7204200120
  -- SHA256 7477b7ba94cc5a97e575461f314042b90ef7fdf9cc3eb7114d1f1073ab116532
  | 2025, "1080" => some 966773
  -- Tax Year: 2025 Levy Code: 1107 Total Levy Rate: $10.68714 Total Senior Rate: $5.17247
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0822049090
  -- SHA256 14056aa540f6f19a38e2e1eab872e9f092426d429a6cbe8fe24b526be94e9505
  | 2025, "1107" => some 1068714
  -- Tax Year: 2025 Levy Code: 1126 Total Levy Rate: $10.68714 Total Senior Rate: $5.17247
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3380500590
  -- SHA256 53b6836431dd5a22df49b044db6157ecf4b02baea7d8c6dea6e1474b3cf4506f
  | 2025, "1126" => some 1068714
  -- Tax Year: 2025 Levy Code: 1141 Total Levy Rate: $10.68714 Total Senior Rate: $5.17247
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7893200530
  -- SHA256 34cf94685e92235f27526770726fa248dea2d7730e511b2160b2fb8d9d13ac90
  | 2025, "1141" => some 1068714
  -- Tax Year: 2025 Levy Code: 1155 Total Levy Rate: $8.72758 Total Senior Rate: $4.73437
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2131200640
  -- SHA256 709f17ae8e5c700222d298b22ed59cfc80c61ab2f944d39ebeb6f92501389e86
  | 2025, "1155" => some 872758
  -- Tax Year: 2025 Levy Code: 1175 Total Levy Rate: $9.58768 Total Senior Rate: $5.41358
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3701900015
  -- SHA256 76285b44ea8080addaa1eb8f35b04c01659925d35ec86955963596f5a57194a3
  | 2025, "1175" => some 958768
  -- Tax Year: 2025 Levy Code: 1190 Total Levy Rate: $9.15380 Total Senior Rate: $4.65854
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0121039018
  -- SHA256 a8ae9c7d854c6638989276d2ec40206aeafeb7d4119bd057fafca192b4ff476d
  | 2025, "1190" => some 915380
  -- Tax Year: 2025 Levy Code: 1198 Total Levy Rate: $9.15380 Total Senior Rate: $4.65854
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7575610800
  -- SHA256 0c92e9cdfbb0c5de53e9a9465f9f1158c9a8db6ac194b3dbebde0a982a769f17
  | 2025, "1198" => some 915380
  -- Tax Year: 2025 Levy Code: 1204 Total Levy Rate: $9.15380 Total Senior Rate: $4.65854
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=4166600381
  -- SHA256 58b25d2b6ec06063754efd6a948ae896f5d6d6332e8726f9db6377d452f7adde
  | 2025, "1204" => some 915380
  -- Tax Year: 2025 Levy Code: 1205 Total Levy Rate: $9.15380 Total Senior Rate: $4.65854
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7853600171
  -- SHA256 0ab4636e32e8a7cbcef0459f4b97ab75d112613862e1ed09695203be8dc05e4c
  | 2025, "1205" => some 915380
  -- Tax Year: 2025 Levy Code: 1239 Total Levy Rate: $9.17546 Total Senior Rate: $4.38784
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7715650010
  -- SHA256 cd10242da8d57af8b8549284d99feb7936afdb13ccc98a479655e0b092b2947c
  | 2025, "1239" => some 917546
  -- Tax Year: 2025 Levy Code: 1245 Total Levy Rate: $9.17546 Total Senior Rate: $4.38784
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7740100031
  -- SHA256 8cb903922919c8e15f3bd7ce86b949d95295b2d0851d31d3b64e7510bd3497e6
  | 2025, "1245" => some 917546
  -- Tax Year: 2025 Levy Code: 1256 Total Levy Rate: $9.17546 Total Senior Rate: $4.38784
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7718100065
  -- SHA256 e81ea3afd05bac3e883544ccd7026cfad2fbe1f297b3f68a39ce845e72718bd2
  | 2025, "1256" => some 917546
  -- Tax Year: 2025 Levy Code: 1294 Total Levy Rate: $9.17546 Total Senior Rate: $4.38784
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=4400700060
  -- SHA256 103973c4fc41ac80033181d8bed7de0dbbdc55d6f2fbdce7552f29148fb5d4f8
  | 2025, "1294" => some 917546
  -- Tax Year: 2025 Levy Code: 1318 Total Levy Rate: $9.17546 Total Senior Rate: $4.38784
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=4400700510
  -- SHA256 03bdfb15ff632443763744b5bf278f88f2f67b6a9b1a51c8ba6e1d7d48bdb569
  | 2025, "1318" => some 917546
  -- Tax Year: 2025 Levy Code: 1343 Total Levy Rate: $6.25763 Total Senior Rate: $2.89569
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3534900255
  -- SHA256 d752c791f436345bb564abb301c6596c79b3d08c2e8aea088cfa94f6f0f8e227
  | 2025, "1343" => some 625763
  -- Tax Year: 2025 Levy Code: 1405 Total Levy Rate: $8.23167 Total Senior Rate: $3.59553
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=9315850780
  -- SHA256 1dd4be3cc87c77334bd81d9ae1767c621afe45f16a9cef861f1cf2eb8f5fbbf3
  | 2025, "1405" => some 823167
  -- Tax Year: 2025 Levy Code: 1436 Total Levy Rate: $8.23167 Total Senior Rate: $3.59553
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2224069112
  -- SHA256 3bf3f5b2a9ec573f6425b587f086a12997322bdeb1f2927cf40fc214130fa979
  | 2025, "1436" => some 823167
  -- Tax Year: 2025 Levy Code: 1437 Total Levy Rate: $8.23167 Total Senior Rate: $3.59553
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2599600140
  -- SHA256 7521c71c81ddee057963aef0beede06634074d71770b0415ebc1850d93dd8d7f
  | 2025, "1437" => some 823167
  -- Tax Year: 2025 Levy Code: 1442 Total Levy Rate: $9.29427 Total Senior Rate: $4.61556
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0200300250
  -- SHA256 e6279039d4584e65718c6a3cd469c7a13eddc6d4d27d8fd76ed3c1eb6c77e82f
  | 2025, "1442" => some 929427
  -- Tax Year: 2025 Levy Code: 1451 Total Levy Rate: $9.29809 Total Senior Rate: $4.89704
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=8857601070
  -- SHA256 7fa0be5876279d63816ee8e288023f25738da772459f3d847ec333a0cdd8405d
  | 2025, "1451" => some 929809
  -- Tax Year: 2025 Levy Code: 1452 Total Levy Rate: $9.29809 Total Senior Rate: $4.89704
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=9292900300
  -- SHA256 ad5b7a15a182a12caf8f75533d03549702c532d650dec434cd9a65ce2d9c3eee
  | 2025, "1452" => some 929809
  -- Tax Year: 2025 Levy Code: 1453 Total Levy Rate: $9.29809 Total Senior Rate: $4.89704
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=9392500240
  -- SHA256 24b7bd45650b26102936b4868b7bf19354acc2023e14b89d506861e39d75a3e7
  | 2025, "1453" => some 929809
  -- Tax Year: 2025 Levy Code: 1457 Total Levy Rate: $9.29809 Total Senior Rate: $4.89704
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1310900230
  -- SHA256 d8c74ca45bfe4b93d1e96ba306d9ea661a2ffc74c45dc8c282360670293af5a4
  | 2025, "1457" => some 929809
  -- Tax Year: 2025 Levy Code: 1468 Total Levy Rate: $10.31750 Total Senior Rate: $4.89704
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3602400186
  -- SHA256 915b6193300c7f7d440c87d4b7b821e3be5ba2b064f41ef199c9aeb4147790e8
  | 2025, "1468" => some 1031750
  -- Tax Year: 2025 Levy Code: 1470 Total Levy Rate: $10.31750 Total Senior Rate: $4.89704
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7523800030
  -- SHA256 b6dedc26201b03dad5406b6f872bb927de4556e486f4c6f2f27909dfa14812eb
  | 2025, "1470" => some 1031750
  -- Tax Year: 2025 Levy Code: 1516 Total Levy Rate: $9.51793 Total Senior Rate: $5.19263
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3422059140
  -- SHA256 5a46edcac3f447c2e6be2c9559ab3b217e9e50ded33f646e42159b802bda5372
  | 2025, "1516" => some 951793
  -- Tax Year: 2025 Levy Code: 1519 Total Levy Rate: $9.51793 Total Senior Rate: $5.19263
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1079470040
  -- SHA256 1f94cb4a7ce4ca2b22c1a79b8bcf22ed38ded44fd6174e227d5ec23a16cb8c78
  | 2025, "1519" => some 951793
  -- Tax Year: 2025 Levy Code: 1524 Total Levy Rate: $9.51793 Total Senior Rate: $5.19263
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0722059091
  -- SHA256 c76dbaec069c0ac4f4edea3f8b9746d921dd0c85ffdad64966ff116dec2342b2
  | 2025, "1524" => some 951793
  -- Tax Year: 2025 Levy Code: 1526 Total Levy Rate: $9.51793 Total Senior Rate: $5.19263
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2822059157
  -- SHA256 96f7e675a160b23db5861b574b24ef5fb40936f8ed48cb91497b9c97f0ae48d9
  | 2025, "1526" => some 951793
  -- Tax Year: 2025 Levy Code: 1564 Total Levy Rate: $9.51793 Total Senior Rate: $5.19263
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2822059309
  -- SHA256 7766b0d0b1983f0d96f2b93561147aa8dc3e39065442b3d621b1c1facaa67f1d
  | 2025, "1564" => some 951793
  -- Tax Year: 2025 Levy Code: 1565 Total Levy Rate: $9.51793 Total Senior Rate: $5.19263
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2222059101
  -- SHA256 a00254034df33b0b3d7aaf4e4ef44398f9fb9778a1624a9b6065c3f53b65018a
  | 2025, "1565" => some 951793
  -- Tax Year: 2025 Levy Code: 1701 Total Levy Rate: $7.93922 Total Senior Rate: $3.88034
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1239401182
  -- SHA256 96d2456031cbff2bf41702f94f9e098477dcfb34fcab20b740d4ffc0ea258999
  | 2025, "1701" => some 793922
  -- Tax Year: 2025 Levy Code: 1705 Total Levy Rate: $7.93922 Total Senior Rate: $3.88034
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=8946780060
  -- SHA256 7f48783f6567c89feb06ef266d2a44ca6351efab0f546b2250671d866ebb6e00
  | 2025, "1705" => some 793922
  -- Tax Year: 2025 Levy Code: 1708 Total Levy Rate: $7.93922 Total Senior Rate: $3.88034
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3275730030
  -- SHA256 db0ed42aa49419a8930bd530edef2a4663a22ee8733a2aebcbd1d594b480925a
  | 2025, "1708" => some 793922
  -- Tax Year: 2025 Levy Code: 1709 Total Levy Rate: $8.50589 Total Senior Rate: $3.90765
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1049010100
  -- SHA256 60e4c5b086d8b8a9627b7a837d4887d6456a456c2ed7eb0327812076a1e38245
  | 2025, "1709" => some 850589
  -- Tax Year: 2025 Levy Code: 1710 Total Levy Rate: $8.50589 Total Senior Rate: $3.90765
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3876441730
  -- SHA256 53f2b50db40dab350a1bd7e8a389475c731ad2c12f9dc4f723e24d9bd8886d15
  | 2025, "1710" => some 850589
  -- Tax Year: 2025 Levy Code: 1743 Total Levy Rate: $7.93922 Total Senior Rate: $3.88034
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2726059057
  -- SHA256 0fed79a55a0fea3b58a883e009680c9ab3b16aa203449beec9832c7e9cf73909
  | 2025, "1743" => some 793922
  -- Tax Year: 2025 Levy Code: 1746 Total Levy Rate: $7.93922 Total Senior Rate: $3.88034
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=9360650040
  -- SHA256 334af5e5dc571ca1276a619a680602f9402e940f4ee47316cb562c2f86d36bcf
  | 2025, "1746" => some 793922
  -- Tax Year: 2025 Levy Code: 1760 Total Levy Rate: $7.41081 Total Senior Rate: $3.88034
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1925059190
  -- SHA256 47171c92ba7ff6453fbc2c510ac245c089083c6d6691a89fd3617275eb546ba7
  | 2025, "1760" => some 741081
  -- Tax Year: 2025 Levy Code: 1806 Total Levy Rate: $7.93922 Total Senior Rate: $3.88034
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1310920640
  -- SHA256 66609e40e513e5d162f6f730f4659a47e3140d3a7cfedcf88964ac8c783b76b4
  | 2025, "1806" => some 793922
  -- Tax Year: 2025 Levy Code: 1813 Total Levy Rate: $10.75835 Total Senior Rate: $4.92379
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=6817510120
  -- SHA256 8e0ae7ff14becb36db23f45586dba31c63e18e46a5c4c1bc8daea2d7a25b733d
  | 2025, "1813" => some 1075835
  -- Tax Year: 2025 Levy Code: 1818 Total Levy Rate: $10.75835 Total Senior Rate: $4.92379
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2700200070
  -- SHA256 08d0f781e82df683f53e8fa6d4f75f20d3e120c4635e61820c02aa804c0f46e3
  | 2025, "1818" => some 1075835
  -- Tax Year: 2025 Levy Code: 1821 Total Levy Rate: $10.75835 Total Senior Rate: $4.92379
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1545804710
  -- SHA256 f6019775bc482b04cfbc45eceaa415818a5f34d8fe7263adfd4b5a4941329109
  | 2025, "1821" => some 1075835
  -- Tax Year: 2025 Levy Code: 1836 Total Levy Rate: $6.98294 Total Senior Rate: $3.43657
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7397300211
  -- SHA256 f3d04e23fcda096c894adda8f07b5f67b99f43ed15cdc7475b913d7a025aedcb
  | 2025, "1836" => some 698294
  -- Tax Year: 2025 Levy Code: 1848 Total Levy Rate: $10.22698 Total Senior Rate: $5.64621
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3221049161
  -- SHA256 738a7b49ae0f307928139ebd7aaf3d00beb7eb4a0a4ddce14a67c14bb05b3e5e
  | 2025, "1848" => some 1022698
  -- Tax Year: 2025 Levy Code: 1860 Total Levy Rate: $10.57704 Total Senior Rate: $5.64621
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1874000530
  -- SHA256 e8d5b8ea0080735ba3741d9ba2a68166cdb03dc47c0824aa6edb274dc91a2cd2
  | 2025, "1860" => some 1057704
  -- Tax Year: 2025 Levy Code: 1864 Total Levy Rate: $8.94531 Total Senior Rate: $4.06911
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2216110070
  -- SHA256 9deaf56795cda3632d65d5c0ccdc9df8e16c4c9b4732b16310492582d6772e87
  | 2025, "1864" => some 894531
  -- Tax Year: 2025 Levy Code: 1865 Total Levy Rate: $9.24090 Total Senior Rate: $4.36470
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3345100137
  -- SHA256 e9ad84893c59e7d9eca31a3c79d6aff50cedb98361e9f07d15083be8b0b2c9c3
  | 2025, "1865" => some 924090
  -- Tax Year: 2025 Levy Code: 1870 Total Levy Rate: $8.44599 Total Senior Rate: $3.90529
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7237501250
  -- SHA256 6f49ff9d7dd335f54ae3125fdfa79c31b8aa5c6873e49042c002ddde77458840
  | 2025, "1870" => some 844599
  -- Tax Year: 2025 Levy Code: 1872 Total Levy Rate: $8.60981 Total Senior Rate: $4.06911
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7135521170
  -- SHA256 72c554fb992333b99a13d7b5587d2327f76399075da614c8f354e3358005fd0e
  | 2025, "1872" => some 860981
  -- Tax Year: 2025 Levy Code: 1883 Total Levy Rate: $11.76777 Total Senior Rate: $6.18758
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=6116500460
  -- SHA256 bb94b4aef392f8e8fddf6620495ab1a6331c056db282906892ac1d4a79e12d79
  | 2025, "1883" => some 1176777
  -- Tax Year: 2025 Levy Code: 1884 Total Levy Rate: $11.76777 Total Senior Rate: $6.18758
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2009000820
  -- SHA256 b721a93e1fdaa7e92d6d29605affe8b3f68fc3d172700b7fa272e99a106fa4ad
  | 2025, "1884" => some 1176777
  -- Tax Year: 2025 Levy Code: 1898 Total Levy Rate: $11.76777 Total Senior Rate: $6.18758
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3123049203
  -- SHA256 29e27c8c547f7fa260695087ebd217af435d46aff879f6a29de40792431e69df
  | 2025, "1898" => some 1176777
  -- Tax Year: 2025 Levy Code: 1925 Total Levy Rate: $9.24683 Total Senior Rate: $4.29890
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1523089045
  -- SHA256 837b84af13e83b4e4700519cbb1b1f1f3ab0b20490fb1ead9f576ec8f0dfc0cc
  | 2025, "1925" => some 924683
  -- Tax Year: 2025 Levy Code: 1928 Total Levy Rate: $9.31264 Total Senior Rate: $4.29890
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1442900200
  -- SHA256 3f0940f3084e96d102e1ec4a3d7258701f46dcf4cdea7eb6d5d09581d9f00367
  | 2025, "1928" => some 931264
  -- Tax Year: 2025 Levy Code: 1950 Total Levy Rate: $9.48838 Total Senior Rate: $4.49538
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3353404350
  -- SHA256 b732f5842ab64190589569d888abf08eacfe3af1221f3480b87d464cb7730718
  | 2025, "1950" => some 948838
  -- Tax Year: 2025 Levy Code: 1960 Total Levy Rate: $10.67980 Total Senior Rate: $4.49538
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=8856003721
  -- SHA256 d8235627d3b9f5494fde39d1564c4972aace32631ccf2956c64d858a6f89636f
  | 2025, "1960" => some 1067980
  -- Tax Year: 2025 Levy Code: 2010 Total Levy Rate: $7.31725 Total Senior Rate: $3.95531
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=8917100186
  -- SHA256 e01281a8c0dcb51931da7d612f2db32e75505282e3093347ae82686a21d1712a
  | 2025, "2010" => some 731725
  -- Tax Year: 2025 Levy Code: 2017 Total Levy Rate: $7.84566 Total Senior Rate: $3.95531
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1246700131
  -- SHA256 9c56c456f3e1b2f8eaac13d56127b197b955f6b2d52472473a246812d788e096
  | 2025, "2017" => some 784566
  -- Tax Year: 2025 Levy Code: 2025 Total Levy Rate: $7.84566 Total Senior Rate: $3.95531
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7804180160
  -- SHA256 6817d3abcc68ade9554fa85d947d8b3e480c354283d5ad45881343ad86bfe5ed
  | 2025, "2025" => some 784566
  -- Tax Year: 2025 Levy Code: 2100 Total Levy Rate: $10.02114 Total Senior Rate: $5.14494
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1505800030
  -- SHA256 f9e34e14fcbea02462b1eb7c851b78a457af1ea2b44e2fc5d1da1569a798a2fd
  | 2025, "2100" => some 1002114
  -- Tax Year: 2025 Levy Code: 2120 Total Levy Rate: $10.02114 Total Senior Rate: $5.14494
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=6806100410
  -- SHA256 606fb00041ad042e4fb46b7ec6d14d7e76a1bcf8983441675d15cdd06baa2063
  | 2025, "2120" => some 1002114
  -- Tax Year: 2025 Levy Code: 2124 Total Levy Rate: $10.02114 Total Senior Rate: $5.14494
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0903000060
  -- SHA256 3ae1337d682fb52e3260a224e969f0f0ff3c53dca9da58f77c5d94143c67a8d9
  | 2025, "2124" => some 1002114
  -- Tax Year: 2025 Levy Code: 2128 Total Levy Rate: $10.02114 Total Senior Rate: $5.14494
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=6196600540
  -- SHA256 f3e13bd2da61cac0934a080d8600a07860dae98908b42abc4744ddfd8fa1a017
  | 2025, "2128" => some 1002114
  -- Tax Year: 2025 Levy Code: 2135 Total Levy Rate: $9.39005 Total Senior Rate: $4.84935
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0323059019
  -- SHA256 b8625de6302e02fe4c28f55a9bf35f83fed81b6509894b29120c96090aae1c43
  | 2025, "2135" => some 939005
  -- Tax Year: 2025 Levy Code: 2145 Total Levy Rate: $10.02114 Total Senior Rate: $5.14494
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7787890350
  -- SHA256 6f50c818deb603231eaaeda09c4a66a07d72a4feded0208cf5ea810077a63d12
  | 2025, "2145" => some 1002114
  -- Tax Year: 2025 Levy Code: 2151 Total Levy Rate: $10.02114 Total Senior Rate: $5.14494
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=6011200640
  -- SHA256 18302e3507c2623eb9ccb5a6c23694735da294311a59c1e336935dab11d9924b
  | 2025, "2151" => some 1002114
  -- Tax Year: 2025 Levy Code: 2163 Total Levy Rate: $9.22623 Total Senior Rate: $4.68553
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=5214520170
  -- SHA256 854f07774e3fccd84d8b40366a1eddaa01775abfaa3a50cda99b713c1d3b7794
  | 2025, "2163" => some 922623
  -- Tax Year: 2025 Levy Code: 2167 Total Levy Rate: $9.47024 Total Senior Rate: $5.14494
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=6623400231
  -- SHA256 8a68a8713745fb2dd9e258fc07e46a2f0b04bc87e532334026bb8b6892d51404
  | 2025, "2167" => some 947024
  -- Tax Year: 2025 Levy Code: 2170 Total Levy Rate: $9.47024 Total Senior Rate: $5.14494
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0622059001
  -- SHA256 26e1c673e372408af084251a0c53b4a93d4a6f3ff5c2bbbcfcdcf4a2c97cf5e5
  | 2025, "2170" => some 947024
  -- Tax Year: 2025 Levy Code: 2174 Total Levy Rate: $8.66331 Total Senior Rate: $4.08587
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1524069062
  -- SHA256 d6b8bf3dc6a5f6e745ad48e7e8196a1e9b1d7ab0a6bdb858f2c7e827c07cd100
  | 2025, "2174" => some 866331
  -- Tax Year: 2025 Levy Code: 2187 Total Levy Rate: $7.95622 Total Senior Rate: $4.06587
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7504021600
  -- SHA256 ad2110885e09e883c75c44cd3354321bdeab530028186cb9d2bae78dd84d776d
  | 2025, "2187" => some 795622
  -- Tax Year: 2025 Levy Code: 2202 Total Levy Rate: $8.62657 Total Senior Rate: $4.08587
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7796120160
  -- SHA256 5026707a5a5139805a46e84048367effffca6aa08abd55624aacb32ab618c9d8
  | 2025, "2202" => some 862657
  -- Tax Year: 2025 Levy Code: 2204 Total Levy Rate: $8.12004 Total Senior Rate: $4.22969
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7504400820
  -- SHA256 c87ffae24d529016f4d3a6d8ce811ad0e8fbf5dc4032791f7a3664c8ee080b0b
  | 2025, "2204" => some 812004
  -- Tax Year: 2025 Levy Code: 2208 Total Levy Rate: $8.12004 Total Senior Rate: $4.22969
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2025069080
  -- SHA256 87eb0ed7d900fbcb68f686c9b600a0ca02b44c6690fae17d8ecb811860071e8a
  | 2025, "2208" => some 812004
  -- Tax Year: 2025 Levy Code: 2209 Total Levy Rate: $8.12004 Total Senior Rate: $4.22969
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1240700075
  -- SHA256 4f623d558c887b30018ba833040c026b23ec313e0369a92af462ae86e655c994
  | 2025, "2209" => some 812004
  -- Tax Year: 2025 Levy Code: 2210 Total Levy Rate: $10.57364 Total Senior Rate: $5.15318
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=4439200055
  -- SHA256 f640212d976eddf8adc54711415b44ae4400c802bb377b09211cad5efe9b4949
  | 2025, "2210" => some 1057364
  -- Tax Year: 2025 Levy Code: 2211 Total Levy Rate: $10.57364 Total Senior Rate: $5.15318
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0322049058
  -- SHA256 3e90f3884ce629ac8018d6db1a79929ece743ac2399e10f12a94ad9adfd1e28c
  | 2025, "2211" => some 1057364
  -- Tax Year: 2025 Levy Code: 2212 Total Levy Rate: $10.57364 Total Senior Rate: $5.15318
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0040000055
  -- SHA256 2bc318eee852a1e2a3b1075e11750b85ad4b1c409132c19a4bcd3e4a266565a1
  | 2025, "2212" => some 1057364
  -- Tax Year: 2025 Levy Code: 2216 Total Levy Rate: $10.57364 Total Senior Rate: $5.15318
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=6083000109
  -- SHA256 f3fa0ef5c5322af6c1a069160097301d6f0e63c604020ce529adabf5472f3a38
  | 2025, "2216" => some 1057364
  -- Tax Year: 2025 Levy Code: 2225 Total Levy Rate: $10.86923 Total Senior Rate: $5.44877
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=8125200130
  -- SHA256 fe2f20cdaa987a3dc9f85123603114c87120ce0502fc9672fb1798383202916b
  | 2025, "2225" => some 1086923
  -- Tax Year: 2025 Levy Code: 2226 Total Levy Rate: $10.57364 Total Senior Rate: $5.15318
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=5379804570
  -- SHA256 47adac35db14acfef298d9b0a39afe44b9a9ac5f1060b75a832a271b6a96f835
  | 2025, "2226" => some 1057364
  -- Tax Year: 2025 Levy Code: 2228 Total Levy Rate: $10.57364 Total Senior Rate: $5.15318
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1022049193
  -- SHA256 0ad2755cb84f072804498e43635c710a5fd55e9c8ccffa55b2d29ecda54e4d3c
  | 2025, "2228" => some 1057364
  -- Tax Year: 2025 Levy Code: 2230 Total Levy Rate: $10.86923 Total Senior Rate: $5.44877
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7684000090
  -- SHA256 ee063c2599991fa53659d06172ec0e8c60ba0ad8c873ccc774a42d0c7327368a
  | 2025, "2230" => some 1086923
  -- Tax Year: 2025 Levy Code: 2231 Total Levy Rate: $10.57364 Total Senior Rate: $5.15318
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0240000182
  -- SHA256 d2bce0377fd4215d8bd5ac6428194725727102743afebb58376eaaae6da27a1b
  | 2025, "2231" => some 1057364
  -- Tax Year: 2025 Levy Code: 2232 Total Levy Rate: $10.86923 Total Senior Rate: $5.44877
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3423049348
  -- SHA256 28515cdb6fe8a055d295db65b6e54c2ac44fed1f72faf5afc77acc28ea186ac5
  | 2025, "2232" => some 1086923
  -- Tax Year: 2025 Levy Code: 2252 Total Levy Rate: $9.77407 Total Senior Rate: $5.44877
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7330050310
  -- SHA256 e72e3bf07f4388b54ad2ccc90a50011763fdb6a3a9cc5c1c82cc5b6ae457a295
  | 2025, "2252" => some 977407
  -- Tax Year: 2025 Levy Code: 2263 Total Levy Rate: $10.14219 Total Senior Rate: $4.67779
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1527000040
  -- SHA256 4a717281d7ba56a779ae7712154a5be2308009e826e971975885ccfdd0551c2c
  | 2025, "2263" => some 1014219
  -- Tax Year: 2025 Levy Code: 2266 Total Levy Rate: $10.14219 Total Senior Rate: $4.67779
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3670500725
  -- SHA256 36e2a4d773766133ca8aae769fd61506104fed18ba1b54b6870999ef0f906f8a
  | 2025, "2266" => some 1014219
  -- Tax Year: 2025 Levy Code: 2270 Total Levy Rate: $6.96447 Total Senior Rate: $4.75848
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2626119065
  -- SHA256 37a6e0e918042843791f68c0344f838d91a15d95b334e22a6721b66a827d4604
  | 2025, "2270" => some 696447
  -- Tax Year: 2025 Levy Code: 2277 Total Levy Rate: $9.52255 Total Senior Rate: $4.80795
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7853420240
  -- SHA256 eb45a23158087b5835f6cb72e71af5bbea063df54f94634cb8ac5c3ff64b254c
  | 2025, "2277" => some 952255
  -- Tax Year: 2025 Levy Code: 2320 Total Levy Rate: $11.45334 Total Senior Rate: $5.53335
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=5379200232
  -- SHA256 49adb6a28c8d801e1efc54622db1e53cf4a6c4d765014175b4bb211dd2d4e98b
  | 2025, "2320" => some 1145334
  -- Tax Year: 2025 Levy Code: 2326 Total Levy Rate: $11.15775 Total Senior Rate: $5.23776
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=5379800245
  -- SHA256 801b29d6444327b96d81e057179e0d86270d8536c1ea980c3ee3ab88cd367c33
  | 2025, "2326" => some 1115775
  -- Tax Year: 2025 Levy Code: 2401 Total Levy Rate: $10.82271 Total Senior Rate: $5.23776
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0040000520
  -- SHA256 178a53b87bcda6a98c781720a3228f225f0adc8094df9a9c40b4507652a0e810
  | 2025, "2401" => some 1082271
  -- Tax Year: 2025 Levy Code: 2405 Total Levy Rate: $11.11830 Total Senior Rate: $5.53335
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2623049096
  -- SHA256 8b3dfb864fde43ebe7fe1480922bc6d05bd6e161330dbde936881a07727acad4
  | 2025, "2405" => some 1111830
  -- Tax Year: 2025 Levy Code: 2406 Total Levy Rate: $10.82271 Total Senior Rate: $5.23776
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2386600050
  -- SHA256 6d2cef021c5534b31aa8e4ef6dd91649ae076feb329645a8d25700a9039a23a8
  | 2025, "2406" => some 1082271
  -- Tax Year: 2025 Levy Code: 2408 Total Levy Rate: $10.82271 Total Senior Rate: $5.23776
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3365900240
  -- SHA256 2e9421187c7966c88221613b1b0db3a8315ad10d31430b2795585b6a7ae58bae
  | 2025, "2408" => some 1082271
  -- Tax Year: 2025 Levy Code: 2413 Total Levy Rate: $10.82271 Total Senior Rate: $5.23776
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0042000264
  -- SHA256 1004c0a727c5bf72290822a33baafeb2494dc9f62f0e9ee2f063aa9feddd0368
  | 2025, "2413" => some 1082271
  -- Tax Year: 2025 Levy Code: 2421 Total Levy Rate: $11.11830 Total Senior Rate: $5.53335
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=8125200390
  -- SHA256 2de1905a8cc3a668da6b299d1ddf8ffddb86687b045917e0136a0c7870ce60cd
  | 2025, "2421" => some 1111830
  -- Tax Year: 2025 Levy Code: 2423 Total Levy Rate: $10.82271 Total Senior Rate: $5.23776
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=8108600685
  -- SHA256 c4737e8cdcf61b669c84fc9f5471115574f27d87170faeeadef83ce7478b9066
  | 2025, "2423" => some 1082271
  -- Tax Year: 2025 Levy Code: 2426 Total Levy Rate: $10.90908 Total Senior Rate: $5.53335
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0005800028
  -- SHA256 cccdc12a21f86e204b2770a24717df1983e02d16f2746365c8e9ff7dacd7a827
  | 2025, "2426" => some 1090908
  -- Tax Year: 2025 Levy Code: 2430 Total Levy Rate: $9.07998 Total Senior Rate: $5.23776
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=6874200465
  -- SHA256 53271f554c10cfeee10ad3f6c60555ea4e4dca4c03043501a286b1a6ba95b404
  | 2025, "2430" => some 907998
  -- Tax Year: 2025 Levy Code: 2505 Total Levy Rate: $8.66844 Total Senior Rate: $4.23873
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0226059140
  -- SHA256 2207e18826f16e9189c56081c27818e4c9bd84cf6d31bdc1ca7399cd11a7038c
  | 2025, "2505" => some 866844
  -- Tax Year: 2025 Levy Code: 2660 Total Levy Rate: $6.39858 Total Senior Rate: $3.03664
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0540100075
  -- SHA256 28d918bdbd35d1fe53a2640dc1701f2ea61798d02fae4b416f72b0adea1bcca0
  | 2025, "2660" => some 639858
  -- Tax Year: 2025 Levy Code: 2670 Total Levy Rate: $6.54240 Total Senior Rate: $3.18046
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=9808100183
  -- SHA256 024e5b60234e784ab2d17ec9ec843d308924aff84e3907e25db12604240ce7e0
  | 2025, "2670" => some 654240
  -- Tax Year: 2025 Levy Code: 3015 Total Levy Rate: $8.62170 Total Senior Rate: $5.27901
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2185000495
  -- SHA256 d17915fa15416f14347a082760ff855e345122bf03e5c48a324af6476bd4ada6
  | 2025, "3015" => some 862170
  -- Tax Year: 2025 Levy Code: 3305 Total Levy Rate: $9.77989 Total Senior Rate: $5.28463
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=4016800040
  -- SHA256 acd238654117b085e115b855a6cc3234bf455d476c1b7351fd1a5f238034b6b0
  | 2025, "3305" => some 977989
  -- Tax Year: 2025 Levy Code: 3415 Total Levy Rate: $9.77989 Total Senior Rate: $5.28463
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2222049053
  -- SHA256 77f0bcd207199f72633c98ad82092a3bca911466efa6d0bce4c9e6db0f1ae440
  | 2025, "3415" => some 977989
  -- Tax Year: 2025 Levy Code: 3425 Total Levy Rate: $9.77989 Total Senior Rate: $5.28463
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3322049209
  -- SHA256 5f36d75a2f05fa9d802b680f88b6e3573b4b9046a79547269662092a882b06ea
  | 2025, "3425" => some 977989
  -- Tax Year: 2025 Levy Code: 3490 Total Levy Rate: $9.77989 Total Senior Rate: $5.28463
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=4031100340
  -- SHA256 fb25aa52cfe600ac4aae9b20a8d856a3a98a2e42e14128a130bd96f7c67be9b7
  | 2025, "3490" => some 977989
  -- Tax Year: 2025 Levy Code: 3531 Total Levy Rate: $8.29491 Total Senior Rate: $4.12081
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0821079063
  -- SHA256 acbfc78554487fe6c05a863a947c9d158738d29068da5b80841977c20bd5dc32
  | 2025, "3531" => some 829491
  -- Tax Year: 2025 Levy Code: 3532 Total Levy Rate: $9.79425 Total Senior Rate: $5.62015
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0821079094
  -- SHA256 dafee2f26214011dd127f5419ec1bc3c02173665520b903fa5d9aa47bd1ea682
  | 2025, "3532" => some 979425
  -- Tax Year: 2025 Levy Code: 3550 Total Levy Rate: $9.79491 Total Senior Rate: $5.62081
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2521069040
  -- SHA256 51caa02b1faa380f9fb39bee2443765f366a33d19da5e5016f6b057612663db6
  | 2025, "3550" => some 979491
  -- Tax Year: 2025 Levy Code: 3565 Total Levy Rate: $9.93126 Total Senior Rate: $5.62015
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3321069011
  -- SHA256 6f1262aa75ab1e2d4429769f96dc7c4dab92513993023917f9ee9dd2b0fc6c18
  | 2025, "3565" => some 993126
  -- Tax Year: 2025 Levy Code: 3575 Total Levy Rate: $8.83612 Total Senior Rate: $4.66202
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2622079161
  -- SHA256 76d33c3d4dcc766d15c400b87e1545f6a931dc122da15fc5d1185df61259b616
  | 2025, "3575" => some 883612
  -- Tax Year: 2025 Levy Code: 3705 Total Levy Rate: $10.69947 Total Senior Rate: $5.27901
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2898600053
  -- SHA256 35bd782255d8a71672da634f5bf23ae2adc0d292857c1ff83456ff7ea46621d9
  | 2025, "3705" => some 1069947
  -- Tax Year: 2025 Levy Code: 3710 Total Levy Rate: $10.69947 Total Senior Rate: $5.27901
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0795001735
  -- SHA256 37083b5666a73ba3faf3529fe4e916b92a2e639a147a1b8cdbe6597eaff90c36
  | 2025, "3710" => some 1069947
  -- Tax Year: 2025 Levy Code: 3850 Total Levy Rate: $10.69947 Total Senior Rate: $5.27901
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0123039100
  -- SHA256 f9da99813216e50bba07fadd04f8f4228e66b11261635f3ed54a35804cf58585
  | 2025, "3850" => some 1069947
  -- Tax Year: 2025 Levy Code: 4045 Total Levy Rate: $10.39050 Total Senior Rate: $6.50735
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2023039017
  -- SHA256 105833320822ae4d25839a170f7c7221b3a74a6f7738aecb7fbc7060b008fec3
  | 2025, "4045" => some 1039050
  -- Tax Year: 2025 Levy Code: 4050 Total Levy Rate: $10.39050 Total Senior Rate: $6.50735
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7930000210
  -- SHA256 6157effa083a6887834a975b3d46969bacd031af9e317c37ae90fd5bafe5a9fc
  | 2025, "4050" => some 1039050
  -- Tax Year: 2025 Levy Code: 4055 Total Levy Rate: $10.39050 Total Senior Rate: $6.50735
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3023039158
  -- SHA256 9534a16e932ce3146cf994b8009b37aacb3ddbd927ef24d7492ffff70256d0da
  | 2025, "4055" => some 1039050
  -- Tax Year: 2025 Levy Code: 4060 Total Levy Rate: $10.39050 Total Senior Rate: $6.50735
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2923039077
  -- SHA256 cb21329d2a6b806ece8a9a9a20425824e9c1701842a2ca8eac60062ddd6575c5
  | 2025, "4060" => some 1039050
  -- Tax Year: 2025 Levy Code: 4125 Total Levy Rate: $10.86344 Total Senior Rate: $5.98724
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2144800008
  -- SHA256 11a7ba86486b2871bb402dabcc4365be457a9329690974a9c15cd1966722620b
  | 2025, "4125" => some 1086344
  -- Tax Year: 2025 Levy Code: 4126 Total Levy Rate: $10.86344 Total Senior Rate: $5.98724
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0185000095
  -- SHA256 17c4e769e25ef98b759b808964715357901383b23b399d0fd415ae4f6b618b87
  | 2025, "4126" => some 1086344
  -- Tax Year: 2025 Levy Code: 4155 Total Levy Rate: $10.42628 Total Senior Rate: $5.55008
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0423059281
  -- SHA256 690553b521c2a6073b811c3eab7fd609c4bd536af5878183793c26ef7d985e0b
  | 2025, "4155" => some 1042628
  -- Tax Year: 2025 Levy Code: 4205 Total Levy Rate: $10.86344 Total Senior Rate: $5.98724
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=6669130310
  -- SHA256 b8f2493de0e56f69793590da7c535296989aed0c64d53940377610286885d8c6
  | 2025, "4205" => some 1086344
  -- Tax Year: 2025 Levy Code: 4215 Total Levy Rate: $10.86344 Total Senior Rate: $5.98724
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2172000560
  -- SHA256 517b0f7ddc9e9d7a6f7fd36389dc2287850df5582184fd8e1f19c29059c97feb
  | 2025, "4215" => some 1086344
  -- Tax Year: 2025 Levy Code: 4216 Total Levy Rate: $10.86344 Total Senior Rate: $5.98724
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1123049024
  -- SHA256 65539052ce9cab7674094fe96eb8fe73a3eabe032d951e86f541d496ad9187a8
  | 2025, "4216" => some 1086344
  -- Tax Year: 2025 Levy Code: 4340 Total Levy Rate: $10.42628 Total Senior Rate: $5.55008
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1523059200
  -- SHA256 07b2c02ea94b77bcec377d168ee38f6cc91e51c330f06f1268d221063f488ae8
  | 2025, "4340" => some 1042628
  -- Tax Year: 2025 Levy Code: 4398 Total Levy Rate: $10.40385 Total Senior Rate: $5.52765
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2314300760
  -- SHA256 84420b863d3e83b3ea2368532f0d93eb68858f695c1faa8773273b87eef88d66
  | 2025, "4398" => some 1040385
  -- Tax Year: 2025 Levy Code: 4399 Total Levy Rate: $10.26246 Total Senior Rate: $5.38626
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2323059108
  -- SHA256 bf9f92a95ba6bf68f6b9ad7fb297a18e7bc068792701c200f0a70d8a3f27da07
  | 2025, "4399" => some 1026246
  -- Tax Year: 2025 Levy Code: 4730 Total Levy Rate: $11.56268 Total Senior Rate: $5.62015
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2891400400
  -- SHA256 34c13d23e02d8651e518ec0a5908c4c188f4f62c61159115bda46bf1112f165a
  | 2025, "4730" => some 1156268
  -- Tax Year: 2025 Levy Code: 4736 Total Levy Rate: $11.71362 Total Senior Rate: $5.77109
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3751606715
  -- SHA256 e91b64f780af5ec78a91a68d610387c7ccce8a7a3e7553616c222bc4dcc67341
  | 2025, "4736" => some 1171362
  -- Tax Year: 2025 Levy Code: 4745 Total Levy Rate: $11.32137 Total Senior Rate: $5.28463
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3751606709
  -- SHA256 dd727d0cb19fcfbe6d2f054a2a65c5827dc2e8f1540a8e40c412c0c8ae504662
  | 2025, "4745" => some 1132137
  -- Tax Year: 2025 Levy Code: 4750 Total Levy Rate: $11.69969 Total Senior Rate: $5.62015
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2621059030
  -- SHA256 b9779570dbf00a346da0e1cafb966c4bec91ed689402afe03c292333ef0b7842
  | 2025, "4750" => some 1169969
  -- Tax Year: 2025 Levy Code: 4795 Total Levy Rate: $11.69969 Total Senior Rate: $5.62015
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2321059102
  -- SHA256 7f257cbacda3adc4c0fa8f9bef84cd2b97c3e5bde51107c3ac855c622110bec5
  | 2025, "4795" => some 1169969
  -- Tax Year: 2025 Levy Code: 4800 Total Levy Rate: $11.41571 Total Senior Rate: $5.47318
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=9360600085
  -- SHA256 553c405be30f0c75cdb5abddce457e42ca13f32476e7ef1b8f0e76bb90aa7c6f
  | 2025, "4800" => some 1141571
  -- Tax Year: 2025 Levy Code: 4845 Total Levy Rate: $9.58549 Total Senior Rate: $4.12081
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3123089021
  -- SHA256 730940d9f3a963839418d1097660c102ebea30c0c7f7009ded88c36a5e2fb0d1
  | 2025, "4845" => some 958549
  -- Tax Year: 2025 Levy Code: 4848 Total Levy Rate: $9.58549 Total Senior Rate: $4.12081
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0321069082
  -- SHA256 25589063fd4b32a811e3eeb1dd4ef056aa57dfcee13102f048f1ff6bdad4eb68
  | 2025, "4848" => some 958549
  -- Tax Year: 2025 Levy Code: 4860 Total Levy Rate: $11.04077 Total Senior Rate: $5.57609
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3523069136
  -- SHA256 1fd6fba250ba25047f7a9ffc0e7e82858527dcf4c58601fd9359b4733cf07ca0
  | 2025, "4860" => some 1104077
  -- Tax Year: 2025 Levy Code: 4864 Total Levy Rate: $11.04077 Total Senior Rate: $5.57609
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2022069113
  -- SHA256 af957ba08ea8ebd39f7bbd624ffd21e03994c8707093e3bbfc656a7237c5d109
  | 2025, "4864" => some 1104077
  -- Tax Year: 2025 Levy Code: 4865 Total Levy Rate: $11.33636 Total Senior Rate: $5.87168
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2423059072
  -- SHA256 e94a73c74bfce0f0678400a6e82a2adb6f6a3618f3c1911af772008098d3728d
  | 2025, "4865" => some 1133636
  -- Tax Year: 2025 Levy Code: 4870 Total Levy Rate: $10.12670 Total Senior Rate: $4.66202
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2408800121
  -- SHA256 aec60e2a42052e048f95554d4c6160da1b61f0782e308349d9160478c701d50b
  | 2025, "4870" => some 1012670
  -- Tax Year: 2025 Levy Code: 4880 Total Levy Rate: $11.04077 Total Senior Rate: $5.57609
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=5113200370
  -- SHA256 ea6f2d12c876b53e63b02ae059fa36860e35915a4871ec9ad212871834c432da
  | 2025, "4880" => some 1104077
  -- Tax Year: 2025 Levy Code: 4890 Total Levy Rate: $9.58549 Total Senior Rate: $4.12081
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3623079023
  -- SHA256 f95bce6a5680482a3003591214e1c38930bbe1f59298f934013fed47e5db1d9f
  | 2025, "4890" => some 958549
  -- Tax Year: 2025 Levy Code: 4891 Total Levy Rate: $11.04077 Total Senior Rate: $5.57609
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0622079095
  -- SHA256 6f773124870dd5056204c8e9398f7cdde827856b691e52a758ad5384afd42dc0
  | 2025, "4891" => some 1104077
  -- Tax Year: 2025 Levy Code: 5040 Total Levy Rate: $9.63466 Total Senior Rate: $5.30936
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1422059096
  -- SHA256 c14126bc9f9fe217dc8c6f275341c4feee5739b9055bf9d641c3751e2d621fc6
  | 2025, "5040" => some 963466
  -- Tax Year: 2025 Levy Code: 5042 Total Levy Rate: $9.79848 Total Senior Rate: $5.47318
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3522049051
  -- SHA256 68f66571a2788c20432fac8ad904faa7d2c22bb64363015f2830880b51daa7f2
  | 2025, "5042" => some 979848
  -- Tax Year: 2025 Levy Code: 5090 Total Levy Rate: $9.63466 Total Senior Rate: $5.30936
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1122059027
  -- SHA256 bc3509cee939b5b12f5fbdc60da268a2bb15be89c6cd5ebc5fa5496542edc5b1
  | 2025, "5090" => some 963466
  -- Tax Year: 2025 Levy Code: 5095 Total Levy Rate: $9.79848 Total Senior Rate: $5.47318
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2459500160
  -- SHA256 f68abb5dfbab327a15f93c52317f1911541ac8aa7c2e6d60c46062f7ec376b5f
  | 2025, "5095" => some 979848
  -- Tax Year: 2025 Levy Code: 5100 Total Levy Rate: $9.68913 Total Senior Rate: $5.36383
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=8691500780
  -- SHA256 a20c1e095c244521776248d95493315cc9b869631357cfd4bdbc3459fa72535e
  | 2025, "5100" => some 968913
  -- Tax Year: 2025 Levy Code: 5103 Total Levy Rate: $9.85295 Total Senior Rate: $5.52765
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0053310060
  -- SHA256 fe6e0ddd6d0c3ceb87fac6bed191841f90c670ad29f9a71374fb7649330f0b88
  | 2025, "5103" => some 985295
  -- Tax Year: 2025 Levy Code: 5143 Total Levy Rate: $10.24104 Total Senior Rate: $5.91574
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7843500380
  -- SHA256 cb1cbdeab1e50392982022a4405c70028e055d41e9493cf7aca03ec73c9154b2
  | 2025, "5143" => some 1024104
  -- Tax Year: 2025 Levy Code: 5145 Total Levy Rate: $9.63466 Total Senior Rate: $5.30936
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3622059119
  -- SHA256 8872573395a5614dfabac9745242ab1a44bec823363a5340aad0c68ac852a340
  | 2025, "5145" => some 963466
  -- Tax Year: 2025 Levy Code: 5148 Total Levy Rate: $10.19698 Total Senior Rate: $5.87168
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3122069084
  -- SHA256 2ee31561d035f13b8d5737a432d8fc9ec3ced6c7b8cba9c7ec891f9f82821319
  | 2025, "5148" => some 1019698
  -- Tax Year: 2025 Levy Code: 5150 Total Levy Rate: $10.37805 Total Senior Rate: $5.91574
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0221059009
  -- SHA256 8250cca3e762094ab60521b5ec020fd35007eb62425f310fd36532c01dfd25f8
  | 2025, "5150" => some 1037805
  -- Tax Year: 2025 Levy Code: 5160 Total Levy Rate: $9.68913 Total Senior Rate: $5.36383
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7702600690
  -- SHA256 5eef9221112811ef95d89e406fbf5f14304b2006aef1c04947a98be5135df3ec
  | 2025, "5160" => some 968913
  -- Tax Year: 2025 Levy Code: 5162 Total Levy Rate: $9.85295 Total Senior Rate: $5.52765
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2473481050
  -- SHA256 6cbdd702b670dacf20fa066aa24db92f0f12b0306b5247345fd66b5c8cbf6c7b
  | 2025, "5162" => some 985295
  -- Tax Year: 2025 Levy Code: 5226 Total Levy Rate: $10.12995 Total Senior Rate: $5.28463
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3750604118
  -- SHA256 88c928438411ac02250995f872db32e309baaec7c8e7c4a61207a776492f6036
  | 2025, "5226" => some 1012995
  -- Tax Year: 2025 Levy Code: 6075 Total Levy Rate: $6.17822 Total Senior Rate: $4.12081
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2826129012
  -- SHA256 b56df4a3230d6a75427758abd1d889dad7183d158c675dde35eaff71f5f3c6da
  | 2025, "6075" => some 617822
  -- Tax Year: 2025 Levy Code: 6076 Total Levy Rate: $7.18935 Total Senior Rate: $4.98336
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=8732700170
  -- SHA256 26a4080bf2d994364096e9badd2b99efe3e1238e199a696e53f29bf6bc2da1c5
  | 2025, "6076" => some 718935
  -- Tax Year: 2025 Levy Code: 6370 Total Levy Rate: $8.02124 Total Senior Rate: $4.12081
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0726099002
  -- SHA256 8325738db00a6b9c1161ae7fdbce5168d9cd101e62ee9904330c619563e63cb1
  | 2025, "6370" => some 802124
  -- Tax Year: 2025 Levy Code: 6371 Total Levy Rate: $8.16506 Total Senior Rate: $4.26463
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3426079085
  -- SHA256 c656fe7a395cf380ab41837cb6ce6e1cd2e118e87b4310b75955e45a0d6ed69a
  | 2025, "6371" => some 816506
  -- Tax Year: 2025 Levy Code: 6373 Total Levy Rate: $8.28719 Total Senior Rate: $4.38676
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1125079108
  -- SHA256 d93880c6bf1c2874982e12b79fa678979a6edd80a1f40c0daa67e2133c4bd020
  | 2025, "6373" => some 828719
  -- Tax Year: 2025 Levy Code: 6395 Total Levy Rate: $8.90409 Total Senior Rate: $5.00366
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0203101485
  -- SHA256 e34d68c6dc0ecb56f8d852c8615cb319349098f750a5459ce87ffd586c93e987
  | 2025, "6395" => some 890409
  -- Tax Year: 2025 Levy Code: 6405 Total Levy Rate: $9.14198 Total Senior Rate: $5.20481
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2726079021
  -- SHA256 607bcfe7ea90433671d829d412b1920a93b7c51a6884158e033daeec6b336234
  | 2025, "6405" => some 914198
  -- Tax Year: 2025 Levy Code: 6407 Total Levy Rate: $9.26411 Total Senior Rate: $5.32694
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0925079024
  -- SHA256 f485dbc918a7da659d9d34b1508d0f8e9cb304e7e7040aef0bfd5869f011c9de
  | 2025, "6407" => some 926411
  -- Tax Year: 2025 Levy Code: 6420 Total Levy Rate: $9.04953 Total Senior Rate: $5.05632
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1626079089
  -- SHA256 f55bbffa91982900b99ee911233cb2f1d936838a64888ceb79de4f230faf9570
  | 2025, "6420" => some 904953
  -- Tax Year: 2025 Levy Code: 6428 Total Levy Rate: $8.69740 Total Senior Rate: $4.79697
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=8682290170
  -- SHA256 ee575b6ffd7897f7871fc571563f55703da62aa755d7aa29e6dc24ba19d89350
  | 2025, "6428" => some 869740
  -- Tax Year: 2025 Levy Code: 6435 Total Levy Rate: $9.14198 Total Senior Rate: $5.20481
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=8016100061
  -- SHA256 d82bd27985aeba24beebcea2727f214eef3a8c7b21dbfcce1a7bd684ca972370
  | 2025, "6435" => some 914198
  -- Tax Year: 2025 Levy Code: 6440 Total Levy Rate: $9.04953 Total Senior Rate: $5.05632
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1550000697
  -- SHA256 241ba1da1543ebabe70a1f398ef8bb19cb20b7a52de19bda75afa6a15c643784
  | 2025, "6440" => some 904953
  -- Tax Year: 2025 Levy Code: 6445 Total Levy Rate: $9.04791 Total Senior Rate: $5.14748
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1427300080
  -- SHA256 6dee81102eee19c543335a700dc14db36e5f349566bd9f3a3f93ee732db97f3c
  | 2025, "6445" => some 904791
  -- Tax Year: 2025 Levy Code: 6510 Total Levy Rate: $10.56241 Total Senior Rate: $5.06099
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2023069012
  -- SHA256 2b7a4d9ab4b3e24ed97e23a4181478b4e23b4d0a7233e4d581203546fb1dcaae
  | 2025, "6510" => some 1056241
  -- Tax Year: 2025 Levy Code: 6530 Total Levy Rate: $10.85094 Total Senior Rate: $5.38626
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=4459000090
  -- SHA256 7ff462ef514a6294242f0c75fad9c3ee3f32f3518a4b4537409c4d467fc42daa
  | 2025, "6530" => some 1085094
  -- Tax Year: 2025 Levy Code: 6589 Total Levy Rate: $9.15281 Total Senior Rate: $4.43821
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1124079025
  -- SHA256 2bf72ef06feefd56e061a3ccf88f14ef0f65c6a55ce838337edbd875a029b97d
  | 2025, "6589" => some 915281
  -- Tax Year: 2025 Levy Code: 6590 Total Levy Rate: $9.10136 Total Senior Rate: $4.38676
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2424099003
  -- SHA256 775acacfa6ff93c008e5ecca7f8065b0c04705bd752a5b20b22d1c0e1bb4e4f4
  | 2025, "6590" => some 910136
  -- Tax Year: 2025 Levy Code: 6620 Total Levy Rate: $10.07828 Total Senior Rate: $5.32694
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3025079071
  -- SHA256 50087bbd2ddefe6ccde06f1d3436e6a0bfe0549ea28bbbf29da960f122f96167
  | 2025, "6620" => some 1007828
  -- Tax Year: 2025 Levy Code: 6626 Total Levy Rate: $10.58379 Total Senior Rate: $5.86919
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3125079050
  -- SHA256 d75b3b5110ac56f383e38df8be1eb18cec0050702efa78fd770cc54e496604d9
  | 2025, "6626" => some 1058379
  -- Tax Year: 2025 Levy Code: 6631 Total Levy Rate: $10.58379 Total Senior Rate: $5.86919
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2224079072
  -- SHA256 2ece3bebf23d946546888452ecd3d9cf9f6a9c315b58cdf161882d643620efbe
  | 2025, "6631" => some 1058379
  -- Tax Year: 2025 Levy Code: 6640 Total Levy Rate: $9.71826 Total Senior Rate: $5.00366
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0203900240
  -- SHA256 4037fa43521c00220558a1c841ea53df26f294a9f56059b738111b30cee8911c
  | 2025, "6640" => some 971826
  -- Tax Year: 2025 Levy Code: 6641 Total Levy Rate: $9.86208 Total Senior Rate: $5.14748
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2325069100
  -- SHA256 9c513ec46755335bb34f2d52f4b37846abbeaee0bbf88ff63e60f7e8e83b8999
  | 2025, "6641" => some 986208
  -- Tax Year: 2025 Levy Code: 6645 Total Levy Rate: $9.86208 Total Senior Rate: $5.14748
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2425069101
  -- SHA256 78d7942345303a9f6c49b6c67b16407c2cb14b2bc4f2fb54448293ea0172d0cc
  | 2025, "6645" => some 986208
  -- Tax Year: 2025 Levy Code: 6674 Total Levy Rate: $9.82036 Total Senior Rate: $5.03995
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2223089030
  -- SHA256 4800a10c4f6236605347ce1903ec565eece6f153dfe414c2d26264910e8b070d
  | 2025, "6674" => some 982036
  -- Tax Year: 2025 Levy Code: 6675 Total Levy Rate: $10.38073 Total Senior Rate: $5.42523
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1423089152
  -- SHA256 98827434785273bb54a867fdacfad8fc9e709832b51072fb523e23c037369cbd
  | 2025, "6675" => some 1038073
  -- Tax Year: 2025 Levy Code: 6676 Total Levy Rate: $9.82036 Total Senior Rate: $5.03995
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0123079001
  -- SHA256 263d5c2393fb35180f8a345fb324b480f76b2e2f77c6120d7af542db24668d0c
  | 2025, "6676" => some 982036
  -- Tax Year: 2025 Levy Code: 6683 Total Levy Rate: $10.17309 Total Senior Rate: $5.38676
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2822600780
  -- SHA256 6a00e4d1dfa708fe277c852713988cbca24de013506d93833fb8d42437da3e12
  | 2025, "6683" => some 1017309
  -- Tax Year: 2025 Levy Code: 6691 Total Levy Rate: $10.07828 Total Senior Rate: $5.32694
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0223079083
  -- SHA256 713b04a23f1c45cab709533ae19e33ead6de60c18c1e031b74e6435ec8dfbc44
  | 2025, "6691" => some 1007828
  -- Tax Year: 2025 Levy Code: 6761 Total Levy Rate: $9.90438 Total Senior Rate: $5.32694
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3324079030
  -- SHA256 acb6f0616622ccdfe477f0e16d0fa0d9b9cb9983d63d6b1f1438d1d32cb50f83
  | 2025, "6761" => some 990438
  -- Tax Year: 2025 Levy Code: 6825 Total Levy Rate: $9.63843 Total Senior Rate: $5.06099
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1224069091
  -- SHA256 277b19cea608df34f57ca974a892d50f99f33efa152717f6d10492841a691a42
  | 2025, "6825" => some 963843
  -- Tax Year: 2025 Levy Code: 6855 Total Levy Rate: $9.63843 Total Senior Rate: $5.06099
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3793700090
  -- SHA256 548b7d1f9566e47b9510153197c80af6217411d8b4659c6df20599b356184375
  | 2025, "6855" => some 963843
  -- Tax Year: 2025 Levy Code: 6856 Total Levy Rate: $9.80225 Total Senior Rate: $5.22481
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1023059396
  -- SHA256 ec5af3cdc1efbd9b3e757ac7467a626227408d02e25077da553c563bd8c7ecb0
  | 2025, "6856" => some 980225
  -- Tax Year: 2025 Levy Code: 6867 Total Levy Rate: $9.63137 Total Senior Rate: $5.09067
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=9353300970
  -- SHA256 dfd13323ff5f9d2be769d24dfbbbea7e636551566738c055796be66d9c4144c7
  | 2025, "6867" => some 963137
  -- Tax Year: 2025 Levy Code: 6872 Total Levy Rate: $10.09078 Total Senior Rate: $5.55008
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2323059200
  -- SHA256 f096ef40933582790e99ea5211999132fca83db7a799bc40414f2f994aae3f8d
  | 2025, "6872" => some 1009078
  -- Tax Year: 2025 Levy Code: 6978 Total Levy Rate: $9.80225 Total Senior Rate: $5.22481
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1924069062
  -- SHA256 3d165455207ec2f199ab0b53dcfa304942754e7fcadaf9f9c354974182218462
  | 2025, "6978" => some 980225
  -- Tax Year: 2025 Levy Code: 6981 Total Levy Rate: $9.63843 Total Senior Rate: $5.06099
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2524069028
  -- SHA256 97f96cf591dc7e759af3cb0117545bfda612ce1b8ff71650038a0dfe9fd88cea
  | 2025, "6981" => some 963843
  -- Tax Year: 2025 Levy Code: 6982 Total Levy Rate: $9.90438 Total Senior Rate: $5.32694
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1924079026
  -- SHA256 0ef61ecffff87e7a0a13f3ffd52191bab8c6061e7b2f924a37be372ad7282df1
  | 2025, "6982" => some 990438
  -- Tax Year: 2025 Levy Code: 6991 Total Levy Rate: $10.11679 Total Senior Rate: $5.57609
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3323069083
  -- SHA256 89998df2775fe1672f04f1d960d44c88bae9bec8923d7916c2e38cbae1fa99f0
  | 2025, "6991" => some 1011679
  -- Tax Year: 2025 Levy Code: 6997 Total Levy Rate: $9.63843 Total Senior Rate: $5.06099
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0223059098
  -- SHA256 cc7ef3d150d22061daf0b7722155a61827c133c7df7c3ab18c2bc10da6c5472a
  | 2025, "6997" => some 963843
  -- Tax Year: 2025 Levy Code: 6999 Total Levy Rate: $9.90438 Total Senior Rate: $5.32694
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=6893300405
  -- SHA256 fe47b3306d693e8bf00519eb0c3dd97a5689076eeb6a47611860f7b904c8fd52
  | 2025, "6999" => some 990438
  -- Tax Year: 2025 Levy Code: 7260 Total Levy Rate: $9.03783 Total Senior Rate: $5.14748
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1025069208
  -- SHA256 9a59e52124088114ea46955d14eb22616c3bc1e668d8a69a08a1a2d2b2c3820d
  | 2025, "7260" => some 903783
  -- Tax Year: 2025 Levy Code: 7278 Total Levy Rate: $9.03783 Total Senior Rate: $5.14748
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1625069088
  -- SHA256 00b37ded9bf8d09b169d37ed796dcea26fefd047dd8e6426bc1fb4ebeb01d3db
  | 2025, "7278" => some 903783
  -- Tax Year: 2025 Levy Code: 7370 Total Levy Rate: $9.29572 Total Senior Rate: $5.36863
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2625069103
  -- SHA256 a5ff2eb7b6767b17f10d54e16da00856fa75d8bfa34f65f4308cfb9931a0c42f
  | 2025, "7370" => some 929572
  -- Tax Year: 2025 Levy Code: 7380 Total Levy Rate: $9.03783 Total Senior Rate: $5.14748
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1125069074
  -- SHA256 3b3f138a17b20018e7126d9a504fe124e4e2325d53ecf069a8f924d8d82b819d
  | 2025, "7380" => some 903783
  -- Tax Year: 2025 Levy Code: 7390 Total Levy Rate: $9.20165 Total Senior Rate: $5.31130
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3825800380
  -- SHA256 28b95bc4114a07a6daae06c60ad5671558e6efddd94cc13dbf0155407ea7c9cd
  | 2025, "7390" => some 920165
  -- Tax Year: 2025 Levy Code: 7405 Total Levy Rate: $9.20165 Total Senior Rate: $5.31130
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3026069057
  -- SHA256 1acc007aefb99f37a74e28e701ad249013fe8146cca37fab26369d5f5baf9734
  | 2025, "7405" => some 920165
  -- Tax Year: 2025 Levy Code: 7415 Total Levy Rate: $9.03783 Total Senior Rate: $5.14748
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7701960590
  -- SHA256 3ecabfead16877a346f00d20a09e5d4ba18b101a7846d9c177996b6043e9fc66
  | 2025, "7415" => some 903783
  -- Tax Year: 2025 Levy Code: 7420 Total Levy Rate: $8.68732 Total Senior Rate: $4.79697
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3216500010
  -- SHA256 895affd8b19eea762b6ffdfbb6069623dcc947b2876d58b466d3749e8f3dedee
  | 2025, "7420" => some 868732
  -- Tax Year: 2025 Levy Code: 7425 Total Levy Rate: $8.85114 Total Senior Rate: $4.96079
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1926069030
  -- SHA256 3981b34e1d88d5599b1ff1cd6c2b28fd61f07783f3188b7da602875321e8fcb2
  | 2025, "7425" => some 885114
  -- Tax Year: 2025 Levy Code: 7510 Total Levy Rate: $9.25399 Total Senior Rate: $4.82428
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1026069154
  -- SHA256 1b043b85dffbee9ef73947fca84a14bc3dbaf9d81d69b9ea1b989d12dadced08
  | 2025, "7510" => some 925399
  -- Tax Year: 2025 Levy Code: 7570 Total Levy Rate: $9.25399 Total Senior Rate: $4.82428
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1626069056
  -- SHA256 55fa46abbf38b0222e92f9261b7c4fef34f63e912c5fcc2a8b823d69f498e3e7
  | 2025, "7570" => some 925399
  -- Tax Year: 2026 Levy Code: 0010 Total Levy Rate: $9.90845 Total Senior Rate: $4.24803
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1704900358
  -- SHA256 1a9d310040e8b4d44aa91401857d723a1a087b1fb2722a3c4b377969d6f24942
  | 2026, "0010" => some 990845
  -- Tax Year: 2026 Levy Code: 0011 Total Levy Rate: $9.90845 Total Senior Rate: $4.24803
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=6364001120
  -- SHA256 82a3a3462327dd2114a8fddce4c56fc93f669aa8c2e2b9e448926b0cd500ee71
  | 2026, "0011" => some 990845
  -- Tax Year: 2026 Levy Code: 0013 Total Levy Rate: $9.90845 Total Senior Rate: $4.24803
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=8129700231
  -- SHA256 143b47d9056d0bd1e8e9af18c868cfbcc1881c3a601ecd342e5e6d66e0fc9a10
  | 2026, "0013" => some 990845
  -- Tax Year: 2026 Levy Code: 0016 Total Levy Rate: $9.90845 Total Senior Rate: $4.24803
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=9357000490
  -- SHA256 7edee0e019f9707bfbe0ea9b71a6be2b2cbe3e539a65a2e48f4f28cdd5cb6d9f
  | 2026, "0016" => some 990845
  -- Tax Year: 2026 Levy Code: 0025 Total Levy Rate: $9.90845 Total Senior Rate: $4.24803
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=6414100302
  -- SHA256 b1347091dafba09aaabdc4e70a6cabd98c840c89d16b975ccc8fadad6df54f7e
  | 2026, "0025" => some 990845
  -- Tax Year: 2026 Levy Code: 0051 Total Levy Rate: $11.29314 Total Senior Rate: $4.49944
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3356405390
  -- SHA256 a81d869ae9b8df6eba93c338dfe49f1d83a93c57bac5e7be71460b3988224d7e
  | 2026, "0051" => some 1129314
  -- Tax Year: 2026 Levy Code: 0105 Total Levy Rate: $9.83067 Total Senior Rate: $5.07369
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2321049007
  -- SHA256 8fdcef08246a29b23b5db5e12f94f01434bd22e2d6f36f549da7b00fd0ce75ac
  | 2026, "0105" => some 983067
  -- Tax Year: 2026 Levy Code: 0117 Total Levy Rate: $9.83067 Total Senior Rate: $5.07369
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=9269300050
  -- SHA256 b31b6eed7ca37a0f061c05a4e3c7aa4556e868f08aa6a17ead2946d2fd75203b
  | 2026, "0117" => some 983067
  -- Tax Year: 2026 Levy Code: 0133 Total Levy Rate: $11.86739 Total Senior Rate: $5.07369
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7345200040
  -- SHA256 8a3d624d28ecb80ecf8360d1ed6ff83a5d1a2da332412ff173dc8668febba89c
  | 2026, "0133" => some 1186739
  -- Tax Year: 2026 Levy Code: 0135 Total Levy Rate: $11.70873 Total Senior Rate: $4.91503
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2154000006
  -- SHA256 c18a7648e30e3aab6b476d39e5165e73339106a46c28407234809d83f685541a
  | 2026, "0135" => some 1170873
  -- Tax Year: 2026 Levy Code: 0144 Total Levy Rate: $11.86739 Total Senior Rate: $5.07369
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2868200080
  -- SHA256 abc4d00c6ae616f3dab9c4ad5078e85acf786087c3e82e6f0034bb8811da49d1
  | 2026, "0144" => some 1186739
  -- Tax Year: 2026 Levy Code: 0150 Total Levy Rate: $12.60954 Total Senior Rate: $5.81584
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=9360600154
  -- SHA256 c901e3284c289e6d9e51159fd9ac4d4a44cdb43cf84565a5b19b0c354fa3dc83
  | 2026, "0150" => some 1260954
  -- Tax Year: 2026 Levy Code: 0202 Total Levy Rate: $10.44683 Total Senior Rate: $5.81584
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1841400120
  -- SHA256 b04f777b4ef32715d20507f52edd56bdc80f996c3de01bf0c8cdbf7e387451cc
  | 2026, "0202" => some 1044683
  -- Tax Year: 2026 Levy Code: 0217 Total Levy Rate: $11.63287 Total Senior Rate: $5.07369
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1085622540
  -- SHA256 c289fad4ac1b5a5dcd915dca7b6b348392bb0742d535fa06dbde2d686ee20d02
  | 2026, "0217" => some 1163287
  -- Tax Year: 2026 Levy Code: 0330 Total Levy Rate: $7.42658 Total Senior Rate: $3.76310
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2442100585
  -- SHA256 5aa22d269e0103c597ada31e77f7926484d0807921f2bbb2cf1957e0303161fb
  | 2026, "0330" => some 742658
  -- Tax Year: 2026 Levy Code: 0345 Total Levy Rate: $7.46067 Total Senior Rate: $3.76310
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=5176300054
  -- SHA256 beb474c07fb2fa3c8c5bd6e5527de85ac18a684bf4084f612221a974df424f78
  | 2026, "0345" => some 746067
  -- Tax Year: 2026 Levy Code: 0381 Total Levy Rate: $8.16873 Total Senior Rate: $4.50525
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=6072710050
  -- SHA256 08c93a7913d35d1ae555b660e117f562d72aaaf922c71d273793c8fec1a3065a
  | 2026, "0381" => some 816873
  -- Tax Year: 2026 Levy Code: 0390 Total Levy Rate: $8.58660 Total Senior Rate: $3.76310
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=4139420080
  -- SHA256 16b472d60c1b51b586b827a8f9be253a8c20fc1b20677299465871405bc8391c
  | 2026, "0390" => some 858660
  -- Tax Year: 2026 Levy Code: 0395 Total Levy Rate: $8.05789 Total Senior Rate: $3.76310
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=9809500770
  -- SHA256 b7dd587ad49a969ccf3700b5d9b2590f0fdac8e6397cc2d183be0005482d0b43
  | 2026, "0395" => some 805789
  -- Tax Year: 2026 Levy Code: 0816 Total Levy Rate: $9.68982 Total Senior Rate: $4.50525
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3343302090
  -- SHA256 fafd04bb04fb663fe9847e69a26a576fb610fda10b6ca45de4bcbcfe8a5aaf60
  | 2026, "0816" => some 968982
  -- Tax Year: 2026 Levy Code: 0851 Total Levy Rate: $9.74130 Total Senior Rate: $4.66605
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=5056200060
  -- SHA256 5134d3e8c1654eaeff0c639f4bd12983bb9b09b4f82f4606f1b2d2f97de56578
  | 2026, "0851" => some 974130
  -- Tax Year: 2026 Levy Code: 0859 Total Levy Rate: $9.74130 Total Senior Rate: $4.66605
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7446500050
  -- SHA256 c0997d5d4a38b2f66f4868a5d092a3511dc5f925d05e8ab8e4a857d4af25a439
  | 2026, "0859" => some 974130
  -- Tax Year: 2026 Levy Code: 0860 Total Levy Rate: $9.74130 Total Senior Rate: $4.66605
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1036800630
  -- SHA256 87728ba368a96d39c19bdaa3969eae5bd4b410d2339b10d9bc497c1f16566d9c
  | 2026, "0860" => some 974130
  -- Tax Year: 2026 Levy Code: 0870 Total Levy Rate: $9.74130 Total Senior Rate: $4.66605
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=8030500130
  -- SHA256 082478426b8d6c8537acd13a84e25771086430f57091dd3c1031d32f6294b2fb
  | 2026, "0870" => some 974130
  -- Tax Year: 2026 Levy Code: 0877 Total Levy Rate: $9.74130 Total Senior Rate: $4.66605
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=8096600010
  -- SHA256 51a71ea2758264bfd2825721944c3b01684c2e6a98f006a9480ffe13669d95b6
  | 2026, "0877" => some 974130
  -- Tax Year: 2026 Levy Code: 0880 Total Levy Rate: $9.68618 Total Senior Rate: $4.19640
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=4068200016
  -- SHA256 45cf9765cec5c66b6f40f2a833ae5066bd488d8ee5136a4bca8b241191d214a1
  | 2026, "0880" => some 968618
  -- Tax Year: 2026 Levy Code: 0882 Total Levy Rate: $9.68618 Total Senior Rate: $4.19640
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0321069030
  -- SHA256 740e91474485f6bfd748584dea9c3caba6e0991ac78f097cba6c7101d6e41a91
  | 2026, "0882" => some 968618
  -- Tax Year: 2026 Levy Code: 0891 Total Levy Rate: $9.33502 Total Senior Rate: $4.93855
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=9283800275
  -- SHA256 fa126388cf7cf90fd06d33726b56af20cbf264baa0709aa4925a143902c394d3
  | 2026, "0891" => some 933502
  -- Tax Year: 2026 Levy Code: 0905 Total Levy Rate: $8.34909 Total Senior Rate: $4.19640
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1121069092
  -- SHA256 4934eb4e594c18c020e8acb785751ed603c2956ba87f87b173e60c5727611f75
  | 2026, "0905" => some 834909
  -- Tax Year: 2026 Levy Code: 0920 Total Levy Rate: $10.75558 Total Senior Rate: $4.19640
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2221069059
  -- SHA256 fea535f1851084f6dba6419d4e4a7cd8f16471c1f5798790ee2257c7f762601a
  | 2026, "0920" => some 1075558
  -- Tax Year: 2026 Levy Code: 0927 Total Levy Rate: $11.44862 Total Senior Rate: $5.32886
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3841600183
  -- SHA256 7e6cc38ccafe7b6b92ced23fb51ca651fe9e885ea9af346e18cdec8a4035a64f
  | 2026, "0927" => some 1144862
  -- Tax Year: 2026 Levy Code: 0930 Total Levy Rate: $11.44862 Total Senior Rate: $5.32886
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3028200010
  -- SHA256 c4c1948c531a44877533c1d3baa3405da11ed94600f46a3e445bd9e3216e5dea
  | 2026, "0930" => some 1144862
  -- Tax Year: 2026 Levy Code: 0932 Total Levy Rate: $11.44862 Total Senior Rate: $5.32886
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1723049023
  -- SHA256 aaed9d01a1a3fdb44d2911fa902ee1f45be0b2fda6e72d3c146262be3e7a2e1a
  | 2026, "0932" => some 1144862
  -- Tax Year: 2026 Levy Code: 0933 Total Levy Rate: $11.44862 Total Senior Rate: $5.32886
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3028200075
  -- SHA256 c1844f0abb80ecbf42806c0f5c0033dfda15eef3223cbe363397fbd4a8b2da3d
  | 2026, "0933" => some 1144862
  -- Tax Year: 2026 Levy Code: 0937 Total Levy Rate: $11.44862 Total Senior Rate: $5.32886
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2923049289
  -- SHA256 0c2e67282ff2c939d1088577e69e5c13d2e5616035a3b941eeb40e4dbcada3bc
  | 2026, "0937" => some 1144862
  -- Tax Year: 2026 Levy Code: 0941 Total Levy Rate: $11.44862 Total Senior Rate: $5.32886
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2928600275
  -- SHA256 fb94b7fdefb0d8f82ea41f1ac0194e59fe8af811da2394bbc452055e9a1cec78
  | 2026, "0941" => some 1144862
  -- Tax Year: 2026 Levy Code: 0958 Total Levy Rate: $11.32038 Total Senior Rate: $5.33238
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=8103600170
  -- SHA256 08f919d78216744df488ee19d916bf757e8d570cce9f4fd2b8d9ab532b18be62
  | 2026, "0958" => some 1132038
  -- Tax Year: 2026 Levy Code: 0960 Total Levy Rate: $11.32038 Total Senior Rate: $5.33238
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7889600395
  -- SHA256 b98f69b4860ca421949690634878bd4e1c3878cc4d8f270993f2a87a49273ad0
  | 2026, "0960" => some 1132038
  -- Tax Year: 2026 Levy Code: 0961 Total Levy Rate: $11.32038 Total Senior Rate: $5.33238
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=8944030100
  -- SHA256 8742c0645fbc75a41db4c697be3728331df4edfa727615a7ed4b13160ddc92cc
  | 2026, "0961" => some 1132038
  -- Tax Year: 2026 Levy Code: 0971 Total Levy Rate: $8.59133 Total Senior Rate: $4.69829
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1801000010
  -- SHA256 59f56565e156eee296ff8ca20f809b72c50f755bbe393b1a5596fe84f50c9bf6
  | 2026, "0971" => some 859133
  -- Tax Year: 2026 Levy Code: 1031 Total Levy Rate: $6.51089 Total Senior Rate: $3.61477
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2757000070
  -- SHA256 2fd101046e25a42f8719f75acc7533d2c34cb31ca5bec9eec3f9eee0349e22d8
  | 2026, "1031" => some 651089
  -- Tax Year: 2026 Levy Code: 1053 Total Levy Rate: $6.76157 Total Senior Rate: $3.31718
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=8907610040
  -- SHA256 1249d7c34b1f99029488b05b5564f61eba1c9806e3c696f793e8347c38affa5d
  | 2026, "1053" => some 676157
  -- Tax Year: 2026 Levy Code: 1063 Total Levy Rate: $9.59585 Total Senior Rate: $5.19938
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=8092500110
  -- SHA256 f341bc0ed650a1d060034a88b3dc90533bb96cab327feae8e0bbe97c43cbf351
  | 2026, "1063" => some 959585
  -- Tax Year: 2026 Levy Code: 1064 Total Levy Rate: $9.59585 Total Senior Rate: $5.19938
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0252000690
  -- SHA256 c43c22b0bafd7f801b8f67d3c6ee357f6840d5ebc7d775bfc2440d3feb255b5b
  | 2026, "1064" => some 959585
  -- Tax Year: 2026 Levy Code: 1067 Total Levy Rate: $9.59585 Total Senior Rate: $5.19938
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2622059061
  -- SHA256 d9534b8f28b502e26eeb7f5704bc3432aa1c41165fa480991c6304393cee13be
  | 2026, "1067" => some 959585
  -- Tax Year: 2026 Levy Code: 1074 Total Levy Rate: $9.81451 Total Senior Rate: $5.20842
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=5067400062
  -- SHA256 325d23a2577f795fa3a51f4b39e9b4e365a2978a16db03744c5eb176e19eb366
  | 2026, "1074" => some 981451
  -- Tax Year: 2026 Levy Code: 1076 Total Levy Rate: $9.81451 Total Senior Rate: $5.20842
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3295710140
  -- SHA256 931b64c067fac9c8c70085baed397582a681e997d38fe1346bfd28100b2bcaeb
  | 2026, "1076" => some 981451
  -- Tax Year: 2026 Levy Code: 1080 Total Levy Rate: $9.81451 Total Senior Rate: $5.20842
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7204200120
  -- SHA256 7477b7ba94cc5a97e575461f314042b90ef7fdf9cc3eb7114d1f1073ab116532
  | 2026, "1080" => some 981451
  -- Tax Year: 2026 Levy Code: 1107 Total Levy Rate: $11.28005 Total Senior Rate: $5.20842
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0822049090
  -- SHA256 14056aa540f6f19a38e2e1eab872e9f092426d429a6cbe8fe24b526be94e9505
  | 2026, "1107" => some 1128005
  -- Tax Year: 2026 Levy Code: 1126 Total Levy Rate: $11.28005 Total Senior Rate: $5.20842
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3380500590
  -- SHA256 53b6836431dd5a22df49b044db6157ecf4b02baea7d8c6dea6e1474b3cf4506f
  | 2026, "1126" => some 1128005
  -- Tax Year: 2026 Levy Code: 1141 Total Levy Rate: $11.28005 Total Senior Rate: $5.20842
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7893200530
  -- SHA256 34cf94685e92235f27526770726fa248dea2d7730e511b2160b2fb8d9d13ac90
  | 2026, "1141" => some 1128005
  -- Tax Year: 2026 Levy Code: 1155 Total Levy Rate: $8.80155 Total Senior Rate: $4.84236
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2131200640
  -- SHA256 709f17ae8e5c700222d298b22ed59cfc80c61ab2f944d39ebeb6f92501389e86
  | 2026, "1155" => some 880155
  -- Tax Year: 2026 Levy Code: 1175 Total Levy Rate: $9.58164 Total Senior Rate: $5.42895
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3701900015
  -- SHA256 76285b44ea8080addaa1eb8f35b04c01659925d35ec86955963596f5a57194a3
  | 2026, "1175" => some 958164
  -- Tax Year: 2026 Levy Code: 1190 Total Levy Rate: $9.29817 Total Senior Rate: $4.69208
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0121039018
  -- SHA256 a8ae9c7d854c6638989276d2ec40206aeafeb7d4119bd057fafca192b4ff476d
  | 2026, "1190" => some 929817
  -- Tax Year: 2026 Levy Code: 1198 Total Levy Rate: $9.29817 Total Senior Rate: $4.69208
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7575610800
  -- SHA256 0c92e9cdfbb0c5de53e9a9465f9f1158c9a8db6ac194b3dbebde0a982a769f17
  | 2026, "1198" => some 929817
  -- Tax Year: 2026 Levy Code: 1204 Total Levy Rate: $9.29817 Total Senior Rate: $4.69208
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=4166600381
  -- SHA256 58b25d2b6ec06063754efd6a948ae896f5d6d6332e8726f9db6377d452f7adde
  | 2026, "1204" => some 929817
  -- Tax Year: 2026 Levy Code: 1205 Total Levy Rate: $9.29817 Total Senior Rate: $4.69208
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7853600171
  -- SHA256 0ab4636e32e8a7cbcef0459f4b97ab75d112613862e1ed09695203be8dc05e4c
  | 2026, "1205" => some 929817
  -- Tax Year: 2026 Levy Code: 1239 Total Levy Rate: $9.06083 Total Senior Rate: $4.39150
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7715650010
  -- SHA256 cd10242da8d57af8b8549284d99feb7936afdb13ccc98a479655e0b092b2947c
  | 2026, "1239" => some 906083
  -- Tax Year: 2026 Levy Code: 1245 Total Levy Rate: $9.06083 Total Senior Rate: $4.39150
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7740100031
  -- SHA256 8cb903922919c8e15f3bd7ce86b949d95295b2d0851d31d3b64e7510bd3497e6
  | 2026, "1245" => some 906083
  -- Tax Year: 2026 Levy Code: 1256 Total Levy Rate: $9.06083 Total Senior Rate: $4.39150
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7718100065
  -- SHA256 e81ea3afd05bac3e883544ccd7026cfad2fbe1f297b3f68a39ce845e72718bd2
  | 2026, "1256" => some 906083
  -- Tax Year: 2026 Levy Code: 1294 Total Levy Rate: $9.06083 Total Senior Rate: $4.39150
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=4400700060
  -- SHA256 103973c4fc41ac80033181d8bed7de0dbbdc55d6f2fbdce7552f29148fb5d4f8
  | 2026, "1294" => some 906083
  -- Tax Year: 2026 Levy Code: 1318 Total Levy Rate: $9.06083 Total Senior Rate: $4.39150
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=4400700510
  -- SHA256 03bdfb15ff632443763744b5bf278f88f2f67b6a9b1a51c8ba6e1d7d48bdb569
  | 2026, "1318" => some 906083
  -- Tax Year: 2026 Levy Code: 1343 Total Levy Rate: $6.37729 Total Senior Rate: $2.93290
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3534900255
  -- SHA256 d752c791f436345bb564abb301c6596c79b3d08c2e8aea088cfa94f6f0f8e227
  | 2026, "1343" => some 637729
  -- Tax Year: 2026 Levy Code: 1405 Total Levy Rate: $8.29982 Total Senior Rate: $3.61189
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=9315850780
  -- SHA256 1dd4be3cc87c77334bd81d9ae1767c621afe45f16a9cef861f1cf2eb8f5fbbf3
  | 2026, "1405" => some 829982
  -- Tax Year: 2026 Levy Code: 1436 Total Levy Rate: $8.29982 Total Senior Rate: $3.61189
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2224069112
  -- SHA256 3bf3f5b2a9ec573f6425b587f086a12997322bdeb1f2927cf40fc214130fa979
  | 2026, "1436" => some 829982
  -- Tax Year: 2026 Levy Code: 1437 Total Levy Rate: $8.29982 Total Senior Rate: $3.61189
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2599600140
  -- SHA256 7521c71c81ddee057963aef0beede06634074d71770b0415ebc1850d93dd8d7f
  | 2026, "1437" => some 829982
  -- Tax Year: 2026 Levy Code: 1442 Total Levy Rate: $9.65652 Total Senior Rate: $4.96576
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0200300250
  -- SHA256 e6279039d4584e65718c6a3cd469c7a13eddc6d4d27d8fd76ed3c1eb6c77e82f
  | 2026, "1442" => some 965652
  -- Tax Year: 2026 Levy Code: 1451 Total Levy Rate: $9.45289 Total Senior Rate: $4.93043
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=8857601070
  -- SHA256 7fa0be5876279d63816ee8e288023f25738da772459f3d847ec333a0cdd8405d
  | 2026, "1451" => some 945289
  -- Tax Year: 2026 Levy Code: 1452 Total Levy Rate: $9.45289 Total Senior Rate: $4.93043
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=9292900300
  -- SHA256 ad5b7a15a182a12caf8f75533d03549702c532d650dec434cd9a65ce2d9c3eee
  | 2026, "1452" => some 945289
  -- Tax Year: 2026 Levy Code: 1453 Total Levy Rate: $9.45289 Total Senior Rate: $4.93043
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=9392500240
  -- SHA256 24b7bd45650b26102936b4868b7bf19354acc2023e14b89d506861e39d75a3e7
  | 2026, "1453" => some 945289
  -- Tax Year: 2026 Levy Code: 1457 Total Levy Rate: $9.45289 Total Senior Rate: $4.93043
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1310900230
  -- SHA256 d8c74ca45bfe4b93d1e96ba306d9ea661a2ffc74c45dc8c282360670293af5a4
  | 2026, "1457" => some 945289
  -- Tax Year: 2026 Levy Code: 1468 Total Levy Rate: $10.91843 Total Senior Rate: $4.93043
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3602400186
  -- SHA256 915b6193300c7f7d440c87d4b7b821e3be5ba2b064f41ef199c9aeb4147790e8
  | 2026, "1468" => some 1091843
  -- Tax Year: 2026 Levy Code: 1470 Total Levy Rate: $10.91843 Total Senior Rate: $4.93043
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7523800030
  -- SHA256 b6dedc26201b03dad5406b6f872bb927de4556e486f4c6f2f27909dfa14812eb
  | 2026, "1470" => some 1091843
  -- Tax Year: 2026 Levy Code: 1516 Total Levy Rate: $10.06905 Total Senior Rate: $5.67258
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3422059140
  -- SHA256 5a46edcac3f447c2e6be2c9559ab3b217e9e50ded33f646e42159b802bda5372
  | 2026, "1516" => some 1006905
  -- Tax Year: 2026 Levy Code: 1519 Total Levy Rate: $10.06905 Total Senior Rate: $5.67258
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1079470040
  -- SHA256 1f94cb4a7ce4ca2b22c1a79b8bcf22ed38ded44fd6174e227d5ec23a16cb8c78
  | 2026, "1519" => some 1006905
  -- Tax Year: 2026 Levy Code: 1524 Total Levy Rate: $10.06905 Total Senior Rate: $5.67258
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0722059091
  -- SHA256 c76dbaec069c0ac4f4edea3f8b9746d921dd0c85ffdad64966ff116dec2342b2
  | 2026, "1524" => some 1006905
  -- Tax Year: 2026 Levy Code: 1526 Total Levy Rate: $10.06905 Total Senior Rate: $5.67258
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2822059157
  -- SHA256 96f7e675a160b23db5861b574b24ef5fb40936f8ed48cb91497b9c97f0ae48d9
  | 2026, "1526" => some 1006905
  -- Tax Year: 2026 Levy Code: 1564 Total Levy Rate: $10.06905 Total Senior Rate: $5.67258
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2822059309
  -- SHA256 7766b0d0b1983f0d96f2b93561147aa8dc3e39065442b3d621b1c1facaa67f1d
  | 2026, "1564" => some 1006905
  -- Tax Year: 2026 Levy Code: 1565 Total Levy Rate: $10.06905 Total Senior Rate: $5.67258
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2222059101
  -- SHA256 a00254034df33b0b3d7aaf4e4ef44398f9fb9778a1624a9b6065c3f53b65018a
  | 2026, "1565" => some 1006905
  -- Tax Year: 2026 Levy Code: 1701 Total Levy Rate: $8.45759 Total Senior Rate: $4.22503
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1239401182
  -- SHA256 96d2456031cbff2bf41702f94f9e098477dcfb34fcab20b740d4ffc0ea258999
  | 2026, "1701" => some 845759
  -- Tax Year: 2026 Levy Code: 1705 Total Levy Rate: $8.45759 Total Senior Rate: $4.22503
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=8946780060
  -- SHA256 7f48783f6567c89feb06ef266d2a44ca6351efab0f546b2250671d866ebb6e00
  | 2026, "1705" => some 845759
  -- Tax Year: 2026 Levy Code: 1708 Total Levy Rate: $8.45759 Total Senior Rate: $4.22503
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3275730030
  -- SHA256 db0ed42aa49419a8930bd530edef2a4663a22ee8733a2aebcbd1d594b480925a
  | 2026, "1708" => some 845759
  -- Tax Year: 2026 Levy Code: 1709 Total Levy Rate: $8.89773 Total Senior Rate: $4.27477
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1049010100
  -- SHA256 60e4c5b086d8b8a9627b7a837d4887d6456a456c2ed7eb0327812076a1e38245
  | 2026, "1709" => some 889773
  -- Tax Year: 2026 Levy Code: 1710 Total Levy Rate: $8.89773 Total Senior Rate: $4.27477
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3876441730
  -- SHA256 53f2b50db40dab350a1bd7e8a389475c731ad2c12f9dc4f723e24d9bd8886d15
  | 2026, "1710" => some 889773
  -- Tax Year: 2026 Levy Code: 1743 Total Levy Rate: $8.45759 Total Senior Rate: $4.22503
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2726059057
  -- SHA256 0fed79a55a0fea3b58a883e009680c9ab3b16aa203449beec9832c7e9cf73909
  | 2026, "1743" => some 845759
  -- Tax Year: 2026 Levy Code: 1746 Total Levy Rate: $8.45759 Total Senior Rate: $4.22503
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=9360650040
  -- SHA256 334af5e5dc571ca1276a619a680602f9402e940f4ee47316cb562c2f86d36bcf
  | 2026, "1746" => some 845759
  -- Tax Year: 2026 Levy Code: 1760 Total Levy Rate: $7.82628 Total Senior Rate: $4.22503
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1925059190
  -- SHA256 47171c92ba7ff6453fbc2c510ac245c089083c6d6691a89fd3617275eb546ba7
  | 2026, "1760" => some 782628
  -- Tax Year: 2026 Levy Code: 1806 Total Levy Rate: $8.45759 Total Senior Rate: $4.22503
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1310920640
  -- SHA256 66609e40e513e5d162f6f730f4659a47e3140d3a7cfedcf88964ac8c783b76b4
  | 2026, "1806" => some 845759
  -- Tax Year: 2026 Levy Code: 1813 Total Levy Rate: $10.85473 Total Senior Rate: $4.96910
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=6817510120
  -- SHA256 8e0ae7ff14becb36db23f45586dba31c63e18e46a5c4c1bc8daea2d7a25b733d
  | 2026, "1813" => some 1085473
  -- Tax Year: 2026 Levy Code: 1818 Total Levy Rate: $10.85473 Total Senior Rate: $4.96910
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2700200070
  -- SHA256 08d0f781e82df683f53e8fa6d4f75f20d3e120c4635e61820c02aa804c0f46e3
  | 2026, "1818" => some 1085473
  -- Tax Year: 2026 Levy Code: 1821 Total Levy Rate: $10.85473 Total Senior Rate: $4.96910
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1545804710
  -- SHA256 f6019775bc482b04cfbc45eceaa415818a5f34d8fe7263adfd4b5a4941329109
  | 2026, "1821" => some 1085473
  -- Tax Year: 2026 Levy Code: 1836 Total Levy Rate: $7.05309 Total Senior Rate: $3.43966
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7397300211
  -- SHA256 f3d04e23fcda096c894adda8f07b5f67b99f43ed15cdc7475b913d7a025aedcb
  | 2026, "1836" => some 705309
  -- Tax Year: 2026 Levy Code: 1848 Total Levy Rate: $10.32173 Total Senior Rate: $5.62045
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3221049161
  -- SHA256 738a7b49ae0f307928139ebd7aaf3d00beb7eb4a0a4ddce14a67c14bb05b3e5e
  | 2026, "1848" => some 1032173
  -- Tax Year: 2026 Levy Code: 1860 Total Levy Rate: $10.60465 Total Senior Rate: $5.62045
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1874000530
  -- SHA256 e8d5b8ea0080735ba3741d9ba2a68166cdb03dc47c0824aa6edb274dc91a2cd2
  | 2026, "1860" => some 1060465
  -- Tax Year: 2026 Levy Code: 1864 Total Levy Rate: $9.01748 Total Senior Rate: $4.05200
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2216110070
  -- SHA256 9deaf56795cda3632d65d5c0ccdc9df8e16c4c9b4732b16310492582d6772e87
  | 2026, "1864" => some 901748
  -- Tax Year: 2026 Levy Code: 1865 Total Levy Rate: $9.75963 Total Senior Rate: $4.79415
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3345100137
  -- SHA256 e9ad84893c59e7d9eca31a3c79d6aff50cedb98361e9f07d15083be8b0b2c9c3
  | 2026, "1865" => some 975963
  -- Tax Year: 2026 Levy Code: 1870 Total Levy Rate: $8.49775 Total Senior Rate: $3.89334
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7237501250
  -- SHA256 6f49ff9d7dd335f54ae3125fdfa79c31b8aa5c6873e49042c002ddde77458840
  | 2026, "1870" => some 849775
  -- Tax Year: 2026 Levy Code: 1872 Total Levy Rate: $8.65641 Total Senior Rate: $4.05200
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7135521170
  -- SHA256 72c554fb992333b99a13d7b5587d2327f76399075da614c8f354e3358005fd0e
  | 2026, "1872" => some 865641
  -- Tax Year: 2026 Levy Code: 1883 Total Levy Rate: $12.48973 Total Senior Rate: $6.36997
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=6116500460
  -- SHA256 bb94b4aef392f8e8fddf6620495ab1a6331c056db282906892ac1d4a79e12d79
  | 2026, "1883" => some 1248973
  -- Tax Year: 2026 Levy Code: 1884 Total Levy Rate: $12.48973 Total Senior Rate: $6.36997
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2009000820
  -- SHA256 b721a93e1fdaa7e92d6d29605affe8b3f68fc3d172700b7fa272e99a106fa4ad
  | 2026, "1884" => some 1248973
  -- Tax Year: 2026 Levy Code: 1898 Total Levy Rate: $12.48973 Total Senior Rate: $6.36997
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3123049203
  -- SHA256 29e27c8c547f7fa260695087ebd217af435d46aff879f6a29de40792431e69df
  | 2026, "1898" => some 1248973
  -- Tax Year: 2026 Levy Code: 1925 Total Levy Rate: $9.03085 Total Senior Rate: $4.25014
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1523089045
  -- SHA256 837b84af13e83b4e4700519cbb1b1f1f3ab0b20490fb1ead9f576ec8f0dfc0cc
  | 2026, "1925" => some 903085
  -- Tax Year: 2026 Levy Code: 1928 Total Levy Rate: $9.09196 Total Senior Rate: $4.25014
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1442900200
  -- SHA256 3f0940f3084e96d102e1ec4a3d7258701f46dcf4cdea7eb6d5d09581d9f00367
  | 2026, "1928" => some 909196
  -- Tax Year: 2026 Levy Code: 1950 Total Levy Rate: $9.56503 Total Senior Rate: $4.52513
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3353404350
  -- SHA256 b732f5842ab64190589569d888abf08eacfe3af1221f3480b87d464cb7730718
  | 2026, "1950" => some 956503
  -- Tax Year: 2026 Levy Code: 1960 Total Levy Rate: $11.31883 Total Senior Rate: $4.52513
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=8856003721
  -- SHA256 d8235627d3b9f5494fde39d1564c4972aace32631ccf2956c64d858a6f89636f
  | 2026, "1960" => some 1131883
  -- Tax Year: 2026 Levy Code: 2010 Total Levy Rate: $7.76731 Total Senior Rate: $4.32292
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=8917100186
  -- SHA256 e01281a8c0dcb51931da7d612f2db32e75505282e3093347ae82686a21d1712a
  | 2026, "2010" => some 776731
  -- Tax Year: 2026 Levy Code: 2025 Total Levy Rate: $8.39862 Total Senior Rate: $4.32292
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7804180160
  -- SHA256 6817d3abcc68ade9554fa85d947d8b3e480c354283d5ad45881343ad86bfe5ed
  | 2026, "2025" => some 839862
  -- Tax Year: 2026 Levy Code: 2100 Total Levy Rate: $10.57834 Total Senior Rate: $5.61286
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1505800030
  -- SHA256 f9e34e14fcbea02462b1eb7c851b78a457af1ea2b44e2fc5d1da1569a798a2fd
  | 2026, "2100" => some 1057834
  -- Tax Year: 2026 Levy Code: 2120 Total Levy Rate: $10.57834 Total Senior Rate: $5.61286
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=6806100410
  -- SHA256 606fb00041ad042e4fb46b7ec6d14d7e76a1bcf8983441675d15cdd06baa2063
  | 2026, "2120" => some 1057834
  -- Tax Year: 2026 Levy Code: 2124 Total Levy Rate: $10.57834 Total Senior Rate: $5.61286
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0903000060
  -- SHA256 3ae1337d682fb52e3260a224e969f0f0ff3c53dca9da58f77c5d94143c67a8d9
  | 2026, "2124" => some 1057834
  -- Tax Year: 2026 Levy Code: 2128 Total Levy Rate: $10.57834 Total Senior Rate: $5.61286
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=6196600540
  -- SHA256 f3e13bd2da61cac0934a080d8600a07860dae98908b42abc4744ddfd8fa1a017
  | 2026, "2128" => some 1057834
  -- Tax Year: 2026 Levy Code: 2135 Total Levy Rate: $9.47512 Total Senior Rate: $4.87071
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0323059019
  -- SHA256 b8625de6302e02fe4c28f55a9bf35f83fed81b6509894b29120c96090aae1c43
  | 2026, "2135" => some 947512
  -- Tax Year: 2026 Levy Code: 2145 Total Levy Rate: $10.57834 Total Senior Rate: $5.61286
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7787890350
  -- SHA256 6f50c818deb603231eaaeda09c4a66a07d72a4feded0208cf5ea810077a63d12
  | 2026, "2145" => some 1057834
  -- Tax Year: 2026 Levy Code: 2151 Total Levy Rate: $10.57834 Total Senior Rate: $5.61286
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=6011200640
  -- SHA256 18302e3507c2623eb9ccb5a6c23694735da294311a59c1e336935dab11d9924b
  | 2026, "2151" => some 1057834
  -- Tax Year: 2026 Levy Code: 2163 Total Levy Rate: $9.31646 Total Senior Rate: $4.71205
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=5214520170
  -- SHA256 854f07774e3fccd84d8b40366a1eddaa01775abfaa3a50cda99b713c1d3b7794
  | 2026, "2163" => some 931646
  -- Tax Year: 2026 Levy Code: 2167 Total Levy Rate: $10.00933 Total Senior Rate: $5.61286
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=6623400231
  -- SHA256 8a68a8713745fb2dd9e258fc07e46a2f0b04bc87e532334026bb8b6892d51404
  | 2026, "2167" => some 1000933
  -- Tax Year: 2026 Levy Code: 2170 Total Levy Rate: $10.00933 Total Senior Rate: $5.61286
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0622059001
  -- SHA256 26e1c673e372408af084251a0c53b4a93d4a6f3ff5c2bbbcfcdcf4a2c97cf5e5
  | 2026, "2170" => some 1000933
  -- Tax Year: 2026 Levy Code: 2174 Total Levy Rate: $8.66188 Total Senior Rate: $4.02338
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1524069062
  -- SHA256 d6b8bf3dc6a5f6e745ad48e7e8196a1e9b1d7ab0a6bdb858f2c7e827c07cd100
  | 2026, "2174" => some 866188
  -- Tax Year: 2026 Levy Code: 2187 Total Levy Rate: $8.43681 Total Senior Rate: $4.36111
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7504021600
  -- SHA256 ad2110885e09e883c75c44cd3354321bdeab530028186cb9d2bae78dd84d776d
  | 2026, "2187" => some 843681
  -- Tax Year: 2026 Levy Code: 2202 Total Levy Rate: $8.62779 Total Senior Rate: $4.02338
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7796120160
  -- SHA256 5026707a5a5139805a46e84048367effffca6aa08abd55624aacb32ab618c9d8
  | 2026, "2202" => some 862779
  -- Tax Year: 2026 Levy Code: 2204 Total Levy Rate: $8.59547 Total Senior Rate: $4.51977
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7504400820
  -- SHA256 c87ffae24d529016f4d3a6d8ce811ad0e8fbf5dc4032791f7a3664c8ee080b0b
  | 2026, "2204" => some 859547
  -- Tax Year: 2026 Levy Code: 2208 Total Levy Rate: $8.59547 Total Senior Rate: $4.51977
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2025069080
  -- SHA256 87eb0ed7d900fbcb68f686c9b600a0ca02b44c6690fae17d8ecb811860071e8a
  | 2026, "2208" => some 859547
  -- Tax Year: 2026 Levy Code: 2209 Total Levy Rate: $8.59547 Total Senior Rate: $4.51977
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1240700075
  -- SHA256 4f623d558c887b30018ba833040c026b23ec313e0369a92af462ae86e655c994
  | 2026, "2209" => some 859547
  -- Tax Year: 2026 Levy Code: 2210 Total Levy Rate: $11.19578 Total Senior Rate: $5.20778
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=4439200055
  -- SHA256 f640212d976eddf8adc54711415b44ae4400c802bb377b09211cad5efe9b4949
  | 2026, "2210" => some 1119578
  -- Tax Year: 2026 Levy Code: 2211 Total Levy Rate: $11.19578 Total Senior Rate: $5.20778
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0322049058
  -- SHA256 3e90f3884ce629ac8018d6db1a79929ece743ac2399e10f12a94ad9adfd1e28c
  | 2026, "2211" => some 1119578
  -- Tax Year: 2026 Levy Code: 2212 Total Levy Rate: $11.19578 Total Senior Rate: $5.20778
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0040000055
  -- SHA256 2bc318eee852a1e2a3b1075e11750b85ad4b1c409132c19a4bcd3e4a266565a1
  | 2026, "2212" => some 1119578
  -- Tax Year: 2026 Levy Code: 2216 Total Levy Rate: $11.19578 Total Senior Rate: $5.20778
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=6083000109
  -- SHA256 f3fa0ef5c5322af6c1a069160097301d6f0e63c604020ce529adabf5472f3a38
  | 2026, "2216" => some 1119578
  -- Tax Year: 2026 Levy Code: 2225 Total Levy Rate: $11.93793 Total Senior Rate: $5.94993
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=8125200130
  -- SHA256 fe2f20cdaa987a3dc9f85123603114c87120ce0502fc9672fb1798383202916b
  | 2026, "2225" => some 1193793
  -- Tax Year: 2026 Levy Code: 2226 Total Levy Rate: $11.19578 Total Senior Rate: $5.20778
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=5379804570
  -- SHA256 47adac35db14acfef298d9b0a39afe44b9a9ac5f1060b75a832a271b6a96f835
  | 2026, "2226" => some 1119578
  -- Tax Year: 2026 Levy Code: 2228 Total Levy Rate: $11.19578 Total Senior Rate: $5.20778
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1022049193
  -- SHA256 0ad2755cb84f072804498e43635c710a5fd55e9c8ccffa55b2d29ecda54e4d3c
  | 2026, "2228" => some 1119578
  -- Tax Year: 2026 Levy Code: 2230 Total Levy Rate: $11.93793 Total Senior Rate: $5.94993
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7684000090
  -- SHA256 ee063c2599991fa53659d06172ec0e8c60ba0ad8c873ccc774a42d0c7327368a
  | 2026, "2230" => some 1193793
  -- Tax Year: 2026 Levy Code: 2231 Total Levy Rate: $11.19578 Total Senior Rate: $5.20778
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0240000182
  -- SHA256 d2bce0377fd4215d8bd5ac6428194725727102743afebb58376eaaae6da27a1b
  | 2026, "2231" => some 1119578
  -- Tax Year: 2026 Levy Code: 2232 Total Levy Rate: $11.93793 Total Senior Rate: $5.94993
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3423049348
  -- SHA256 28515cdb6fe8a055d295db65b6e54c2ac44fed1f72faf5afc77acc28ea186ac5
  | 2026, "2232" => some 1193793
  -- Tax Year: 2026 Levy Code: 2252 Total Levy Rate: $10.34640 Total Senior Rate: $5.94993
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7330050310
  -- SHA256 e72e3bf07f4388b54ad2ccc90a50011763fdb6a3a9cc5c1c82cc5b6ae457a295
  | 2026, "2252" => some 1034640
  -- Tax Year: 2026 Levy Code: 2263 Total Levy Rate: $9.95297 Total Senior Rate: $4.68557
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1527000040
  -- SHA256 4a717281d7ba56a779ae7712154a5be2308009e826e971975885ccfdd0551c2c
  | 2026, "2263" => some 995297
  -- Tax Year: 2026 Levy Code: 2266 Total Levy Rate: $9.95297 Total Senior Rate: $4.68557
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3670500725
  -- SHA256 36e2a4d773766133ca8aae769fd61506104fed18ba1b54b6870999ef0f906f8a
  | 2026, "2266" => some 995297
  -- Tax Year: 2026 Levy Code: 2270 Total Levy Rate: $7.45423 Total Senior Rate: $5.29653
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2626119065
  -- SHA256 37a6e0e918042843791f68c0344f838d91a15d95b334e22a6721b66a827d4604
  | 2026, "2270" => some 745423
  -- Tax Year: 2026 Levy Code: 2277 Total Levy Rate: $9.29531 Total Senior Rate: $4.71814
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7853420240
  -- SHA256 eb45a23158087b5835f6cb72e71af5bbea063df54f94634cb8ac5c3ff64b254c
  | 2026, "2277" => some 929531
  -- Tax Year: 2026 Levy Code: 2320 Total Levy Rate: $12.80351 Total Senior Rate: $6.30951
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=5379200232
  -- SHA256 49adb6a28c8d801e1efc54622db1e53cf4a6c4d765014175b4bb211dd2d4e98b
  | 2026, "2320" => some 1280351
  -- Tax Year: 2026 Levy Code: 2326 Total Levy Rate: $12.06136 Total Senior Rate: $5.56736
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=5379800245
  -- SHA256 801b29d6444327b96d81e057179e0d86270d8536c1ea980c3ee3ab88cd367c33
  | 2026, "2326" => some 1206136
  -- Tax Year: 2026 Levy Code: 2401 Total Levy Rate: $10.98537 Total Senior Rate: $5.56736
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0040000520
  -- SHA256 178a53b87bcda6a98c781720a3228f225f0adc8094df9a9c40b4507652a0e810
  | 2026, "2401" => some 1098537
  -- Tax Year: 2026 Levy Code: 2405 Total Levy Rate: $11.72752 Total Senior Rate: $6.30951
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2623049096
  -- SHA256 8b3dfb864fde43ebe7fe1480922bc6d05bd6e161330dbde936881a07727acad4
  | 2026, "2405" => some 1172752
  -- Tax Year: 2026 Levy Code: 2406 Total Levy Rate: $10.98537 Total Senior Rate: $5.56736
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2386600050
  -- SHA256 6d2cef021c5534b31aa8e4ef6dd91649ae076feb329645a8d25700a9039a23a8
  | 2026, "2406" => some 1098537
  -- Tax Year: 2026 Levy Code: 2408 Total Levy Rate: $10.98537 Total Senior Rate: $5.56736
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3365900240
  -- SHA256 2e9421187c7966c88221613b1b0db3a8315ad10d31430b2795585b6a7ae58bae
  | 2026, "2408" => some 1098537
  -- Tax Year: 2026 Levy Code: 2413 Total Levy Rate: $10.98537 Total Senior Rate: $5.56736
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0042000264
  -- SHA256 1004c0a727c5bf72290822a33baafeb2494dc9f62f0e9ee2f063aa9feddd0368
  | 2026, "2413" => some 1098537
  -- Tax Year: 2026 Levy Code: 2421 Total Levy Rate: $11.72752 Total Senior Rate: $6.30951
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=8125200390
  -- SHA256 2de1905a8cc3a668da6b299d1ddf8ffddb86687b045917e0136a0c7870ce60cd
  | 2026, "2421" => some 1172752
  -- Tax Year: 2026 Levy Code: 2423 Total Levy Rate: $10.98537 Total Senior Rate: $5.56736
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=8108600685
  -- SHA256 c4737e8cdcf61b669c84fc9f5471115574f27d87170faeeadef83ce7478b9066
  | 2026, "2423" => some 1098537
  -- Tax Year: 2026 Levy Code: 2426 Total Levy Rate: $11.78099 Total Senior Rate: $6.30951
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0005800028
  -- SHA256 cccdc12a21f86e204b2770a24717df1983e02d16f2746365c8e9ff7dacd7a827
  | 2026, "2426" => some 1178099
  -- Tax Year: 2026 Levy Code: 2430 Total Levy Rate: $9.74869 Total Senior Rate: $5.56736
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=6874200465
  -- SHA256 53271f554c10cfeee10ad3f6c60555ea4e4dca4c03043501a286b1a6ba95b404
  | 2026, "2430" => some 974869
  -- Tax Year: 2026 Levy Code: 2505 Total Levy Rate: $9.02840 Total Senior Rate: $4.56230
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0226059140
  -- SHA256 2207e18826f16e9189c56081c27818e4c9bd84cf6d31bdc1ca7399cd11a7038c
  | 2026, "2505" => some 902840
  -- Tax Year: 2026 Levy Code: 2660 Total Levy Rate: $6.51377 Total Senior Rate: $3.06938
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0540100075
  -- SHA256 28d918bdbd35d1fe53a2640dc1701f2ea61798d02fae4b416f72b0adea1bcca0
  | 2026, "2660" => some 651377
  -- Tax Year: 2026 Levy Code: 2670 Total Levy Rate: $7.01016 Total Senior Rate: $3.56577
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=9808100183
  -- SHA256 024e5b60234e784ab2d17ec9ec843d308924aff84e3907e25db12604240ce7e0
  | 2026, "2670" => some 701016
  -- Tax Year: 2026 Levy Code: 3015 Total Levy Rate: $8.94047 Total Senior Rate: $5.26514
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2185000495
  -- SHA256 d17915fa15416f14347a082760ff855e345122bf03e5c48a324af6476bd4ada6
  | 2026, "3015" => some 894047
  -- Tax Year: 2026 Levy Code: 3305 Total Levy Rate: $9.87021 Total Senior Rate: $5.26412
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=4016800040
  -- SHA256 acd238654117b085e115b855a6cc3234bf455d476c1b7351fd1a5f238034b6b0
  | 2026, "3305" => some 987021
  -- Tax Year: 2026 Levy Code: 3415 Total Levy Rate: $9.87021 Total Senior Rate: $5.26412
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2222049053
  -- SHA256 77f0bcd207199f72633c98ad82092a3bca911466efa6d0bce4c9e6db0f1ae440
  | 2026, "3415" => some 987021
  -- Tax Year: 2026 Levy Code: 3425 Total Levy Rate: $9.87021 Total Senior Rate: $5.26412
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3322049209
  -- SHA256 5f36d75a2f05fa9d802b680f88b6e3573b4b9046a79547269662092a882b06ea
  | 2026, "3425" => some 987021
  -- Tax Year: 2026 Levy Code: 3490 Total Levy Rate: $9.87021 Total Senior Rate: $5.26412
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=4031100340
  -- SHA256 fb25aa52cfe600ac4aae9b20a8d856a3a98a2e42e14128a130bd96f7c67be9b7
  | 2026, "3490" => some 987021
  -- Tax Year: 2026 Levy Code: 3531 Total Levy Rate: $8.26180 Total Senior Rate: $4.10911
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0821079063
  -- SHA256 acbfc78554487fe6c05a863a947c9d158738d29068da5b80841977c20bd5dc32
  | 2026, "3531" => some 826180
  -- Tax Year: 2026 Levy Code: 3532 Total Levy Rate: $9.76180 Total Senior Rate: $5.60911
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0821079094
  -- SHA256 dafee2f26214011dd127f5419ec1bc3c02173665520b903fa5d9aa47bd1ea682
  | 2026, "3532" => some 976180
  -- Tax Year: 2026 Levy Code: 3550 Total Levy Rate: $9.76180 Total Senior Rate: $5.60911
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2521069040
  -- SHA256 51caa02b1faa380f9fb39bee2443765f366a33d19da5e5016f6b057612663db6
  | 2026, "3550" => some 976180
  -- Tax Year: 2026 Levy Code: 3565 Total Levy Rate: $9.89586 Total Senior Rate: $5.60911
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3321069011
  -- SHA256 6f1262aa75ab1e2d4429769f96dc7c4dab92513993023917f9ee9dd2b0fc6c18
  | 2026, "3565" => some 989586
  -- Tax Year: 2026 Levy Code: 3575 Total Levy Rate: $8.79165 Total Senior Rate: $4.63896
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2622079161
  -- SHA256 76d33c3d4dcc766d15c400b87e1545f6a931dc122da15fc5d1185df61259b616
  | 2026, "3575" => some 879165
  -- Tax Year: 2026 Levy Code: 3705 Total Levy Rate: $11.25314 Total Senior Rate: $5.26514
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2898600053
  -- SHA256 35bd782255d8a71672da634f5bf23ae2adc0d292857c1ff83456ff7ea46621d9
  | 2026, "3705" => some 1125314
  -- Tax Year: 2026 Levy Code: 3710 Total Levy Rate: $11.25314 Total Senior Rate: $5.26514
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0795001735
  -- SHA256 37083b5666a73ba3faf3529fe4e916b92a2e639a147a1b8cdbe6597eaff90c36
  | 2026, "3710" => some 1125314
  -- Tax Year: 2026 Levy Code: 3850 Total Levy Rate: $11.25314 Total Senior Rate: $5.26514
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0123039100
  -- SHA256 f9da99813216e50bba07fadd04f8f4228e66b11261635f3ed54a35804cf58585
  | 2026, "3850" => some 1125314
  -- Tax Year: 2026 Levy Code: 4045 Total Levy Rate: $10.71432 Total Senior Rate: $6.52179
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2023039017
  -- SHA256 105833320822ae4d25839a170f7c7221b3a74a6f7738aecb7fbc7060b008fec3
  | 2026, "4045" => some 1071432
  -- Tax Year: 2026 Levy Code: 4050 Total Levy Rate: $10.71432 Total Senior Rate: $6.52179
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7930000210
  -- SHA256 6157effa083a6887834a975b3d46969bacd031af9e317c37ae90fd5bafe5a9fc
  | 2026, "4050" => some 1071432
  -- Tax Year: 2026 Levy Code: 4055 Total Levy Rate: $10.71432 Total Senior Rate: $6.52179
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3023039158
  -- SHA256 9534a16e932ce3146cf994b8009b37aacb3ddbd927ef24d7492ffff70256d0da
  | 2026, "4055" => some 1071432
  -- Tax Year: 2026 Levy Code: 4060 Total Levy Rate: $10.71432 Total Senior Rate: $6.52179
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2923039077
  -- SHA256 cb21329d2a6b806ece8a9a9a20425824e9c1701842a2ca8eac60062ddd6575c5
  | 2026, "4060" => some 1071432
  -- Tax Year: 2026 Levy Code: 4125 Total Levy Rate: $11.47540 Total Senior Rate: $6.50992
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2144800008
  -- SHA256 11a7ba86486b2871bb402dabcc4365be457a9329690974a9c15cd1966722620b
  | 2026, "4125" => some 1147540
  -- Tax Year: 2026 Levy Code: 4126 Total Levy Rate: $11.47540 Total Senior Rate: $6.50992
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0185000095
  -- SHA256 17c4e769e25ef98b759b808964715357901383b23b399d0fd415ae4f6b618b87
  | 2026, "4126" => some 1147540
  -- Tax Year: 2026 Levy Code: 4155 Total Levy Rate: $10.94395 Total Senior Rate: $5.97847
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0423059281
  -- SHA256 690553b521c2a6073b811c3eab7fd609c4bd536af5878183793c26ef7d985e0b
  | 2026, "4155" => some 1094395
  -- Tax Year: 2026 Levy Code: 4205 Total Levy Rate: $11.47540 Total Senior Rate: $6.50992
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=6669130310
  -- SHA256 b8f2493de0e56f69793590da7c535296989aed0c64d53940377610286885d8c6
  | 2026, "4205" => some 1147540
  -- Tax Year: 2026 Levy Code: 4215 Total Levy Rate: $11.47540 Total Senior Rate: $6.50992
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2172000560
  -- SHA256 517b0f7ddc9e9d7a6f7fd36389dc2287850df5582184fd8e1f19c29059c97feb
  | 2026, "4215" => some 1147540
  -- Tax Year: 2026 Levy Code: 4216 Total Levy Rate: $11.47540 Total Senior Rate: $6.50992
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1123049024
  -- SHA256 65539052ce9cab7674094fe96eb8fe73a3eabe032d951e86f541d496ad9187a8
  | 2026, "4216" => some 1147540
  -- Tax Year: 2026 Levy Code: 4340 Total Levy Rate: $10.94395 Total Senior Rate: $5.97847
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1523059200
  -- SHA256 07b2c02ea94b77bcec377d168ee38f6cc91e51c330f06f1268d221063f488ae8
  | 2026, "4340" => some 1094395
  -- Tax Year: 2026 Levy Code: 4398 Total Levy Rate: $10.94395 Total Senior Rate: $5.97847
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2314300760
  -- SHA256 84420b863d3e83b3ea2368532f0d93eb68858f695c1faa8773273b87eef88d66
  | 2026, "4398" => some 1094395
  -- Tax Year: 2026 Levy Code: 4399 Total Levy Rate: $10.78529 Total Senior Rate: $5.81981
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2323059108
  -- SHA256 bf9f92a95ba6bf68f6b9ad7fb297a18e7bc068792701c200f0a70d8a3f27da07
  | 2026, "4399" => some 1078529
  -- Tax Year: 2026 Levy Code: 4730 Total Levy Rate: $12.16829 Total Senior Rate: $5.60911
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2891400400
  -- SHA256 34c13d23e02d8651e518ec0a5908c4c188f4f62c61159115bda46bf1112f165a
  | 2026, "4730" => some 1216829
  -- Tax Year: 2026 Levy Code: 4736 Total Levy Rate: $12.31335 Total Senior Rate: $5.75417
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3751606715
  -- SHA256 e91b64f780af5ec78a91a68d610387c7ccce8a7a3e7553616c222bc4dcc67341
  | 2026, "4736" => some 1231335
  -- Tax Year: 2026 Levy Code: 4745 Total Levy Rate: $11.90693 Total Senior Rate: $5.26412
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3751606709
  -- SHA256 dd727d0cb19fcfbe6d2f054a2a65c5827dc2e8f1540a8e40c412c0c8ae504662
  | 2026, "4745" => some 1190693
  -- Tax Year: 2026 Levy Code: 4750 Total Levy Rate: $12.30235 Total Senior Rate: $5.60911
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2621059030
  -- SHA256 b9779570dbf00a346da0e1cafb966c4bec91ed689402afe03c292333ef0b7842
  | 2026, "4750" => some 1230235
  -- Tax Year: 2026 Levy Code: 4795 Total Levy Rate: $12.30235 Total Senior Rate: $5.60911
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2321059102
  -- SHA256 7f257cbacda3adc4c0fa8f9bef84cd2b97c3e5bde51107c3ac855c622110bec5
  | 2026, "4795" => some 1230235
  -- Tax Year: 2026 Levy Code: 4800 Total Levy Rate: $12.46139 Total Senior Rate: $5.90221
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=9360600085
  -- SHA256 553c405be30f0c75cdb5abddce457e42ca13f32476e7ef1b8f0e76bb90aa7c6f
  | 2026, "4800" => some 1246139
  -- Tax Year: 2026 Levy Code: 4845 Total Levy Rate: $9.59889 Total Senior Rate: $4.10911
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3123089021
  -- SHA256 730940d9f3a963839418d1097660c102ebea30c0c7f7009ded88c36a5e2fb0d1
  | 2026, "4845" => some 959889
  -- Tax Year: 2026 Levy Code: 4860 Total Levy Rate: $11.05964 Total Senior Rate: $5.56986
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0622079095
  -- SHA256 6f773124870dd5056204c8e9398f7cdde827856b691e52a758ad5384afd42dc0
  | 2026, "4860" => some 1105964
  -- Tax Year: 2026 Levy Code: 4864 Total Levy Rate: $11.05964 Total Senior Rate: $5.56986
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2022069113
  -- SHA256 af957ba08ea8ebd39f7bbd624ffd21e03994c8707093e3bbfc656a7237c5d109
  | 2026, "4864" => some 1105964
  -- Tax Year: 2026 Levy Code: 4865 Total Levy Rate: $11.80179 Total Senior Rate: $6.31201
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2423059072
  -- SHA256 e94a73c74bfce0f0678400a6e82a2adb6f6a3618f3c1911af772008098d3728d
  | 2026, "4865" => some 1180179
  -- Tax Year: 2026 Levy Code: 4870 Total Levy Rate: $10.12874 Total Senior Rate: $4.63896
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2408800121
  -- SHA256 aec60e2a42052e048f95554d4c6160da1b61f0782e308349d9160478c701d50b
  | 2026, "4870" => some 1012874
  -- Tax Year: 2026 Levy Code: 4880 Total Levy Rate: $11.05964 Total Senior Rate: $5.56986
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=5113200370
  -- SHA256 ea6f2d12c876b53e63b02ae059fa36860e35915a4871ec9ad212871834c432da
  | 2026, "4880" => some 1105964
  -- Tax Year: 2026 Levy Code: 5040 Total Levy Rate: $10.14002 Total Senior Rate: $5.74355
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1422059096
  -- SHA256 c14126bc9f9fe217dc8c6f275341c4feee5739b9055bf9d641c3751e2d621fc6
  | 2026, "5040" => some 1014002
  -- Tax Year: 2026 Levy Code: 5042 Total Levy Rate: $10.29868 Total Senior Rate: $5.90221
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3522049051
  -- SHA256 68f66571a2788c20432fac8ad904faa7d2c22bb64363015f2830880b51daa7f2
  | 2026, "5042" => some 1029868
  -- Tax Year: 2026 Levy Code: 5090 Total Levy Rate: $10.14002 Total Senior Rate: $5.74355
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1122059027
  -- SHA256 bc3509cee939b5b12f5fbdc60da268a2bb15be89c6cd5ebc5fa5496542edc5b1
  | 2026, "5090" => some 1014002
  -- Tax Year: 2026 Levy Code: 5095 Total Levy Rate: $10.29868 Total Senior Rate: $5.90221
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2459500160
  -- SHA256 f68abb5dfbab327a15f93c52317f1911541ac8aa7c2e6d60c46062f7ec376b5f
  | 2026, "5095" => some 1029868
  -- Tax Year: 2026 Levy Code: 5100 Total Levy Rate: $10.21628 Total Senior Rate: $5.81981
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=8691500780
  -- SHA256 a20c1e095c244521776248d95493315cc9b869631357cfd4bdbc3459fa72535e
  | 2026, "5100" => some 1021628
  -- Tax Year: 2026 Levy Code: 5103 Total Levy Rate: $10.37494 Total Senior Rate: $5.97847
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0053310060
  -- SHA256 fe6e0ddd6d0c3ceb87fac6bed191841f90c670ad29f9a71374fb7649330f0b88
  | 2026, "5103" => some 1037494
  -- Tax Year: 2026 Levy Code: 5143 Total Levy Rate: $10.74773 Total Senior Rate: $6.35126
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7843500380
  -- SHA256 cb1cbdeab1e50392982022a4405c70028e055d41e9493cf7aca03ec73c9154b2
  | 2026, "5143" => some 1074773
  -- Tax Year: 2026 Levy Code: 5145 Total Levy Rate: $10.14002 Total Senior Rate: $5.74355
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3622059119
  -- SHA256 8872573395a5614dfabac9745242ab1a44bec823363a5340aad0c68ac852a340
  | 2026, "5145" => some 1014002
  -- Tax Year: 2026 Levy Code: 5148 Total Levy Rate: $10.70848 Total Senior Rate: $6.31201
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3122069084
  -- SHA256 2ee31561d035f13b8d5737a432d8fc9ec3ced6c7b8cba9c7ec891f9f82821319
  | 2026, "5148" => some 1070848
  -- Tax Year: 2026 Levy Code: 5150 Total Levy Rate: $10.88179 Total Senior Rate: $6.35126
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0221059009
  -- SHA256 8250cca3e762094ab60521b5ec020fd35007eb62425f310fd36532c01dfd25f8
  | 2026, "5150" => some 1088179
  -- Tax Year: 2026 Levy Code: 5160 Total Levy Rate: $10.21628 Total Senior Rate: $5.81981
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7702600690
  -- SHA256 5eef9221112811ef95d89e406fbf5f14304b2006aef1c04947a98be5135df3ec
  | 2026, "5160" => some 1021628
  -- Tax Year: 2026 Levy Code: 5162 Total Levy Rate: $10.37494 Total Senior Rate: $5.97847
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2473481050
  -- SHA256 6cbdd702b670dacf20fa066aa24db92f0f12b0306b5247345fd66b5c8cbf6c7b
  | 2026, "5162" => some 1037494
  -- Tax Year: 2026 Levy Code: 5226 Total Levy Rate: $10.15313 Total Senior Rate: $5.26412
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3750604118
  -- SHA256 88c928438411ac02250995f872db32e309baaec7c8e7c4a61207a776492f6036
  | 2026, "5226" => some 1015313
  -- Tax Year: 2026 Levy Code: 6075 Total Levy Rate: $6.14627 Total Senior Rate: $4.10911
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2826129012
  -- SHA256 b56df4a3230d6a75427758abd1d889dad7183d158c675dde35eaff71f5f3c6da
  | 2026, "6075" => some 614627
  -- Tax Year: 2026 Levy Code: 6076 Total Levy Rate: $7.76681 Total Senior Rate: $5.60911
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=8732700170
  -- SHA256 26a4080bf2d994364096e9badd2b99efe3e1238e199a696e53f29bf6bc2da1c5
  | 2026, "6076" => some 776681
  -- Tax Year: 2026 Levy Code: 6370 Total Levy Rate: $7.96806 Total Senior Rate: $4.10911
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0726099002
  -- SHA256 8325738db00a6b9c1161ae7fdbce5168d9cd101e62ee9904330c619563e63cb1
  | 2026, "6370" => some 796806
  -- Tax Year: 2026 Levy Code: 6371 Total Levy Rate: $8.46445 Total Senior Rate: $4.60550
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3426079085
  -- SHA256 c656fe7a395cf380ab41837cb6ce6e1cd2e118e87b4310b75955e45a0d6ed69a
  | 2026, "6371" => some 846445
  -- Tax Year: 2026 Levy Code: 6373 Total Levy Rate: $8.21812 Total Senior Rate: $4.35917
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1125079108
  -- SHA256 d93880c6bf1c2874982e12b79fa678979a6edd80a1f40c0daa67e2133c4bd020
  | 2026, "6373" => some 821812
  -- Tax Year: 2026 Levy Code: 6395 Total Levy Rate: $8.84511 Total Senior Rate: $4.98616
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0203101485
  -- SHA256 e34d68c6dc0ecb56f8d852c8615cb319349098f750a5459ce87ffd586c93e987
  | 2026, "6395" => some 884511
  -- Tax Year: 2026 Levy Code: 6405 Total Levy Rate: $9.38672 Total Senior Rate: $5.49368
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2726079021
  -- SHA256 607bcfe7ea90433671d829d412b1920a93b7c51a6884158e033daeec6b336234
  | 2026, "6405" => some 938672
  -- Tax Year: 2026 Levy Code: 6407 Total Levy Rate: $9.14039 Total Senior Rate: $5.24735
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0925079024
  -- SHA256 f485dbc918a7da659d9d34b1508d0f8e9cb304e7e7040aef0bfd5869f011c9de
  | 2026, "6407" => some 914039
  -- Tax Year: 2026 Levy Code: 6420 Total Levy Rate: $9.31608 Total Senior Rate: $5.35689
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1626079089
  -- SHA256 f55bbffa91982900b99ee911233cb2f1d936838a64888ceb79de4f230faf9570
  | 2026, "6420" => some 931608
  -- Tax Year: 2026 Levy Code: 6428 Total Levy Rate: $8.95103 Total Senior Rate: $5.09208
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=8682290170
  -- SHA256 ee575b6ffd7897f7871fc571563f55703da62aa755d7aa29e6dc24ba19d89350
  | 2026, "6428" => some 895103
  -- Tax Year: 2026 Levy Code: 6435 Total Levy Rate: $9.38672 Total Senior Rate: $5.49368
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=8016100061
  -- SHA256 d82bd27985aeba24beebcea2727f214eef3a8c7b21dbfcce1a7bd684ca972370
  | 2026, "6435" => some 938672
  -- Tax Year: 2026 Levy Code: 6440 Total Levy Rate: $9.31608 Total Senior Rate: $5.35689
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1550000697
  -- SHA256 241ba1da1543ebabe70a1f398ef8bb19cb20b7a52de19bda75afa6a15c643784
  | 2026, "6440" => some 931608
  -- Tax Year: 2026 Levy Code: 6445 Total Levy Rate: $9.34150 Total Senior Rate: $5.48255
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1427300080
  -- SHA256 6dee81102eee19c543335a700dc14db36e5f349566bd9f3a3f93ee732db97f3c
  | 2026, "6445" => some 934150
  -- Tax Year: 2026 Levy Code: 6510 Total Levy Rate: $10.52116 Total Senior Rate: $4.99729
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2023069012
  -- SHA256 2b7a4d9ab4b3e24ed97e23a4181478b4e23b4d0a7233e4d581203546fb1dcaae
  | 2026, "6510" => some 1052116
  -- Tax Year: 2026 Levy Code: 6530 Total Levy Rate: $11.30959 Total Senior Rate: $5.81981
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=4459000090
  -- SHA256 7ff462ef514a6294242f0c75fad9c3ee3f32f3518a4b4537409c4d467fc42daa
  | 2026, "6530" => some 1130959
  -- Tax Year: 2026 Levy Code: 6589 Total Levy Rate: $8.98529 Total Senior Rate: $4.40812
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1124079025
  -- SHA256 2bf72ef06feefd56e061a3ccf88f14ef0f65c6a55ce838337edbd875a029b97d
  | 2026, "6589" => some 898529
  -- Tax Year: 2026 Levy Code: 6620 Total Levy Rate: $9.85861 Total Senior Rate: $5.24735
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0223079083
  -- SHA256 713b04a23f1c45cab709533ae19e33ead6de60c18c1e031b74e6435ec8dfbc44
  | 2026, "6620" => some 985861
  -- Tax Year: 2026 Levy Code: 6626 Total Levy Rate: $10.38086 Total Senior Rate: $5.80369
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3125079050
  -- SHA256 d75b3b5110ac56f383e38df8be1eb18cec0050702efa78fd770cc54e496604d9
  | 2026, "6626" => some 1038086
  -- Tax Year: 2026 Levy Code: 6631 Total Levy Rate: $10.38086 Total Senior Rate: $5.80369
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2224079072
  -- SHA256 2ece3bebf23d946546888452ecd3d9cf9f6a9c315b58cdf161882d643620efbe
  | 2026, "6631" => some 1038086
  -- Tax Year: 2026 Levy Code: 6640 Total Levy Rate: $9.56333 Total Senior Rate: $4.98616
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0203900240
  -- SHA256 4037fa43521c00220558a1c841ea53df26f294a9f56059b738111b30cee8911c
  | 2026, "6640" => some 956333
  -- Tax Year: 2026 Levy Code: 6641 Total Levy Rate: $10.05972 Total Senior Rate: $5.48255
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2325069100
  -- SHA256 9c513ec46755335bb34f2d52f4b37846abbeaee0bbf88ff63e60f7e8e83b8999
  | 2026, "6641" => some 1005972
  -- Tax Year: 2026 Levy Code: 6645 Total Levy Rate: $10.05972 Total Senior Rate: $5.48255
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2425069101
  -- SHA256 78d7942345303a9f6c49b6c67b16407c2cb14b2bc4f2fb54448293ea0172d0cc
  | 2026, "6645" => some 1005972
  -- Tax Year: 2026 Levy Code: 6674 Total Levy Rate: $9.69773 Total Senior Rate: $5.05945
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2223089030
  -- SHA256 4800a10c4f6236605347ce1903ec565eece6f153dfe414c2d26264910e8b070d
  | 2026, "6674" => some 969773
  -- Tax Year: 2026 Levy Code: 6675 Total Levy Rate: $10.22125 Total Senior Rate: $5.42258
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1423089152
  -- SHA256 98827434785273bb54a867fdacfad8fc9e709832b51072fb523e23c037369cbd
  | 2026, "6675" => some 1022125
  -- Tax Year: 2026 Levy Code: 6676 Total Levy Rate: $9.69773 Total Senior Rate: $5.05945
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0123079001
  -- SHA256 263d5c2393fb35180f8a345fb324b480f76b2e2f77c6120d7af542db24668d0c
  | 2026, "6676" => some 969773
  -- Tax Year: 2026 Levy Code: 6683 Total Levy Rate: $9.99899 Total Senior Rate: $5.35917
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2822600780
  -- SHA256 6a00e4d1dfa708fe277c852713988cbca24de013506d93833fb8d42437da3e12
  | 2026, "6683" => some 999899
  -- Tax Year: 2026 Levy Code: 6825 Total Levy Rate: $9.63579 Total Senior Rate: $4.99729
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1224069091
  -- SHA256 277b19cea608df34f57ca974a892d50f99f33efa152717f6d10492841a691a42
  | 2026, "6825" => some 963579
  -- Tax Year: 2026 Levy Code: 6855 Total Levy Rate: $9.63579 Total Senior Rate: $4.99729
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0223059098
  -- SHA256 cc7ef3d150d22061daf0b7722155a61827c133c7df7c3ab18c2bc10da6c5472a
  | 2026, "6855" => some 963579
  -- Tax Year: 2026 Levy Code: 6856 Total Levy Rate: $9.79445 Total Senior Rate: $5.15595
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1023059396
  -- SHA256 ec5af3cdc1efbd9b3e757ac7467a626227408d02e25077da553c563bd8c7ecb0
  | 2026, "6856" => some 979445
  -- Tax Year: 2026 Levy Code: 6867 Total Levy Rate: $9.68207 Total Senior Rate: $5.07766
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=9353300970
  -- SHA256 dfd13323ff5f9d2be769d24dfbbbea7e636551566738c055796be66d9c4144c7
  | 2026, "6867" => some 968207
  -- Tax Year: 2026 Levy Code: 6872 Total Levy Rate: $10.58288 Total Senior Rate: $5.97847
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2323059200
  -- SHA256 f096ef40933582790e99ea5211999132fca83db7a799bc40414f2f994aae3f8d
  | 2026, "6872" => some 1058288
  -- Tax Year: 2026 Levy Code: 6978 Total Levy Rate: $9.79445 Total Senior Rate: $5.15595
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1924069062
  -- SHA256 3d165455207ec2f199ab0b53dcfa304942754e7fcadaf9f9c354974182218462
  | 2026, "6978" => some 979445
  -- Tax Year: 2026 Levy Code: 6981 Total Levy Rate: $9.63579 Total Senior Rate: $4.99729
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2524069028
  -- SHA256 97f96cf591dc7e759af3cb0117545bfda612ce1b8ff71650038a0dfe9fd88cea
  | 2026, "6981" => some 963579
  -- Tax Year: 2026 Levy Code: 6991 Total Levy Rate: $10.17427 Total Senior Rate: $5.56986
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3323069083
  -- SHA256 89998df2775fe1672f04f1d960d44c88bae9bec8923d7916c2e38cbae1fa99f0
  | 2026, "6991" => some 1017427
  -- Tax Year: 2026 Levy Code: 6999 Total Levy Rate: $9.88585 Total Senior Rate: $5.24735
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=6893300405
  -- SHA256 fe47b3306d693e8bf00519eb0c3dd97a5689076eeb6a47611860f7b904c8fd52
  | 2026, "6999" => some 988585
  -- Tax Year: 2026 Levy Code: 7260 Total Levy Rate: $9.55825 Total Senior Rate: $5.48255
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1025069208
  -- SHA256 9a59e52124088114ea46955d14eb22616c3bc1e668d8a69a08a1a2d2b2c3820d
  | 2026, "7260" => some 955825
  -- Tax Year: 2026 Levy Code: 7278 Total Levy Rate: $9.55825 Total Senior Rate: $5.48255
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1625069088
  -- SHA256 00b37ded9bf8d09b169d37ed796dcea26fefd047dd8e6426bc1fb4ebeb01d3db
  | 2026, "7278" => some 955825
  -- Tax Year: 2026 Levy Code: 7370 Total Levy Rate: $9.76213 Total Senior Rate: $5.65234
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=2625069103
  -- SHA256 a5ff2eb7b6767b17f10d54e16da00856fa75d8bfa34f65f4308cfb9931a0c42f
  | 2026, "7370" => some 976213
  -- Tax Year: 2026 Levy Code: 7380 Total Levy Rate: $9.55825 Total Senior Rate: $5.48255
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1125069074
  -- SHA256 3b3f138a17b20018e7126d9a504fe124e4e2325d53ecf069a8f924d8d82b819d
  | 2026, "7380" => some 955825
  -- Tax Year: 2026 Levy Code: 7390 Total Levy Rate: $9.71691 Total Senior Rate: $5.64121
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3825800380
  -- SHA256 28b95bc4114a07a6daae06c60ad5671558e6efddd94cc13dbf0155407ea7c9cd
  | 2026, "7390" => some 971691
  -- Tax Year: 2026 Levy Code: 7405 Total Levy Rate: $9.71691 Total Senior Rate: $5.64121
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3026069057
  -- SHA256 1acc007aefb99f37a74e28e701ad249013fe8146cca37fab26369d5f5baf9734
  | 2026, "7405" => some 971691
  -- Tax Year: 2026 Levy Code: 7415 Total Levy Rate: $9.55825 Total Senior Rate: $5.48255
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=7701960590
  -- SHA256 3ecabfead16877a346f00d20a09e5d4ba18b101a7846d9c177996b6043e9fc66
  | 2026, "7415" => some 955825
  -- Tax Year: 2026 Levy Code: 7420 Total Levy Rate: $9.16778 Total Senior Rate: $5.09208
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=3216500010
  -- SHA256 895affd8b19eea762b6ffdfbb6069623dcc947b2876d58b466d3749e8f3dedee
  | 2026, "7420" => some 916778
  -- Tax Year: 2026 Levy Code: 7425 Total Levy Rate: $9.32644 Total Senior Rate: $5.25074
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1926069030
  -- SHA256 3981b34e1d88d5599b1ff1cd6c2b28fd61f07783f3188b7da602875321e8fcb2
  | 2026, "7425" => some 932644
  -- Tax Year: 2026 Levy Code: 7510 Total Levy Rate: $9.60792 Total Senior Rate: $5.14182
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1026069154
  -- SHA256 1b043b85dffbee9ef73947fca84a14bc3dbaf9d81d69b9ea1b989d12dadced08
  | 2026, "7510" => some 960792
  -- Tax Year: 2026 Levy Code: 7570 Total Levy Rate: $9.60792 Total Senior Rate: $5.14182
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=1626069056
  -- SHA256 55fa46abbf38b0222e92f9261b7c4fef34f63e912c5fcc2a8b823d69f498e3e7
  | 2026, "7570" => some 960792
  -- Tax Year: 2025 Levy Code: 1059 Total Levy Rate: $9.04146 Total Senior Rate: $4.71616
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0011900050
  -- SHA256 8bb456d795a3d13dc8a7509806f42013461edc52d1aecd9df364d36032ebcb6a
  | 2025, "1059" => some 904146
  -- Tax Year: 2025 Levy Code: 1514 Total Levy Rate: $10.06883 Total Senior Rate: $5.19263
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0000200008
  -- SHA256 b865c8728f4568a3cd63e03259b30a1e823fc340591a9fb9fe5100d573a761be
  | 2025, "1514" => some 1006883
  -- Tax Year: 2025 Levy Code: 2196 Total Levy Rate: $8.80047 Total Senior Rate: $4.08587
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0098030720
  -- SHA256 4324129d2ecc7efb318312755aa40a8e6680897aa3f1df647af533ccd590dc57
  | 2025, "2196" => some 880047
  -- Tax Year: 2025 Levy Code: 2197 Total Levy Rate: $9.06642 Total Senior Rate: $4.35182
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0098020500
  -- SHA256 22b7723d240fb2128b797a2b2595f09da5f458351f27ff3a9eee829528a200eb
  | 2025, "2197" => some 906642
  -- Tax Year: 2025 Levy Code: 2198 Total Levy Rate: $9.11787 Total Senior Rate: $4.40327
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0098000740
  -- SHA256 9edbb1c133d611a40b4a99beaeeb3a4d4a07f33d7b218cfb509b7ba84fe33221
  | 2025, "2198" => some 911787
  -- Tax Year: 2025 Levy Code: 2330 Total Levy Rate: $10.61349 Total Senior Rate: $5.23776
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0001400005
  -- SHA256 234992891a0196fc73b8c3bc2b8c16c7841dbdfbb33514ee5bf924412de91614
  | 2025, "2330" => some 1061349
  -- Tax Year: 2025 Levy Code: 3030 Total Levy Rate: $8.62170 Total Senior Rate: $5.27901
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0001600062
  -- SHA256 c2b7077b3105d03f571e89740bf652622971a9316478902f99eed8e55ce77ed8
  | 2025, "3030" => some 862170
  -- Tax Year: 2025 Levy Code: 5065 Total Levy Rate: $10.37805 Total Senior Rate: $5.91574
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0121059113
  -- SHA256 931db0805d4695e57ba4933c3175a9937a62d4cc6a826c68ddd08feccef218f5
  | 2025, "5065" => some 1037805
  -- Tax Year: 2025 Levy Code: 6431 Total Levy Rate: $8.28719 Total Senior Rate: $4.38676
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0125079048
  -- SHA256 3321c497bf70a89ac1aa5fa16c674278d29d0e2fd01b06087192fe05c49dfee2
  | 2025, "6431" => some 828719
  -- Tax Year: 2025 Levy Code: 6436 Total Levy Rate: $9.26411 Total Senior Rate: $5.32694
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0125079046
  -- SHA256 6f24db538c608521c4e0dfa5cf0d52d69bb7ed8c5e9e1d8238f0bad69a797348
  | 2025, "6436" => some 926411
  -- Tax Year: 2025 Levy Code: 6634 Total Levy Rate: $10.58379 Total Senior Rate: $5.86919
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0098010030
  -- SHA256 8cd5e462b48e8a349b7a320652270d25cf0a8b3adffe92d19adc366d2b6bb740
  | 2025, "6634" => some 1058379
  -- Tax Year: 2025 Levy Code: 6980 Total Levy Rate: $8.66151 Total Senior Rate: $4.12081
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0123069001
  -- SHA256 3d44bbccc4eb2fe52c526be0e42497662cee6251de5a88e75241b3c992751c6a
  | 2025, "6980" => some 866151
  -- Tax Year: 2026 Levy Code: 1059 Total Levy Rate: $9.59585 Total Senior Rate: $5.19938
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0011900050
  -- SHA256 8bb456d795a3d13dc8a7509806f42013461edc52d1aecd9df364d36032ebcb6a
  | 2026, "1059" => some 959585
  -- Tax Year: 2026 Levy Code: 1514 Total Levy Rate: $10.63806 Total Senior Rate: $5.67258
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0000200008
  -- SHA256 b865c8728f4568a3cd63e03259b30a1e823fc340591a9fb9fe5100d573a761be
  | 2026, "1514" => some 1063806
  -- Tax Year: 2026 Levy Code: 2196 Total Levy Rate: $8.60055 Total Senior Rate: $4.02338
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0098030720
  -- SHA256 4324129d2ecc7efb318312755aa40a8e6680897aa3f1df647af533ccd590dc57
  | 2026, "2196" => some 860055
  -- Tax Year: 2026 Levy Code: 2197 Total Levy Rate: $8.85061 Total Senior Rate: $4.27344
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0098020500
  -- SHA256 22b7723d240fb2128b797a2b2595f09da5f458351f27ff3a9eee829528a200eb
  | 2026, "2197" => some 885061
  -- Tax Year: 2026 Levy Code: 2198 Total Levy Rate: $8.89956 Total Senior Rate: $4.32239
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0098000740
  -- SHA256 9edbb1c133d611a40b4a99beaeeb3a4d4a07f33d7b218cfb509b7ba84fe33221
  | 2026, "2198" => some 889956
  -- Tax Year: 2026 Levy Code: 2330 Total Levy Rate: $11.03884 Total Senior Rate: $5.56736
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0001400005
  -- SHA256 234992891a0196fc73b8c3bc2b8c16c7841dbdfbb33514ee5bf924412de91614
  | 2026, "2330" => some 1103884
  -- Tax Year: 2026 Levy Code: 3030 Total Levy Rate: $8.94047 Total Senior Rate: $5.26514
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0001600062
  -- SHA256 c2b7077b3105d03f571e89740bf652622971a9316478902f99eed8e55ce77ed8
  | 2026, "3030" => some 894047
  -- Tax Year: 2026 Levy Code: 5065 Total Levy Rate: $10.88179 Total Senior Rate: $6.35126
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0121059113
  -- SHA256 931db0805d4695e57ba4933c3175a9937a62d4cc6a826c68ddd08feccef218f5
  | 2026, "5065" => some 1088179
  -- Tax Year: 2026 Levy Code: 6431 Total Levy Rate: $8.21812 Total Senior Rate: $4.35917
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0125079048
  -- SHA256 3321c497bf70a89ac1aa5fa16c674278d29d0e2fd01b06087192fe05c49dfee2
  | 2026, "6431" => some 821812
  -- Tax Year: 2026 Levy Code: 6436 Total Levy Rate: $9.14039 Total Senior Rate: $5.24735
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0125079046
  -- SHA256 6f24db538c608521c4e0dfa5cf0d52d69bb7ed8c5e9e1d8238f0bad69a797348
  | 2026, "6436" => some 914039
  -- Tax Year: 2026 Levy Code: 6590 Total Levy Rate: $8.93634 Total Senior Rate: $4.35917
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0125089001
  -- SHA256 d893966416301a5d958ce7b6945ba4f96fecd8ad40570bc222cae5cf540d2e72
  | 2026, "6590" => some 893634
  -- Tax Year: 2026 Levy Code: 6634 Total Levy Rate: $10.38086 Total Senior Rate: $5.80369
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0098010030
  -- SHA256 8cd5e462b48e8a349b7a320652270d25cf0a8b3adffe92d19adc366d2b6bb740
  | 2026, "6634" => some 1038086
  -- Tax Year: 2026 Levy Code: 6980 Total Levy Rate: $8.71352 Total Senior Rate: $4.10911
  -- https://blue.kingcounty.com/Assessor/eRealProperty/LevyDistrByYear.aspx?ParcelNbr=0123069001
  -- SHA256 3d44bbccc4eb2fe52c526be0e42497662cee6251de5a88e75241b3c992751c6a
  | 2026, "6980" => some 871352
  | _, _ => none

def facts (g : CanonGlobal) (i : Nat) : Json :=
  (TaxKernel.K.«assets».arr g.raw).getD i Json.null

def applicableRate (g : CanonGlobal) (a : Asset) (i : Nat) : Option Int :=
  let j := facts g i
  if UsGlobal.UsPlace.ofText a.region == UsGlobal.UsPlace.«WA-KING» && a.kind.isRealEstate && a.assessed >= 0 &&
      TaxKernel.K.«usKingTaxStatus».str j == "T" &&
      TaxKernel.K.«usKingReceivableType».str j == "R" then
    levyRate g.year (TaxKernel.K.«usKingLevyCode».str j)
  else none

def property : Family :=
  { name := "4100 King County annual real property tax", covers := [.propertyRecurrent],
    run := fun _ g _ => g.assets.zipIdx.flatMap fun (a,i) =>
      match applicableRate g a i with
      | none => []
      | some rate => [charge .propertyRecurrent "King County real property tax"
          (pos a.assessed) id (fun base => divR .down (base * rate) 100000000)
          (event := s!"asset {i+1}") (level := .local)
          (statute := s!"RCW 84.52.010(1)-(3), 84.56.010; WAC 458-19-005(2)(n); King County Assessor {g.year} levy code {TaxKernel.K.«usKingLevyCode».str (facts g i)}; ordinary certified taxable assessed value supplied; separate special assessments excluded")] }

def families : List Family := [property]

/-- Remove explicitly covered King assets only from the existing LA property
family. Keep raw and parsed assets aligned for its existing state wrappers. -/
def wrapLa (fs : List Family) : List Family := fs.map fun f =>
  if f.id != some UsGlobal.FamilyIds.laProperty then f else
  { f with run := fun args g pit =>
      let keep := g.assets.zipIdx.filter fun (a,i) => (applicableRate g a i).isNone
      if keep.length == g.assets.length then f.run args g pit
      else
        let js := keep.map fun (_,i) => facts g i
        let g' : CanonGlobal := { g with
          assets := keep.map (·.1)
          raw := g.raw.setObjVal! TaxKernel.K.«assets».name (Json.arr js.toArray) }
        f.run args g' pit }

end UsGlobal.KingProperty

-- Annual gross levy; current Treasury receivables can include later account adjustments.
