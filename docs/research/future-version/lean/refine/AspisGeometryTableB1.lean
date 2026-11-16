import AspisGeometryTableB0

namespace AspisRefine
open AspisCircleGroupOrder AspisV8R15.ExactTowerBase

open Aeneas Aeneas.Std AspisX1 AspisV5FriBitReverse

def geometryBBlock1 : List (U32 × U32) := [
  (438833264#u32,1327019128#u32),
  (1247546638#u32,2100838754#u32),
  (287625694#u32,714961257#u32),
  (155805646#u32,741953977#u32),
  (694768587#u32,1335510377#u32),
  (414447487#u32,1660191568#u32),
  (1684659278#u32,1370520300#u32),
  (467042048#u32,2131513571#u32),
  (1384581133#u32,347627210#u32),
  (1780251437#u32,1948453877#u32),
  (1421431969#u32,974095169#u32),
  (961627178#u32,109177970#u32),
  (1971845238#u32,153904061#u32),
  (1188557366#u32,413281552#u32),
  (1923810989#u32,1272366406#u32),
  (2063888815#u32,129056561#u32),
  (1635360495#u32,1075839836#u32),
  (330063644#u32,208626297#u32),
  (116111969#u32,557501350#u32),
  (1516934575#u32,1368952111#u32),
  (2128165408#u32,1866558246#u32),
  (1794178592#u32,2103779454#u32),
  (720638041#u32,1133563860#u32),
  (1149377722#u32,1799983014#u32),
  (1004021208#u32,1870425365#u32),
  (706427304#u32,2023867009#u32),
  (991418403#u32,1480232698#u32),
  (1912203537#u32,1288850576#u32),
  (1461783988#u32,258760706#u32),
  (1321308009#u32,1742025967#u32),
  (913493534#u32,2126309379#u32),
  (1963867290#u32,360941673#u32),
  (377761958#u32,572545120#u32),
  (1665396419#u32,574316292#u32),
  (373302001#u32,1507699234#u32),
  (801595255#u32,1469213224#u32),
  (2051626085#u32,490550043#u32),
  (996029127#u32,950036227#u32),
  (1288641239#u32,397886040#u32),
  (1264385016#u32,642191549#u32),
  (324121113#u32,147452506#u32),
  (1953213394#u32,1643851743#u32),
  (1002266725#u32,1988311862#u32),
  (991463235#u32,37546859#u32),
  (1174950059#u32,1819822737#u32),
  (2040633711#u32,425180892#u32),
  (213923363#u32,1047884791#u32),
  (328526853#u32,975070234#u32),
  (1825664712#u32,501661179#u32),
  (656109024#u32,1300585869#u32),
  (1145588529#u32,205357607#u32),
  (2020371461#u32,1932572291#u32),
  (1466126871#u32,410615561#u32),
  (1161400406#u32,1079422807#u32),
  (1209061891#u32,111843040#u32),
  (952468088#u32,412399546#u32),
  (640220223#u32,1154724018#u32),
  (471738157#u32,668712505#u32),
  (1791257284#u32,457765379#u32),
  (317467001#u32,1766420009#u32),
  (1581002989#u32,970103636#u32),
  (632980202#u32,1582071541#u32),
  (88625828#u32,522726826#u32),
  (914753278#u32,1399904526#u32)]

theorem geometry_B_64 : circleCM (g ^ (16384 : Int)) = (⟨438833264,1327019128⟩ : CM31Exact) := by
  change circleCM (g ^ ((0 : Int) + 16384)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_0 geometry_power_14
  decide

theorem geometry_B_65 : circleCM (g ^ (1064960 : Int)) = (⟨1247546638,2100838754⟩ : CM31Exact) := by
  change circleCM (g ^ ((16384 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_64 geometry_power_20
  decide

theorem geometry_B_66 : circleCM (g ^ (540672 : Int)) = (⟨287625694,714961257⟩ : CM31Exact) := by
  change circleCM (g ^ ((16384 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_64 geometry_power_19
  decide

theorem geometry_B_67 : circleCM (g ^ (1589248 : Int)) = (⟨155805646,741953977⟩ : CM31Exact) := by
  change circleCM (g ^ ((540672 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_66 geometry_power_20
  decide

theorem geometry_B_68 : circleCM (g ^ (278528 : Int)) = (⟨694768587,1335510377⟩ : CM31Exact) := by
  change circleCM (g ^ ((16384 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_64 geometry_power_18
  decide

theorem geometry_B_69 : circleCM (g ^ (1327104 : Int)) = (⟨414447487,1660191568⟩ : CM31Exact) := by
  change circleCM (g ^ ((278528 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_68 geometry_power_20
  decide

theorem geometry_B_70 : circleCM (g ^ (802816 : Int)) = (⟨1684659278,1370520300⟩ : CM31Exact) := by
  change circleCM (g ^ ((278528 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_68 geometry_power_19
  decide

theorem geometry_B_71 : circleCM (g ^ (1851392 : Int)) = (⟨467042048,2131513571⟩ : CM31Exact) := by
  change circleCM (g ^ ((802816 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_70 geometry_power_20
  decide

theorem geometry_B_72 : circleCM (g ^ (147456 : Int)) = (⟨1384581133,347627210⟩ : CM31Exact) := by
  change circleCM (g ^ ((16384 : Int) + 131072)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_64 geometry_power_17
  decide

theorem geometry_B_73 : circleCM (g ^ (1196032 : Int)) = (⟨1780251437,1948453877⟩ : CM31Exact) := by
  change circleCM (g ^ ((147456 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_72 geometry_power_20
  decide

theorem geometry_B_74 : circleCM (g ^ (671744 : Int)) = (⟨1421431969,974095169⟩ : CM31Exact) := by
  change circleCM (g ^ ((147456 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_72 geometry_power_19
  decide

theorem geometry_B_75 : circleCM (g ^ (1720320 : Int)) = (⟨961627178,109177970⟩ : CM31Exact) := by
  change circleCM (g ^ ((671744 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_74 geometry_power_20
  decide

theorem geometry_B_76 : circleCM (g ^ (409600 : Int)) = (⟨1971845238,153904061⟩ : CM31Exact) := by
  change circleCM (g ^ ((147456 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_72 geometry_power_18
  decide

theorem geometry_B_77 : circleCM (g ^ (1458176 : Int)) = (⟨1188557366,413281552⟩ : CM31Exact) := by
  change circleCM (g ^ ((409600 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_76 geometry_power_20
  decide

theorem geometry_B_78 : circleCM (g ^ (933888 : Int)) = (⟨1923810989,1272366406⟩ : CM31Exact) := by
  change circleCM (g ^ ((409600 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_76 geometry_power_19
  decide

theorem geometry_B_79 : circleCM (g ^ (1982464 : Int)) = (⟨2063888815,129056561⟩ : CM31Exact) := by
  change circleCM (g ^ ((933888 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_78 geometry_power_20
  decide

theorem geometry_B_80 : circleCM (g ^ (81920 : Int)) = (⟨1635360495,1075839836⟩ : CM31Exact) := by
  change circleCM (g ^ ((16384 : Int) + 65536)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_64 geometry_power_16
  decide

theorem geometry_B_81 : circleCM (g ^ (1130496 : Int)) = (⟨330063644,208626297⟩ : CM31Exact) := by
  change circleCM (g ^ ((81920 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_80 geometry_power_20
  decide

theorem geometry_B_82 : circleCM (g ^ (606208 : Int)) = (⟨116111969,557501350⟩ : CM31Exact) := by
  change circleCM (g ^ ((81920 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_80 geometry_power_19
  decide

theorem geometry_B_83 : circleCM (g ^ (1654784 : Int)) = (⟨1516934575,1368952111⟩ : CM31Exact) := by
  change circleCM (g ^ ((606208 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_82 geometry_power_20
  decide

theorem geometry_B_84 : circleCM (g ^ (344064 : Int)) = (⟨2128165408,1866558246⟩ : CM31Exact) := by
  change circleCM (g ^ ((81920 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_80 geometry_power_18
  decide

theorem geometry_B_85 : circleCM (g ^ (1392640 : Int)) = (⟨1794178592,2103779454⟩ : CM31Exact) := by
  change circleCM (g ^ ((344064 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_84 geometry_power_20
  decide

theorem geometry_B_86 : circleCM (g ^ (868352 : Int)) = (⟨720638041,1133563860⟩ : CM31Exact) := by
  change circleCM (g ^ ((344064 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_84 geometry_power_19
  decide

theorem geometry_B_87 : circleCM (g ^ (1916928 : Int)) = (⟨1149377722,1799983014⟩ : CM31Exact) := by
  change circleCM (g ^ ((868352 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_86 geometry_power_20
  decide

theorem geometry_B_88 : circleCM (g ^ (212992 : Int)) = (⟨1004021208,1870425365⟩ : CM31Exact) := by
  change circleCM (g ^ ((81920 : Int) + 131072)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_80 geometry_power_17
  decide

theorem geometry_B_89 : circleCM (g ^ (1261568 : Int)) = (⟨706427304,2023867009⟩ : CM31Exact) := by
  change circleCM (g ^ ((212992 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_88 geometry_power_20
  decide

theorem geometry_B_90 : circleCM (g ^ (737280 : Int)) = (⟨991418403,1480232698⟩ : CM31Exact) := by
  change circleCM (g ^ ((212992 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_88 geometry_power_19
  decide

theorem geometry_B_91 : circleCM (g ^ (1785856 : Int)) = (⟨1912203537,1288850576⟩ : CM31Exact) := by
  change circleCM (g ^ ((737280 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_90 geometry_power_20
  decide

theorem geometry_B_92 : circleCM (g ^ (475136 : Int)) = (⟨1461783988,258760706⟩ : CM31Exact) := by
  change circleCM (g ^ ((212992 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_88 geometry_power_18
  decide

theorem geometry_B_93 : circleCM (g ^ (1523712 : Int)) = (⟨1321308009,1742025967⟩ : CM31Exact) := by
  change circleCM (g ^ ((475136 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_92 geometry_power_20
  decide

theorem geometry_B_94 : circleCM (g ^ (999424 : Int)) = (⟨913493534,2126309379⟩ : CM31Exact) := by
  change circleCM (g ^ ((475136 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_92 geometry_power_19
  decide

theorem geometry_B_95 : circleCM (g ^ (2048000 : Int)) = (⟨1963867290,360941673⟩ : CM31Exact) := by
  change circleCM (g ^ ((999424 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_94 geometry_power_20
  decide

theorem geometry_B_96 : circleCM (g ^ (49152 : Int)) = (⟨377761958,572545120⟩ : CM31Exact) := by
  change circleCM (g ^ ((16384 : Int) + 32768)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_64 geometry_power_15
  decide

theorem geometry_B_97 : circleCM (g ^ (1097728 : Int)) = (⟨1665396419,574316292⟩ : CM31Exact) := by
  change circleCM (g ^ ((49152 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_96 geometry_power_20
  decide

theorem geometry_B_98 : circleCM (g ^ (573440 : Int)) = (⟨373302001,1507699234⟩ : CM31Exact) := by
  change circleCM (g ^ ((49152 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_96 geometry_power_19
  decide

theorem geometry_B_99 : circleCM (g ^ (1622016 : Int)) = (⟨801595255,1469213224⟩ : CM31Exact) := by
  change circleCM (g ^ ((573440 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_98 geometry_power_20
  decide

theorem geometry_B_100 : circleCM (g ^ (311296 : Int)) = (⟨2051626085,490550043⟩ : CM31Exact) := by
  change circleCM (g ^ ((49152 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_96 geometry_power_18
  decide

theorem geometry_B_101 : circleCM (g ^ (1359872 : Int)) = (⟨996029127,950036227⟩ : CM31Exact) := by
  change circleCM (g ^ ((311296 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_100 geometry_power_20
  decide

theorem geometry_B_102 : circleCM (g ^ (835584 : Int)) = (⟨1288641239,397886040⟩ : CM31Exact) := by
  change circleCM (g ^ ((311296 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_100 geometry_power_19
  decide

theorem geometry_B_103 : circleCM (g ^ (1884160 : Int)) = (⟨1264385016,642191549⟩ : CM31Exact) := by
  change circleCM (g ^ ((835584 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_102 geometry_power_20
  decide

theorem geometry_B_104 : circleCM (g ^ (180224 : Int)) = (⟨324121113,147452506⟩ : CM31Exact) := by
  change circleCM (g ^ ((49152 : Int) + 131072)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_96 geometry_power_17
  decide

theorem geometry_B_105 : circleCM (g ^ (1228800 : Int)) = (⟨1953213394,1643851743⟩ : CM31Exact) := by
  change circleCM (g ^ ((180224 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_104 geometry_power_20
  decide

theorem geometry_B_106 : circleCM (g ^ (704512 : Int)) = (⟨1002266725,1988311862⟩ : CM31Exact) := by
  change circleCM (g ^ ((180224 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_104 geometry_power_19
  decide

theorem geometry_B_107 : circleCM (g ^ (1753088 : Int)) = (⟨991463235,37546859⟩ : CM31Exact) := by
  change circleCM (g ^ ((704512 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_106 geometry_power_20
  decide

theorem geometry_B_108 : circleCM (g ^ (442368 : Int)) = (⟨1174950059,1819822737⟩ : CM31Exact) := by
  change circleCM (g ^ ((180224 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_104 geometry_power_18
  decide

theorem geometry_B_109 : circleCM (g ^ (1490944 : Int)) = (⟨2040633711,425180892⟩ : CM31Exact) := by
  change circleCM (g ^ ((442368 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_108 geometry_power_20
  decide

theorem geometry_B_110 : circleCM (g ^ (966656 : Int)) = (⟨213923363,1047884791⟩ : CM31Exact) := by
  change circleCM (g ^ ((442368 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_108 geometry_power_19
  decide

theorem geometry_B_111 : circleCM (g ^ (2015232 : Int)) = (⟨328526853,975070234⟩ : CM31Exact) := by
  change circleCM (g ^ ((966656 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_110 geometry_power_20
  decide

theorem geometry_B_112 : circleCM (g ^ (114688 : Int)) = (⟨1825664712,501661179⟩ : CM31Exact) := by
  change circleCM (g ^ ((49152 : Int) + 65536)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_96 geometry_power_16
  decide

theorem geometry_B_113 : circleCM (g ^ (1163264 : Int)) = (⟨656109024,1300585869⟩ : CM31Exact) := by
  change circleCM (g ^ ((114688 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_112 geometry_power_20
  decide

theorem geometry_B_114 : circleCM (g ^ (638976 : Int)) = (⟨1145588529,205357607⟩ : CM31Exact) := by
  change circleCM (g ^ ((114688 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_112 geometry_power_19
  decide

theorem geometry_B_115 : circleCM (g ^ (1687552 : Int)) = (⟨2020371461,1932572291⟩ : CM31Exact) := by
  change circleCM (g ^ ((638976 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_114 geometry_power_20
  decide

theorem geometry_B_116 : circleCM (g ^ (376832 : Int)) = (⟨1466126871,410615561⟩ : CM31Exact) := by
  change circleCM (g ^ ((114688 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_112 geometry_power_18
  decide

theorem geometry_B_117 : circleCM (g ^ (1425408 : Int)) = (⟨1161400406,1079422807⟩ : CM31Exact) := by
  change circleCM (g ^ ((376832 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_116 geometry_power_20
  decide

theorem geometry_B_118 : circleCM (g ^ (901120 : Int)) = (⟨1209061891,111843040⟩ : CM31Exact) := by
  change circleCM (g ^ ((376832 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_116 geometry_power_19
  decide

theorem geometry_B_119 : circleCM (g ^ (1949696 : Int)) = (⟨952468088,412399546⟩ : CM31Exact) := by
  change circleCM (g ^ ((901120 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_118 geometry_power_20
  decide

theorem geometry_B_120 : circleCM (g ^ (245760 : Int)) = (⟨640220223,1154724018⟩ : CM31Exact) := by
  change circleCM (g ^ ((114688 : Int) + 131072)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_112 geometry_power_17
  decide

theorem geometry_B_121 : circleCM (g ^ (1294336 : Int)) = (⟨471738157,668712505⟩ : CM31Exact) := by
  change circleCM (g ^ ((245760 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_120 geometry_power_20
  decide

theorem geometry_B_122 : circleCM (g ^ (770048 : Int)) = (⟨1791257284,457765379⟩ : CM31Exact) := by
  change circleCM (g ^ ((245760 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_120 geometry_power_19
  decide

theorem geometry_B_123 : circleCM (g ^ (1818624 : Int)) = (⟨317467001,1766420009⟩ : CM31Exact) := by
  change circleCM (g ^ ((770048 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_122 geometry_power_20
  decide

theorem geometry_B_124 : circleCM (g ^ (507904 : Int)) = (⟨1581002989,970103636⟩ : CM31Exact) := by
  change circleCM (g ^ ((245760 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_120 geometry_power_18
  decide

theorem geometry_B_125 : circleCM (g ^ (1556480 : Int)) = (⟨632980202,1582071541⟩ : CM31Exact) := by
  change circleCM (g ^ ((507904 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_124 geometry_power_20
  decide

theorem geometry_B_126 : circleCM (g ^ (1032192 : Int)) = (⟨88625828,522726826⟩ : CM31Exact) := by
  change circleCM (g ^ ((507904 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_124 geometry_power_19
  decide

theorem geometry_B_127 : circleCM (g ^ (2080768 : Int)) = (⟨914753278,1399904526⟩ : CM31Exact) := by
  change circleCM (g ^ ((1032192 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_126 geometry_power_20
  decide

theorem geometryBBlock1_certificate (j : Fin 64) :
    CanonCM31 (geometryRawCM (geometryBBlock1[j.val]' (by change j.val < 64; exact j.isLt))) ∧
    absCM31 (geometryRawCM (geometryBBlock1[j.val]' (by change j.val < 64; exact j.isLt))) =
      circleCM (g ^ (0 + 4096 * (reverseBits 9 (64 + j.val) : Int))) := by
  rcases j with ⟨j,hj⟩
  interval_cases j
  all_goals simp only [geometryBBlock1, List.getElem_cons_zero, List.getElem_cons_succ]
  · constructor
    · change 438833264 < 2147483647 ∧ 1327019128 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 0) : Int)) = 16384 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_64.symm
  · constructor
    · change 1247546638 < 2147483647 ∧ 2100838754 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 1) : Int)) = 1064960 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_65.symm
  · constructor
    · change 287625694 < 2147483647 ∧ 714961257 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 2) : Int)) = 540672 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_66.symm
  · constructor
    · change 155805646 < 2147483647 ∧ 741953977 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 3) : Int)) = 1589248 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_67.symm
  · constructor
    · change 694768587 < 2147483647 ∧ 1335510377 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 4) : Int)) = 278528 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_68.symm
  · constructor
    · change 414447487 < 2147483647 ∧ 1660191568 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 5) : Int)) = 1327104 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_69.symm
  · constructor
    · change 1684659278 < 2147483647 ∧ 1370520300 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 6) : Int)) = 802816 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_70.symm
  · constructor
    · change 467042048 < 2147483647 ∧ 2131513571 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 7) : Int)) = 1851392 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_71.symm
  · constructor
    · change 1384581133 < 2147483647 ∧ 347627210 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 8) : Int)) = 147456 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_72.symm
  · constructor
    · change 1780251437 < 2147483647 ∧ 1948453877 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 9) : Int)) = 1196032 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_73.symm
  · constructor
    · change 1421431969 < 2147483647 ∧ 974095169 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 10) : Int)) = 671744 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_74.symm
  · constructor
    · change 961627178 < 2147483647 ∧ 109177970 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 11) : Int)) = 1720320 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_75.symm
  · constructor
    · change 1971845238 < 2147483647 ∧ 153904061 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 12) : Int)) = 409600 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_76.symm
  · constructor
    · change 1188557366 < 2147483647 ∧ 413281552 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 13) : Int)) = 1458176 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_77.symm
  · constructor
    · change 1923810989 < 2147483647 ∧ 1272366406 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 14) : Int)) = 933888 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_78.symm
  · constructor
    · change 2063888815 < 2147483647 ∧ 129056561 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 15) : Int)) = 1982464 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_79.symm
  · constructor
    · change 1635360495 < 2147483647 ∧ 1075839836 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 16) : Int)) = 81920 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_80.symm
  · constructor
    · change 330063644 < 2147483647 ∧ 208626297 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 17) : Int)) = 1130496 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_81.symm
  · constructor
    · change 116111969 < 2147483647 ∧ 557501350 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 18) : Int)) = 606208 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_82.symm
  · constructor
    · change 1516934575 < 2147483647 ∧ 1368952111 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 19) : Int)) = 1654784 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_83.symm
  · constructor
    · change 2128165408 < 2147483647 ∧ 1866558246 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 20) : Int)) = 344064 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_84.symm
  · constructor
    · change 1794178592 < 2147483647 ∧ 2103779454 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 21) : Int)) = 1392640 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_85.symm
  · constructor
    · change 720638041 < 2147483647 ∧ 1133563860 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 22) : Int)) = 868352 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_86.symm
  · constructor
    · change 1149377722 < 2147483647 ∧ 1799983014 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 23) : Int)) = 1916928 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_87.symm
  · constructor
    · change 1004021208 < 2147483647 ∧ 1870425365 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 24) : Int)) = 212992 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_88.symm
  · constructor
    · change 706427304 < 2147483647 ∧ 2023867009 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 25) : Int)) = 1261568 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_89.symm
  · constructor
    · change 991418403 < 2147483647 ∧ 1480232698 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 26) : Int)) = 737280 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_90.symm
  · constructor
    · change 1912203537 < 2147483647 ∧ 1288850576 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 27) : Int)) = 1785856 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_91.symm
  · constructor
    · change 1461783988 < 2147483647 ∧ 258760706 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 28) : Int)) = 475136 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_92.symm
  · constructor
    · change 1321308009 < 2147483647 ∧ 1742025967 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 29) : Int)) = 1523712 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_93.symm
  · constructor
    · change 913493534 < 2147483647 ∧ 2126309379 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 30) : Int)) = 999424 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_94.symm
  · constructor
    · change 1963867290 < 2147483647 ∧ 360941673 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 31) : Int)) = 2048000 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_95.symm
  · constructor
    · change 377761958 < 2147483647 ∧ 572545120 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 32) : Int)) = 49152 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_96.symm
  · constructor
    · change 1665396419 < 2147483647 ∧ 574316292 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 33) : Int)) = 1097728 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_97.symm
  · constructor
    · change 373302001 < 2147483647 ∧ 1507699234 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 34) : Int)) = 573440 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_98.symm
  · constructor
    · change 801595255 < 2147483647 ∧ 1469213224 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 35) : Int)) = 1622016 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_99.symm
  · constructor
    · change 2051626085 < 2147483647 ∧ 490550043 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 36) : Int)) = 311296 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_100.symm
  · constructor
    · change 996029127 < 2147483647 ∧ 950036227 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 37) : Int)) = 1359872 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_101.symm
  · constructor
    · change 1288641239 < 2147483647 ∧ 397886040 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 38) : Int)) = 835584 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_102.symm
  · constructor
    · change 1264385016 < 2147483647 ∧ 642191549 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 39) : Int)) = 1884160 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_103.symm
  · constructor
    · change 324121113 < 2147483647 ∧ 147452506 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 40) : Int)) = 180224 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_104.symm
  · constructor
    · change 1953213394 < 2147483647 ∧ 1643851743 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 41) : Int)) = 1228800 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_105.symm
  · constructor
    · change 1002266725 < 2147483647 ∧ 1988311862 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 42) : Int)) = 704512 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_106.symm
  · constructor
    · change 991463235 < 2147483647 ∧ 37546859 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 43) : Int)) = 1753088 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_107.symm
  · constructor
    · change 1174950059 < 2147483647 ∧ 1819822737 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 44) : Int)) = 442368 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_108.symm
  · constructor
    · change 2040633711 < 2147483647 ∧ 425180892 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 45) : Int)) = 1490944 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_109.symm
  · constructor
    · change 213923363 < 2147483647 ∧ 1047884791 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 46) : Int)) = 966656 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_110.symm
  · constructor
    · change 328526853 < 2147483647 ∧ 975070234 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 47) : Int)) = 2015232 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_111.symm
  · constructor
    · change 1825664712 < 2147483647 ∧ 501661179 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 48) : Int)) = 114688 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_112.symm
  · constructor
    · change 656109024 < 2147483647 ∧ 1300585869 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 49) : Int)) = 1163264 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_113.symm
  · constructor
    · change 1145588529 < 2147483647 ∧ 205357607 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 50) : Int)) = 638976 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_114.symm
  · constructor
    · change 2020371461 < 2147483647 ∧ 1932572291 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 51) : Int)) = 1687552 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_115.symm
  · constructor
    · change 1466126871 < 2147483647 ∧ 410615561 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 52) : Int)) = 376832 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_116.symm
  · constructor
    · change 1161400406 < 2147483647 ∧ 1079422807 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 53) : Int)) = 1425408 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_117.symm
  · constructor
    · change 1209061891 < 2147483647 ∧ 111843040 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 54) : Int)) = 901120 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_118.symm
  · constructor
    · change 952468088 < 2147483647 ∧ 412399546 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 55) : Int)) = 1949696 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_119.symm
  · constructor
    · change 640220223 < 2147483647 ∧ 1154724018 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 56) : Int)) = 245760 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_120.symm
  · constructor
    · change 471738157 < 2147483647 ∧ 668712505 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 57) : Int)) = 1294336 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_121.symm
  · constructor
    · change 1791257284 < 2147483647 ∧ 457765379 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 58) : Int)) = 770048 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_122.symm
  · constructor
    · change 317467001 < 2147483647 ∧ 1766420009 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 59) : Int)) = 1818624 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_123.symm
  · constructor
    · change 1581002989 < 2147483647 ∧ 970103636 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 60) : Int)) = 507904 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_124.symm
  · constructor
    · change 632980202 < 2147483647 ∧ 1582071541 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 61) : Int)) = 1556480 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_125.symm
  · constructor
    · change 88625828 < 2147483647 ∧ 522726826 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 62) : Int)) = 1032192 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_126.symm
  · constructor
    · change 914753278 < 2147483647 ∧ 1399904526 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (64 + 63) : Int)) = 2080768 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_127.symm

#print axioms geometry_B_64
#print axioms geometry_B_65
#print axioms geometry_B_66
#print axioms geometry_B_67
#print axioms geometry_B_68
#print axioms geometry_B_69
#print axioms geometry_B_70
#print axioms geometry_B_71
#print axioms geometry_B_72
#print axioms geometry_B_73
#print axioms geometry_B_74
#print axioms geometry_B_75
#print axioms geometry_B_76
#print axioms geometry_B_77
#print axioms geometry_B_78
#print axioms geometry_B_79
#print axioms geometry_B_80
#print axioms geometry_B_81
#print axioms geometry_B_82
#print axioms geometry_B_83
#print axioms geometry_B_84
#print axioms geometry_B_85
#print axioms geometry_B_86
#print axioms geometry_B_87
#print axioms geometry_B_88
#print axioms geometry_B_89
#print axioms geometry_B_90
#print axioms geometry_B_91
#print axioms geometry_B_92
#print axioms geometry_B_93
#print axioms geometry_B_94
#print axioms geometry_B_95
#print axioms geometry_B_96
#print axioms geometry_B_97
#print axioms geometry_B_98
#print axioms geometry_B_99
#print axioms geometry_B_100
#print axioms geometry_B_101
#print axioms geometry_B_102
#print axioms geometry_B_103
#print axioms geometry_B_104
#print axioms geometry_B_105
#print axioms geometry_B_106
#print axioms geometry_B_107
#print axioms geometry_B_108
#print axioms geometry_B_109
#print axioms geometry_B_110
#print axioms geometry_B_111
#print axioms geometry_B_112
#print axioms geometry_B_113
#print axioms geometry_B_114
#print axioms geometry_B_115
#print axioms geometry_B_116
#print axioms geometry_B_117
#print axioms geometry_B_118
#print axioms geometry_B_119
#print axioms geometry_B_120
#print axioms geometry_B_121
#print axioms geometry_B_122
#print axioms geometry_B_123
#print axioms geometry_B_124
#print axioms geometry_B_125
#print axioms geometry_B_126
#print axioms geometry_B_127
#print axioms geometryBBlock1_certificate
end AspisRefine
