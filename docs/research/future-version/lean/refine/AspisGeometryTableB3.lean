import AspisGeometryTableB2

namespace AspisRefine
open AspisCircleGroupOrder AspisV8R15.ExactTowerBase

open Aeneas Aeneas.Std AspisX1 AspisV5FriBitReverse

def geometryBBlock3 : List (U32 × U32) := [
  (503318431#u32,730224775#u32),
  (1571876055#u32,1388714234#u32),
  (1320977789#u32,1557620475#u32),
  (118365627#u32,1759509849#u32),
  (795729789#u32,119644040#u32),
  (1386331726#u32,809207732#u32),
  (753978456#u32,488132937#u32),
  (662367932#u32,209372338#u32),
  (940196297#u32,1361581394#u32),
  (550623242#u32,753832155#u32),
  (6376089#u32,129509954#u32),
  (446322859#u32,1580452721#u32),
  (1755458239#u32,1807540371#u32),
  (2142868905#u32,574364801#u32),
  (1596830861#u32,2049034655#u32),
  (1180209648#u32,441139635#u32),
  (338018326#u32,944583937#u32),
  (1306248760#u32,633800785#u32),
  (2075561284#u32,1405804402#u32),
  (581907879#u32,73327176#u32),
  (2049933380#u32,1834113202#u32),
  (1783858788#u32,875557115#u32),
  (1718311009#u32,1065402188#u32),
  (1306014716#u32,1275597287#u32),
  (1212070390#u32,338345678#u32),
  (1460417120#u32,797602420#u32),
  (1852933947#u32,203671172#u32),
  (1545193553#u32,364584318#u32),
  (1776630073#u32,603111274#u32),
  (1049445738#u32,292144592#u32),
  (954301220#u32,1901175687#u32),
  (923367882#u32,1744922936#u32),
  (347749121#u32,1576860820#u32),
  (1986804722#u32,1373191730#u32),
  (1616101075#u32,811514491#u32),
  (147800194#u32,1069151092#u32),
  (1565145988#u32,1765289675#u32),
  (365445058#u32,1099441367#u32),
  (920245660#u32,938576836#u32),
  (204640856#u32,2040419027#u32),
  (1213375404#u32,771547637#u32),
  (2064624001#u32,245417806#u32),
  (494233883#u32,1403803427#u32),
  (1661270250#u32,1697085245#u32),
  (818224288#u32,1972399941#u32),
  (513998937#u32,202899553#u32),
  (1757257503#u32,734249953#u32),
  (1601634968#u32,1790370824#u32),
  (1829052821#u32,673049321#u32),
  (1765843037#u32,2085683345#u32),
  (1213735332#u32,1357695652#u32),
  (1332929929#u32,2095879383#u32),
  (914918274#u32,1369105915#u32),
  (1478304746#u32,406667278#u32),
  (919065681#u32,1216872295#u32),
  (1932017562#u32,1757637245#u32),
  (44588143#u32,2058311453#u32),
  (888152082#u32,1321895104#u32),
  (1408222478#u32,1721187542#u32),
  (210392081#u32,157752587#u32),
  (1444319707#u32,1095294811#u32),
  (1540140142#u32,751979754#u32),
  (570004307#u32,1164891669#u32),
  (1090698404#u32,2001864991#u32)]

theorem geometry_B_192 : circleCM (g ^ (24576 : Int)) = (⟨503318431,730224775⟩ : CM31Exact) := by
  change circleCM (g ^ ((8192 : Int) + 16384)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_128 geometry_power_14
  decide

theorem geometry_B_193 : circleCM (g ^ (1073152 : Int)) = (⟨1571876055,1388714234⟩ : CM31Exact) := by
  change circleCM (g ^ ((24576 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_192 geometry_power_20
  decide

theorem geometry_B_194 : circleCM (g ^ (548864 : Int)) = (⟨1320977789,1557620475⟩ : CM31Exact) := by
  change circleCM (g ^ ((24576 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_192 geometry_power_19
  decide

theorem geometry_B_195 : circleCM (g ^ (1597440 : Int)) = (⟨118365627,1759509849⟩ : CM31Exact) := by
  change circleCM (g ^ ((548864 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_194 geometry_power_20
  decide

theorem geometry_B_196 : circleCM (g ^ (286720 : Int)) = (⟨795729789,119644040⟩ : CM31Exact) := by
  change circleCM (g ^ ((24576 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_192 geometry_power_18
  decide

theorem geometry_B_197 : circleCM (g ^ (1335296 : Int)) = (⟨1386331726,809207732⟩ : CM31Exact) := by
  change circleCM (g ^ ((286720 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_196 geometry_power_20
  decide

theorem geometry_B_198 : circleCM (g ^ (811008 : Int)) = (⟨753978456,488132937⟩ : CM31Exact) := by
  change circleCM (g ^ ((286720 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_196 geometry_power_19
  decide

theorem geometry_B_199 : circleCM (g ^ (1859584 : Int)) = (⟨662367932,209372338⟩ : CM31Exact) := by
  change circleCM (g ^ ((811008 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_198 geometry_power_20
  decide

theorem geometry_B_200 : circleCM (g ^ (155648 : Int)) = (⟨940196297,1361581394⟩ : CM31Exact) := by
  change circleCM (g ^ ((24576 : Int) + 131072)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_192 geometry_power_17
  decide

theorem geometry_B_201 : circleCM (g ^ (1204224 : Int)) = (⟨550623242,753832155⟩ : CM31Exact) := by
  change circleCM (g ^ ((155648 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_200 geometry_power_20
  decide

theorem geometry_B_202 : circleCM (g ^ (679936 : Int)) = (⟨6376089,129509954⟩ : CM31Exact) := by
  change circleCM (g ^ ((155648 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_200 geometry_power_19
  decide

theorem geometry_B_203 : circleCM (g ^ (1728512 : Int)) = (⟨446322859,1580452721⟩ : CM31Exact) := by
  change circleCM (g ^ ((679936 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_202 geometry_power_20
  decide

theorem geometry_B_204 : circleCM (g ^ (417792 : Int)) = (⟨1755458239,1807540371⟩ : CM31Exact) := by
  change circleCM (g ^ ((155648 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_200 geometry_power_18
  decide

theorem geometry_B_205 : circleCM (g ^ (1466368 : Int)) = (⟨2142868905,574364801⟩ : CM31Exact) := by
  change circleCM (g ^ ((417792 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_204 geometry_power_20
  decide

theorem geometry_B_206 : circleCM (g ^ (942080 : Int)) = (⟨1596830861,2049034655⟩ : CM31Exact) := by
  change circleCM (g ^ ((417792 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_204 geometry_power_19
  decide

theorem geometry_B_207 : circleCM (g ^ (1990656 : Int)) = (⟨1180209648,441139635⟩ : CM31Exact) := by
  change circleCM (g ^ ((942080 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_206 geometry_power_20
  decide

theorem geometry_B_208 : circleCM (g ^ (90112 : Int)) = (⟨338018326,944583937⟩ : CM31Exact) := by
  change circleCM (g ^ ((24576 : Int) + 65536)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_192 geometry_power_16
  decide

theorem geometry_B_209 : circleCM (g ^ (1138688 : Int)) = (⟨1306248760,633800785⟩ : CM31Exact) := by
  change circleCM (g ^ ((90112 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_208 geometry_power_20
  decide

theorem geometry_B_210 : circleCM (g ^ (614400 : Int)) = (⟨2075561284,1405804402⟩ : CM31Exact) := by
  change circleCM (g ^ ((90112 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_208 geometry_power_19
  decide

theorem geometry_B_211 : circleCM (g ^ (1662976 : Int)) = (⟨581907879,73327176⟩ : CM31Exact) := by
  change circleCM (g ^ ((614400 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_210 geometry_power_20
  decide

theorem geometry_B_212 : circleCM (g ^ (352256 : Int)) = (⟨2049933380,1834113202⟩ : CM31Exact) := by
  change circleCM (g ^ ((90112 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_208 geometry_power_18
  decide

theorem geometry_B_213 : circleCM (g ^ (1400832 : Int)) = (⟨1783858788,875557115⟩ : CM31Exact) := by
  change circleCM (g ^ ((352256 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_212 geometry_power_20
  decide

theorem geometry_B_214 : circleCM (g ^ (876544 : Int)) = (⟨1718311009,1065402188⟩ : CM31Exact) := by
  change circleCM (g ^ ((352256 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_212 geometry_power_19
  decide

theorem geometry_B_215 : circleCM (g ^ (1925120 : Int)) = (⟨1306014716,1275597287⟩ : CM31Exact) := by
  change circleCM (g ^ ((876544 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_214 geometry_power_20
  decide

theorem geometry_B_216 : circleCM (g ^ (221184 : Int)) = (⟨1212070390,338345678⟩ : CM31Exact) := by
  change circleCM (g ^ ((90112 : Int) + 131072)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_208 geometry_power_17
  decide

theorem geometry_B_217 : circleCM (g ^ (1269760 : Int)) = (⟨1460417120,797602420⟩ : CM31Exact) := by
  change circleCM (g ^ ((221184 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_216 geometry_power_20
  decide

theorem geometry_B_218 : circleCM (g ^ (745472 : Int)) = (⟨1852933947,203671172⟩ : CM31Exact) := by
  change circleCM (g ^ ((221184 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_216 geometry_power_19
  decide

theorem geometry_B_219 : circleCM (g ^ (1794048 : Int)) = (⟨1545193553,364584318⟩ : CM31Exact) := by
  change circleCM (g ^ ((745472 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_218 geometry_power_20
  decide

theorem geometry_B_220 : circleCM (g ^ (483328 : Int)) = (⟨1776630073,603111274⟩ : CM31Exact) := by
  change circleCM (g ^ ((221184 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_216 geometry_power_18
  decide

theorem geometry_B_221 : circleCM (g ^ (1531904 : Int)) = (⟨1049445738,292144592⟩ : CM31Exact) := by
  change circleCM (g ^ ((483328 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_220 geometry_power_20
  decide

theorem geometry_B_222 : circleCM (g ^ (1007616 : Int)) = (⟨954301220,1901175687⟩ : CM31Exact) := by
  change circleCM (g ^ ((483328 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_220 geometry_power_19
  decide

theorem geometry_B_223 : circleCM (g ^ (2056192 : Int)) = (⟨923367882,1744922936⟩ : CM31Exact) := by
  change circleCM (g ^ ((1007616 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_222 geometry_power_20
  decide

theorem geometry_B_224 : circleCM (g ^ (57344 : Int)) = (⟨347749121,1576860820⟩ : CM31Exact) := by
  change circleCM (g ^ ((24576 : Int) + 32768)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_192 geometry_power_15
  decide

theorem geometry_B_225 : circleCM (g ^ (1105920 : Int)) = (⟨1986804722,1373191730⟩ : CM31Exact) := by
  change circleCM (g ^ ((57344 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_224 geometry_power_20
  decide

theorem geometry_B_226 : circleCM (g ^ (581632 : Int)) = (⟨1616101075,811514491⟩ : CM31Exact) := by
  change circleCM (g ^ ((57344 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_224 geometry_power_19
  decide

theorem geometry_B_227 : circleCM (g ^ (1630208 : Int)) = (⟨147800194,1069151092⟩ : CM31Exact) := by
  change circleCM (g ^ ((581632 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_226 geometry_power_20
  decide

theorem geometry_B_228 : circleCM (g ^ (319488 : Int)) = (⟨1565145988,1765289675⟩ : CM31Exact) := by
  change circleCM (g ^ ((57344 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_224 geometry_power_18
  decide

theorem geometry_B_229 : circleCM (g ^ (1368064 : Int)) = (⟨365445058,1099441367⟩ : CM31Exact) := by
  change circleCM (g ^ ((319488 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_228 geometry_power_20
  decide

theorem geometry_B_230 : circleCM (g ^ (843776 : Int)) = (⟨920245660,938576836⟩ : CM31Exact) := by
  change circleCM (g ^ ((319488 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_228 geometry_power_19
  decide

theorem geometry_B_231 : circleCM (g ^ (1892352 : Int)) = (⟨204640856,2040419027⟩ : CM31Exact) := by
  change circleCM (g ^ ((843776 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_230 geometry_power_20
  decide

theorem geometry_B_232 : circleCM (g ^ (188416 : Int)) = (⟨1213375404,771547637⟩ : CM31Exact) := by
  change circleCM (g ^ ((57344 : Int) + 131072)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_224 geometry_power_17
  decide

theorem geometry_B_233 : circleCM (g ^ (1236992 : Int)) = (⟨2064624001,245417806⟩ : CM31Exact) := by
  change circleCM (g ^ ((188416 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_232 geometry_power_20
  decide

theorem geometry_B_234 : circleCM (g ^ (712704 : Int)) = (⟨494233883,1403803427⟩ : CM31Exact) := by
  change circleCM (g ^ ((188416 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_232 geometry_power_19
  decide

theorem geometry_B_235 : circleCM (g ^ (1761280 : Int)) = (⟨1661270250,1697085245⟩ : CM31Exact) := by
  change circleCM (g ^ ((712704 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_234 geometry_power_20
  decide

theorem geometry_B_236 : circleCM (g ^ (450560 : Int)) = (⟨818224288,1972399941⟩ : CM31Exact) := by
  change circleCM (g ^ ((188416 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_232 geometry_power_18
  decide

theorem geometry_B_237 : circleCM (g ^ (1499136 : Int)) = (⟨513998937,202899553⟩ : CM31Exact) := by
  change circleCM (g ^ ((450560 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_236 geometry_power_20
  decide

theorem geometry_B_238 : circleCM (g ^ (974848 : Int)) = (⟨1757257503,734249953⟩ : CM31Exact) := by
  change circleCM (g ^ ((450560 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_236 geometry_power_19
  decide

theorem geometry_B_239 : circleCM (g ^ (2023424 : Int)) = (⟨1601634968,1790370824⟩ : CM31Exact) := by
  change circleCM (g ^ ((974848 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_238 geometry_power_20
  decide

theorem geometry_B_240 : circleCM (g ^ (122880 : Int)) = (⟨1829052821,673049321⟩ : CM31Exact) := by
  change circleCM (g ^ ((57344 : Int) + 65536)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_224 geometry_power_16
  decide

theorem geometry_B_241 : circleCM (g ^ (1171456 : Int)) = (⟨1765843037,2085683345⟩ : CM31Exact) := by
  change circleCM (g ^ ((122880 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_240 geometry_power_20
  decide

theorem geometry_B_242 : circleCM (g ^ (647168 : Int)) = (⟨1213735332,1357695652⟩ : CM31Exact) := by
  change circleCM (g ^ ((122880 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_240 geometry_power_19
  decide

theorem geometry_B_243 : circleCM (g ^ (1695744 : Int)) = (⟨1332929929,2095879383⟩ : CM31Exact) := by
  change circleCM (g ^ ((647168 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_242 geometry_power_20
  decide

theorem geometry_B_244 : circleCM (g ^ (385024 : Int)) = (⟨914918274,1369105915⟩ : CM31Exact) := by
  change circleCM (g ^ ((122880 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_240 geometry_power_18
  decide

theorem geometry_B_245 : circleCM (g ^ (1433600 : Int)) = (⟨1478304746,406667278⟩ : CM31Exact) := by
  change circleCM (g ^ ((385024 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_244 geometry_power_20
  decide

theorem geometry_B_246 : circleCM (g ^ (909312 : Int)) = (⟨919065681,1216872295⟩ : CM31Exact) := by
  change circleCM (g ^ ((385024 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_244 geometry_power_19
  decide

theorem geometry_B_247 : circleCM (g ^ (1957888 : Int)) = (⟨1932017562,1757637245⟩ : CM31Exact) := by
  change circleCM (g ^ ((909312 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_246 geometry_power_20
  decide

theorem geometry_B_248 : circleCM (g ^ (253952 : Int)) = (⟨44588143,2058311453⟩ : CM31Exact) := by
  change circleCM (g ^ ((122880 : Int) + 131072)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_240 geometry_power_17
  decide

theorem geometry_B_249 : circleCM (g ^ (1302528 : Int)) = (⟨888152082,1321895104⟩ : CM31Exact) := by
  change circleCM (g ^ ((253952 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_248 geometry_power_20
  decide

theorem geometry_B_250 : circleCM (g ^ (778240 : Int)) = (⟨1408222478,1721187542⟩ : CM31Exact) := by
  change circleCM (g ^ ((253952 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_248 geometry_power_19
  decide

theorem geometry_B_251 : circleCM (g ^ (1826816 : Int)) = (⟨210392081,157752587⟩ : CM31Exact) := by
  change circleCM (g ^ ((778240 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_250 geometry_power_20
  decide

theorem geometry_B_252 : circleCM (g ^ (516096 : Int)) = (⟨1444319707,1095294811⟩ : CM31Exact) := by
  change circleCM (g ^ ((253952 : Int) + 262144)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_248 geometry_power_18
  decide

theorem geometry_B_253 : circleCM (g ^ (1564672 : Int)) = (⟨1540140142,751979754⟩ : CM31Exact) := by
  change circleCM (g ^ ((516096 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_252 geometry_power_20
  decide

theorem geometry_B_254 : circleCM (g ^ (1040384 : Int)) = (⟨570004307,1164891669⟩ : CM31Exact) := by
  change circleCM (g ^ ((516096 : Int) + 524288)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_252 geometry_power_19
  decide

theorem geometry_B_255 : circleCM (g ^ (2088960 : Int)) = (⟨1090698404,2001864991⟩ : CM31Exact) := by
  change circleCM (g ^ ((1040384 : Int) + 1048576)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_B_254 geometry_power_20
  decide

theorem geometryBBlock3_certificate (j : Fin 64) :
    CanonCM31 (geometryRawCM (geometryBBlock3[j.val]' (by change j.val < 64; exact j.isLt))) ∧
    absCM31 (geometryRawCM (geometryBBlock3[j.val]' (by change j.val < 64; exact j.isLt))) =
      circleCM (g ^ (0 + 4096 * (reverseBits 9 (192 + j.val) : Int))) := by
  rcases j with ⟨j,hj⟩
  interval_cases j
  all_goals simp only [geometryBBlock3, List.getElem_cons_zero, List.getElem_cons_succ]
  · constructor
    · change 503318431 < 2147483647 ∧ 730224775 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 0) : Int)) = 24576 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_192.symm
  · constructor
    · change 1571876055 < 2147483647 ∧ 1388714234 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 1) : Int)) = 1073152 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_193.symm
  · constructor
    · change 1320977789 < 2147483647 ∧ 1557620475 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 2) : Int)) = 548864 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_194.symm
  · constructor
    · change 118365627 < 2147483647 ∧ 1759509849 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 3) : Int)) = 1597440 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_195.symm
  · constructor
    · change 795729789 < 2147483647 ∧ 119644040 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 4) : Int)) = 286720 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_196.symm
  · constructor
    · change 1386331726 < 2147483647 ∧ 809207732 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 5) : Int)) = 1335296 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_197.symm
  · constructor
    · change 753978456 < 2147483647 ∧ 488132937 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 6) : Int)) = 811008 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_198.symm
  · constructor
    · change 662367932 < 2147483647 ∧ 209372338 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 7) : Int)) = 1859584 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_199.symm
  · constructor
    · change 940196297 < 2147483647 ∧ 1361581394 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 8) : Int)) = 155648 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_200.symm
  · constructor
    · change 550623242 < 2147483647 ∧ 753832155 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 9) : Int)) = 1204224 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_201.symm
  · constructor
    · change 6376089 < 2147483647 ∧ 129509954 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 10) : Int)) = 679936 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_202.symm
  · constructor
    · change 446322859 < 2147483647 ∧ 1580452721 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 11) : Int)) = 1728512 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_203.symm
  · constructor
    · change 1755458239 < 2147483647 ∧ 1807540371 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 12) : Int)) = 417792 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_204.symm
  · constructor
    · change 2142868905 < 2147483647 ∧ 574364801 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 13) : Int)) = 1466368 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_205.symm
  · constructor
    · change 1596830861 < 2147483647 ∧ 2049034655 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 14) : Int)) = 942080 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_206.symm
  · constructor
    · change 1180209648 < 2147483647 ∧ 441139635 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 15) : Int)) = 1990656 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_207.symm
  · constructor
    · change 338018326 < 2147483647 ∧ 944583937 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 16) : Int)) = 90112 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_208.symm
  · constructor
    · change 1306248760 < 2147483647 ∧ 633800785 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 17) : Int)) = 1138688 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_209.symm
  · constructor
    · change 2075561284 < 2147483647 ∧ 1405804402 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 18) : Int)) = 614400 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_210.symm
  · constructor
    · change 581907879 < 2147483647 ∧ 73327176 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 19) : Int)) = 1662976 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_211.symm
  · constructor
    · change 2049933380 < 2147483647 ∧ 1834113202 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 20) : Int)) = 352256 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_212.symm
  · constructor
    · change 1783858788 < 2147483647 ∧ 875557115 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 21) : Int)) = 1400832 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_213.symm
  · constructor
    · change 1718311009 < 2147483647 ∧ 1065402188 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 22) : Int)) = 876544 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_214.symm
  · constructor
    · change 1306014716 < 2147483647 ∧ 1275597287 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 23) : Int)) = 1925120 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_215.symm
  · constructor
    · change 1212070390 < 2147483647 ∧ 338345678 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 24) : Int)) = 221184 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_216.symm
  · constructor
    · change 1460417120 < 2147483647 ∧ 797602420 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 25) : Int)) = 1269760 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_217.symm
  · constructor
    · change 1852933947 < 2147483647 ∧ 203671172 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 26) : Int)) = 745472 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_218.symm
  · constructor
    · change 1545193553 < 2147483647 ∧ 364584318 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 27) : Int)) = 1794048 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_219.symm
  · constructor
    · change 1776630073 < 2147483647 ∧ 603111274 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 28) : Int)) = 483328 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_220.symm
  · constructor
    · change 1049445738 < 2147483647 ∧ 292144592 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 29) : Int)) = 1531904 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_221.symm
  · constructor
    · change 954301220 < 2147483647 ∧ 1901175687 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 30) : Int)) = 1007616 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_222.symm
  · constructor
    · change 923367882 < 2147483647 ∧ 1744922936 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 31) : Int)) = 2056192 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_223.symm
  · constructor
    · change 347749121 < 2147483647 ∧ 1576860820 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 32) : Int)) = 57344 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_224.symm
  · constructor
    · change 1986804722 < 2147483647 ∧ 1373191730 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 33) : Int)) = 1105920 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_225.symm
  · constructor
    · change 1616101075 < 2147483647 ∧ 811514491 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 34) : Int)) = 581632 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_226.symm
  · constructor
    · change 147800194 < 2147483647 ∧ 1069151092 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 35) : Int)) = 1630208 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_227.symm
  · constructor
    · change 1565145988 < 2147483647 ∧ 1765289675 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 36) : Int)) = 319488 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_228.symm
  · constructor
    · change 365445058 < 2147483647 ∧ 1099441367 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 37) : Int)) = 1368064 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_229.symm
  · constructor
    · change 920245660 < 2147483647 ∧ 938576836 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 38) : Int)) = 843776 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_230.symm
  · constructor
    · change 204640856 < 2147483647 ∧ 2040419027 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 39) : Int)) = 1892352 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_231.symm
  · constructor
    · change 1213375404 < 2147483647 ∧ 771547637 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 40) : Int)) = 188416 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_232.symm
  · constructor
    · change 2064624001 < 2147483647 ∧ 245417806 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 41) : Int)) = 1236992 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_233.symm
  · constructor
    · change 494233883 < 2147483647 ∧ 1403803427 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 42) : Int)) = 712704 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_234.symm
  · constructor
    · change 1661270250 < 2147483647 ∧ 1697085245 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 43) : Int)) = 1761280 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_235.symm
  · constructor
    · change 818224288 < 2147483647 ∧ 1972399941 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 44) : Int)) = 450560 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_236.symm
  · constructor
    · change 513998937 < 2147483647 ∧ 202899553 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 45) : Int)) = 1499136 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_237.symm
  · constructor
    · change 1757257503 < 2147483647 ∧ 734249953 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 46) : Int)) = 974848 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_238.symm
  · constructor
    · change 1601634968 < 2147483647 ∧ 1790370824 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 47) : Int)) = 2023424 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_239.symm
  · constructor
    · change 1829052821 < 2147483647 ∧ 673049321 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 48) : Int)) = 122880 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_240.symm
  · constructor
    · change 1765843037 < 2147483647 ∧ 2085683345 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 49) : Int)) = 1171456 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_241.symm
  · constructor
    · change 1213735332 < 2147483647 ∧ 1357695652 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 50) : Int)) = 647168 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_242.symm
  · constructor
    · change 1332929929 < 2147483647 ∧ 2095879383 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 51) : Int)) = 1695744 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_243.symm
  · constructor
    · change 914918274 < 2147483647 ∧ 1369105915 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 52) : Int)) = 385024 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_244.symm
  · constructor
    · change 1478304746 < 2147483647 ∧ 406667278 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 53) : Int)) = 1433600 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_245.symm
  · constructor
    · change 919065681 < 2147483647 ∧ 1216872295 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 54) : Int)) = 909312 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_246.symm
  · constructor
    · change 1932017562 < 2147483647 ∧ 1757637245 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 55) : Int)) = 1957888 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_247.symm
  · constructor
    · change 44588143 < 2147483647 ∧ 2058311453 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 56) : Int)) = 253952 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_248.symm
  · constructor
    · change 888152082 < 2147483647 ∧ 1321895104 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 57) : Int)) = 1302528 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_249.symm
  · constructor
    · change 1408222478 < 2147483647 ∧ 1721187542 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 58) : Int)) = 778240 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_250.symm
  · constructor
    · change 210392081 < 2147483647 ∧ 157752587 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 59) : Int)) = 1826816 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_251.symm
  · constructor
    · change 1444319707 < 2147483647 ∧ 1095294811 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 60) : Int)) = 516096 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_252.symm
  · constructor
    · change 1540140142 < 2147483647 ∧ 751979754 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 61) : Int)) = 1564672 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_253.symm
  · constructor
    · change 570004307 < 2147483647 ∧ 1164891669 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 62) : Int)) = 1040384 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_254.symm
  · constructor
    · change 1090698404 < 2147483647 ∧ 2001864991 < 2147483647
      decide
    · have he : (0 + 4096 * (reverseBits 9 (192 + 63) : Int)) = 2088960 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_B_255.symm

#print axioms geometry_B_192
#print axioms geometry_B_193
#print axioms geometry_B_194
#print axioms geometry_B_195
#print axioms geometry_B_196
#print axioms geometry_B_197
#print axioms geometry_B_198
#print axioms geometry_B_199
#print axioms geometry_B_200
#print axioms geometry_B_201
#print axioms geometry_B_202
#print axioms geometry_B_203
#print axioms geometry_B_204
#print axioms geometry_B_205
#print axioms geometry_B_206
#print axioms geometry_B_207
#print axioms geometry_B_208
#print axioms geometry_B_209
#print axioms geometry_B_210
#print axioms geometry_B_211
#print axioms geometry_B_212
#print axioms geometry_B_213
#print axioms geometry_B_214
#print axioms geometry_B_215
#print axioms geometry_B_216
#print axioms geometry_B_217
#print axioms geometry_B_218
#print axioms geometry_B_219
#print axioms geometry_B_220
#print axioms geometry_B_221
#print axioms geometry_B_222
#print axioms geometry_B_223
#print axioms geometry_B_224
#print axioms geometry_B_225
#print axioms geometry_B_226
#print axioms geometry_B_227
#print axioms geometry_B_228
#print axioms geometry_B_229
#print axioms geometry_B_230
#print axioms geometry_B_231
#print axioms geometry_B_232
#print axioms geometry_B_233
#print axioms geometry_B_234
#print axioms geometry_B_235
#print axioms geometry_B_236
#print axioms geometry_B_237
#print axioms geometry_B_238
#print axioms geometry_B_239
#print axioms geometry_B_240
#print axioms geometry_B_241
#print axioms geometry_B_242
#print axioms geometry_B_243
#print axioms geometry_B_244
#print axioms geometry_B_245
#print axioms geometry_B_246
#print axioms geometry_B_247
#print axioms geometry_B_248
#print axioms geometry_B_249
#print axioms geometry_B_250
#print axioms geometry_B_251
#print axioms geometry_B_252
#print axioms geometry_B_253
#print axioms geometry_B_254
#print axioms geometry_B_255
#print axioms geometryBBlock3_certificate
end AspisRefine
