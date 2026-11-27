import AspisGeometryTableA2

namespace AspisRefine
open AspisCircleGroupOrder AspisV8R15.ExactTowerBase

open Aeneas Aeneas.Std AspisX1 AspisV5FriBitReverse

def geometryABlock3 : List (U32 × U32) := [
  (2123635407#u32,1081507110#u32),
  (1081507110#u32,23848240#u32),
  (1274756874#u32,824918498#u32),
  (824918498#u32,872726773#u32),
  (75612694#u32,638305945#u32),
  (638305945#u32,2071870953#u32),
  (1146595981#u32,37855626#u32),
  (37855626#u32,1000887666#u32),
  (1128749075#u32,1106851245#u32),
  (1106851245#u32,1018734572#u32),
  (1189119296#u32,1858928305#u32),
  (1858928305#u32,958364351#u32),
  (1936509027#u32,329657887#u32),
  (329657887#u32,210974620#u32),
  (2067891986#u32,853385273#u32),
  (853385273#u32,79591661#u32),
  (242763393#u32,80138650#u32),
  (80138650#u32,1904720254#u32),
  (202216255#u32,1166833230#u32),
  (1166833230#u32,1945267392#u32),
  (1704605091#u32,1002003657#u32),
  (1002003657#u32,442878556#u32),
  (1228317011#u32,328390175#u32),
  (328390175#u32,919166636#u32),
  (1870718732#u32,902417887#u32),
  (902417887#u32,276764915#u32),
  (1517692234#u32,1936279112#u32),
  (1936279112#u32,629791413#u32),
  (1050410086#u32,1073301032#u32),
  (1073301032#u32,1097073561#u32),
  (558333589#u32,618725725#u32),
  (618725725#u32,1589150058#u32),
  (188438465#u32,212575099#u32),
  (212575099#u32,1959045182#u32),
  (2107512806#u32,635240816#u32),
  (635240816#u32,39970841#u32),
  (1351399750#u32,1217896196#u32),
  (1217896196#u32,796083897#u32),
  (740661540#u32,1927215114#u32),
  (1927215114#u32,1406822107#u32),
  (558100220#u32,1980501108#u32),
  (1980501108#u32,1589383427#u32),
  (2109249359#u32,247223496#u32),
  (247223496#u32,38234288#u32),
  (1012525923#u32,71691935#u32),
  (71691935#u32,1134957724#u32),
  (1828798623#u32,27117548#u32),
  (27117548#u32,318685024#u32),
  (2039959946#u32,1457037680#u32),
  (1457037680#u32,107523701#u32),
  (2038288495#u32,670227777#u32),
  (670227777#u32,109195152#u32),
  (209663158#u32,168116384#u32),
  (168116384#u32,1937820489#u32),
  (984290948#u32,99941766#u32),
  (99941766#u32,1163192699#u32),
  (1252927563#u32,799345076#u32),
  (799345076#u32,894556084#u32),
  (419428947#u32,1890870518#u32),
  (1890870518#u32,1728054700#u32),
  (1157494553#u32,1817015079#u32),
  (1817015079#u32,989989094#u32),
  (891334987#u32,1040656207#u32),
  (1040656207#u32,1256148660#u32)]

theorem geometry_A_192 : circleCM (g ^ (12583936 : Int)) = (⟨2123635407,1081507110⟩ : CM31Exact) := by
  change circleCM (g ^ ((4195328 : Int) + 8388608)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_128 geometry_power_23
  decide

theorem geometry_A_193 : circleCM (g ^ (549454848 : Int)) = (⟨1081507110,23848240⟩ : CM31Exact) := by
  change circleCM (g ^ ((12583936 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_192 geometry_power_29
  decide

theorem geometry_A_194 : circleCM (g ^ (281019392 : Int)) = (⟨1274756874,824918498⟩ : CM31Exact) := by
  change circleCM (g ^ ((12583936 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_192 geometry_power_28
  decide

theorem geometry_A_195 : circleCM (g ^ (817890304 : Int)) = (⟨824918498,872726773⟩ : CM31Exact) := by
  change circleCM (g ^ ((281019392 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_194 geometry_power_29
  decide

theorem geometry_A_196 : circleCM (g ^ (146801664 : Int)) = (⟨75612694,638305945⟩ : CM31Exact) := by
  change circleCM (g ^ ((12583936 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_192 geometry_power_27
  decide

theorem geometry_A_197 : circleCM (g ^ (683672576 : Int)) = (⟨638305945,2071870953⟩ : CM31Exact) := by
  change circleCM (g ^ ((146801664 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_196 geometry_power_29
  decide

theorem geometry_A_198 : circleCM (g ^ (415237120 : Int)) = (⟨1146595981,37855626⟩ : CM31Exact) := by
  change circleCM (g ^ ((146801664 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_196 geometry_power_28
  decide

theorem geometry_A_199 : circleCM (g ^ (952108032 : Int)) = (⟨37855626,1000887666⟩ : CM31Exact) := by
  change circleCM (g ^ ((415237120 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_198 geometry_power_29
  decide

theorem geometry_A_200 : circleCM (g ^ (79692800 : Int)) = (⟨1128749075,1106851245⟩ : CM31Exact) := by
  change circleCM (g ^ ((12583936 : Int) + 67108864)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_192 geometry_power_26
  decide

theorem geometry_A_201 : circleCM (g ^ (616563712 : Int)) = (⟨1106851245,1018734572⟩ : CM31Exact) := by
  change circleCM (g ^ ((79692800 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_200 geometry_power_29
  decide

theorem geometry_A_202 : circleCM (g ^ (348128256 : Int)) = (⟨1189119296,1858928305⟩ : CM31Exact) := by
  change circleCM (g ^ ((79692800 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_200 geometry_power_28
  decide

theorem geometry_A_203 : circleCM (g ^ (884999168 : Int)) = (⟨1858928305,958364351⟩ : CM31Exact) := by
  change circleCM (g ^ ((348128256 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_202 geometry_power_29
  decide

theorem geometry_A_204 : circleCM (g ^ (213910528 : Int)) = (⟨1936509027,329657887⟩ : CM31Exact) := by
  change circleCM (g ^ ((79692800 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_200 geometry_power_27
  decide

theorem geometry_A_205 : circleCM (g ^ (750781440 : Int)) = (⟨329657887,210974620⟩ : CM31Exact) := by
  change circleCM (g ^ ((213910528 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_204 geometry_power_29
  decide

theorem geometry_A_206 : circleCM (g ^ (482345984 : Int)) = (⟨2067891986,853385273⟩ : CM31Exact) := by
  change circleCM (g ^ ((213910528 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_204 geometry_power_28
  decide

theorem geometry_A_207 : circleCM (g ^ (1019216896 : Int)) = (⟨853385273,79591661⟩ : CM31Exact) := by
  change circleCM (g ^ ((482345984 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_206 geometry_power_29
  decide

theorem geometry_A_208 : circleCM (g ^ (46138368 : Int)) = (⟨242763393,80138650⟩ : CM31Exact) := by
  change circleCM (g ^ ((12583936 : Int) + 33554432)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_192 geometry_power_25
  decide

theorem geometry_A_209 : circleCM (g ^ (583009280 : Int)) = (⟨80138650,1904720254⟩ : CM31Exact) := by
  change circleCM (g ^ ((46138368 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_208 geometry_power_29
  decide

theorem geometry_A_210 : circleCM (g ^ (314573824 : Int)) = (⟨202216255,1166833230⟩ : CM31Exact) := by
  change circleCM (g ^ ((46138368 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_208 geometry_power_28
  decide

theorem geometry_A_211 : circleCM (g ^ (851444736 : Int)) = (⟨1166833230,1945267392⟩ : CM31Exact) := by
  change circleCM (g ^ ((314573824 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_210 geometry_power_29
  decide

theorem geometry_A_212 : circleCM (g ^ (180356096 : Int)) = (⟨1704605091,1002003657⟩ : CM31Exact) := by
  change circleCM (g ^ ((46138368 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_208 geometry_power_27
  decide

theorem geometry_A_213 : circleCM (g ^ (717227008 : Int)) = (⟨1002003657,442878556⟩ : CM31Exact) := by
  change circleCM (g ^ ((180356096 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_212 geometry_power_29
  decide

theorem geometry_A_214 : circleCM (g ^ (448791552 : Int)) = (⟨1228317011,328390175⟩ : CM31Exact) := by
  change circleCM (g ^ ((180356096 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_212 geometry_power_28
  decide

theorem geometry_A_215 : circleCM (g ^ (985662464 : Int)) = (⟨328390175,919166636⟩ : CM31Exact) := by
  change circleCM (g ^ ((448791552 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_214 geometry_power_29
  decide

theorem geometry_A_216 : circleCM (g ^ (113247232 : Int)) = (⟨1870718732,902417887⟩ : CM31Exact) := by
  change circleCM (g ^ ((46138368 : Int) + 67108864)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_208 geometry_power_26
  decide

theorem geometry_A_217 : circleCM (g ^ (650118144 : Int)) = (⟨902417887,276764915⟩ : CM31Exact) := by
  change circleCM (g ^ ((113247232 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_216 geometry_power_29
  decide

theorem geometry_A_218 : circleCM (g ^ (381682688 : Int)) = (⟨1517692234,1936279112⟩ : CM31Exact) := by
  change circleCM (g ^ ((113247232 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_216 geometry_power_28
  decide

theorem geometry_A_219 : circleCM (g ^ (918553600 : Int)) = (⟨1936279112,629791413⟩ : CM31Exact) := by
  change circleCM (g ^ ((381682688 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_218 geometry_power_29
  decide

theorem geometry_A_220 : circleCM (g ^ (247464960 : Int)) = (⟨1050410086,1073301032⟩ : CM31Exact) := by
  change circleCM (g ^ ((113247232 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_216 geometry_power_27
  decide

theorem geometry_A_221 : circleCM (g ^ (784335872 : Int)) = (⟨1073301032,1097073561⟩ : CM31Exact) := by
  change circleCM (g ^ ((247464960 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_220 geometry_power_29
  decide

theorem geometry_A_222 : circleCM (g ^ (515900416 : Int)) = (⟨558333589,618725725⟩ : CM31Exact) := by
  change circleCM (g ^ ((247464960 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_220 geometry_power_28
  decide

theorem geometry_A_223 : circleCM (g ^ (1052771328 : Int)) = (⟨618725725,1589150058⟩ : CM31Exact) := by
  change circleCM (g ^ ((515900416 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_222 geometry_power_29
  decide

theorem geometry_A_224 : circleCM (g ^ (29361152 : Int)) = (⟨188438465,212575099⟩ : CM31Exact) := by
  change circleCM (g ^ ((12583936 : Int) + 16777216)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_192 geometry_power_24
  decide

theorem geometry_A_225 : circleCM (g ^ (566232064 : Int)) = (⟨212575099,1959045182⟩ : CM31Exact) := by
  change circleCM (g ^ ((29361152 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_224 geometry_power_29
  decide

theorem geometry_A_226 : circleCM (g ^ (297796608 : Int)) = (⟨2107512806,635240816⟩ : CM31Exact) := by
  change circleCM (g ^ ((29361152 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_224 geometry_power_28
  decide

theorem geometry_A_227 : circleCM (g ^ (834667520 : Int)) = (⟨635240816,39970841⟩ : CM31Exact) := by
  change circleCM (g ^ ((297796608 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_226 geometry_power_29
  decide

theorem geometry_A_228 : circleCM (g ^ (163578880 : Int)) = (⟨1351399750,1217896196⟩ : CM31Exact) := by
  change circleCM (g ^ ((29361152 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_224 geometry_power_27
  decide

theorem geometry_A_229 : circleCM (g ^ (700449792 : Int)) = (⟨1217896196,796083897⟩ : CM31Exact) := by
  change circleCM (g ^ ((163578880 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_228 geometry_power_29
  decide

theorem geometry_A_230 : circleCM (g ^ (432014336 : Int)) = (⟨740661540,1927215114⟩ : CM31Exact) := by
  change circleCM (g ^ ((163578880 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_228 geometry_power_28
  decide

theorem geometry_A_231 : circleCM (g ^ (968885248 : Int)) = (⟨1927215114,1406822107⟩ : CM31Exact) := by
  change circleCM (g ^ ((432014336 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_230 geometry_power_29
  decide

theorem geometry_A_232 : circleCM (g ^ (96470016 : Int)) = (⟨558100220,1980501108⟩ : CM31Exact) := by
  change circleCM (g ^ ((29361152 : Int) + 67108864)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_224 geometry_power_26
  decide

theorem geometry_A_233 : circleCM (g ^ (633340928 : Int)) = (⟨1980501108,1589383427⟩ : CM31Exact) := by
  change circleCM (g ^ ((96470016 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_232 geometry_power_29
  decide

theorem geometry_A_234 : circleCM (g ^ (364905472 : Int)) = (⟨2109249359,247223496⟩ : CM31Exact) := by
  change circleCM (g ^ ((96470016 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_232 geometry_power_28
  decide

theorem geometry_A_235 : circleCM (g ^ (901776384 : Int)) = (⟨247223496,38234288⟩ : CM31Exact) := by
  change circleCM (g ^ ((364905472 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_234 geometry_power_29
  decide

theorem geometry_A_236 : circleCM (g ^ (230687744 : Int)) = (⟨1012525923,71691935⟩ : CM31Exact) := by
  change circleCM (g ^ ((96470016 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_232 geometry_power_27
  decide

theorem geometry_A_237 : circleCM (g ^ (767558656 : Int)) = (⟨71691935,1134957724⟩ : CM31Exact) := by
  change circleCM (g ^ ((230687744 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_236 geometry_power_29
  decide

theorem geometry_A_238 : circleCM (g ^ (499123200 : Int)) = (⟨1828798623,27117548⟩ : CM31Exact) := by
  change circleCM (g ^ ((230687744 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_236 geometry_power_28
  decide

theorem geometry_A_239 : circleCM (g ^ (1035994112 : Int)) = (⟨27117548,318685024⟩ : CM31Exact) := by
  change circleCM (g ^ ((499123200 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_238 geometry_power_29
  decide

theorem geometry_A_240 : circleCM (g ^ (62915584 : Int)) = (⟨2039959946,1457037680⟩ : CM31Exact) := by
  change circleCM (g ^ ((29361152 : Int) + 33554432)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_224 geometry_power_25
  decide

theorem geometry_A_241 : circleCM (g ^ (599786496 : Int)) = (⟨1457037680,107523701⟩ : CM31Exact) := by
  change circleCM (g ^ ((62915584 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_240 geometry_power_29
  decide

theorem geometry_A_242 : circleCM (g ^ (331351040 : Int)) = (⟨2038288495,670227777⟩ : CM31Exact) := by
  change circleCM (g ^ ((62915584 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_240 geometry_power_28
  decide

theorem geometry_A_243 : circleCM (g ^ (868221952 : Int)) = (⟨670227777,109195152⟩ : CM31Exact) := by
  change circleCM (g ^ ((331351040 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_242 geometry_power_29
  decide

theorem geometry_A_244 : circleCM (g ^ (197133312 : Int)) = (⟨209663158,168116384⟩ : CM31Exact) := by
  change circleCM (g ^ ((62915584 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_240 geometry_power_27
  decide

theorem geometry_A_245 : circleCM (g ^ (734004224 : Int)) = (⟨168116384,1937820489⟩ : CM31Exact) := by
  change circleCM (g ^ ((197133312 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_244 geometry_power_29
  decide

theorem geometry_A_246 : circleCM (g ^ (465568768 : Int)) = (⟨984290948,99941766⟩ : CM31Exact) := by
  change circleCM (g ^ ((197133312 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_244 geometry_power_28
  decide

theorem geometry_A_247 : circleCM (g ^ (1002439680 : Int)) = (⟨99941766,1163192699⟩ : CM31Exact) := by
  change circleCM (g ^ ((465568768 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_246 geometry_power_29
  decide

theorem geometry_A_248 : circleCM (g ^ (130024448 : Int)) = (⟨1252927563,799345076⟩ : CM31Exact) := by
  change circleCM (g ^ ((62915584 : Int) + 67108864)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_240 geometry_power_26
  decide

theorem geometry_A_249 : circleCM (g ^ (666895360 : Int)) = (⟨799345076,894556084⟩ : CM31Exact) := by
  change circleCM (g ^ ((130024448 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_248 geometry_power_29
  decide

theorem geometry_A_250 : circleCM (g ^ (398459904 : Int)) = (⟨419428947,1890870518⟩ : CM31Exact) := by
  change circleCM (g ^ ((130024448 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_248 geometry_power_28
  decide

theorem geometry_A_251 : circleCM (g ^ (935330816 : Int)) = (⟨1890870518,1728054700⟩ : CM31Exact) := by
  change circleCM (g ^ ((398459904 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_250 geometry_power_29
  decide

theorem geometry_A_252 : circleCM (g ^ (264242176 : Int)) = (⟨1157494553,1817015079⟩ : CM31Exact) := by
  change circleCM (g ^ ((130024448 : Int) + 134217728)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_248 geometry_power_27
  decide

theorem geometry_A_253 : circleCM (g ^ (801113088 : Int)) = (⟨1817015079,989989094⟩ : CM31Exact) := by
  change circleCM (g ^ ((264242176 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_252 geometry_power_29
  decide

theorem geometry_A_254 : circleCM (g ^ (532677632 : Int)) = (⟨891334987,1040656207⟩ : CM31Exact) := by
  change circleCM (g ^ ((264242176 : Int) + 268435456)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_252 geometry_power_28
  decide

theorem geometry_A_255 : circleCM (g ^ (1069548544 : Int)) = (⟨1040656207,1256148660⟩ : CM31Exact) := by
  change circleCM (g ^ ((532677632 : Int) + 536870912)) = _
  apply circleCM_add_certificate _ _ _ _ _ geometry_A_254 geometry_power_29
  decide

theorem geometryABlock3_certificate (j : Fin 64) :
    CanonCM31 (geometryRawCM (geometryABlock3[j.val]' (by change j.val < 64; exact j.isLt))) ∧
    absCM31 (geometryRawCM (geometryABlock3[j.val]' (by change j.val < 64; exact j.isLt))) =
      circleCM (g ^ (1024 + 2097152 * (reverseBits 9 (192 + j.val) : Int))) := by
  rcases j with ⟨j,hj⟩
  interval_cases j
  all_goals simp only [geometryABlock3, List.getElem_cons_zero, List.getElem_cons_succ]
  · constructor
    · change 2123635407 < 2147483647 ∧ 1081507110 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 0) : Int)) = 12583936 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_192.symm
  · constructor
    · change 1081507110 < 2147483647 ∧ 23848240 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 1) : Int)) = 549454848 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_193.symm
  · constructor
    · change 1274756874 < 2147483647 ∧ 824918498 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 2) : Int)) = 281019392 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_194.symm
  · constructor
    · change 824918498 < 2147483647 ∧ 872726773 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 3) : Int)) = 817890304 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_195.symm
  · constructor
    · change 75612694 < 2147483647 ∧ 638305945 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 4) : Int)) = 146801664 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_196.symm
  · constructor
    · change 638305945 < 2147483647 ∧ 2071870953 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 5) : Int)) = 683672576 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_197.symm
  · constructor
    · change 1146595981 < 2147483647 ∧ 37855626 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 6) : Int)) = 415237120 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_198.symm
  · constructor
    · change 37855626 < 2147483647 ∧ 1000887666 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 7) : Int)) = 952108032 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_199.symm
  · constructor
    · change 1128749075 < 2147483647 ∧ 1106851245 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 8) : Int)) = 79692800 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_200.symm
  · constructor
    · change 1106851245 < 2147483647 ∧ 1018734572 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 9) : Int)) = 616563712 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_201.symm
  · constructor
    · change 1189119296 < 2147483647 ∧ 1858928305 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 10) : Int)) = 348128256 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_202.symm
  · constructor
    · change 1858928305 < 2147483647 ∧ 958364351 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 11) : Int)) = 884999168 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_203.symm
  · constructor
    · change 1936509027 < 2147483647 ∧ 329657887 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 12) : Int)) = 213910528 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_204.symm
  · constructor
    · change 329657887 < 2147483647 ∧ 210974620 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 13) : Int)) = 750781440 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_205.symm
  · constructor
    · change 2067891986 < 2147483647 ∧ 853385273 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 14) : Int)) = 482345984 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_206.symm
  · constructor
    · change 853385273 < 2147483647 ∧ 79591661 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 15) : Int)) = 1019216896 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_207.symm
  · constructor
    · change 242763393 < 2147483647 ∧ 80138650 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 16) : Int)) = 46138368 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_208.symm
  · constructor
    · change 80138650 < 2147483647 ∧ 1904720254 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 17) : Int)) = 583009280 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_209.symm
  · constructor
    · change 202216255 < 2147483647 ∧ 1166833230 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 18) : Int)) = 314573824 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_210.symm
  · constructor
    · change 1166833230 < 2147483647 ∧ 1945267392 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 19) : Int)) = 851444736 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_211.symm
  · constructor
    · change 1704605091 < 2147483647 ∧ 1002003657 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 20) : Int)) = 180356096 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_212.symm
  · constructor
    · change 1002003657 < 2147483647 ∧ 442878556 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 21) : Int)) = 717227008 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_213.symm
  · constructor
    · change 1228317011 < 2147483647 ∧ 328390175 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 22) : Int)) = 448791552 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_214.symm
  · constructor
    · change 328390175 < 2147483647 ∧ 919166636 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 23) : Int)) = 985662464 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_215.symm
  · constructor
    · change 1870718732 < 2147483647 ∧ 902417887 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 24) : Int)) = 113247232 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_216.symm
  · constructor
    · change 902417887 < 2147483647 ∧ 276764915 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 25) : Int)) = 650118144 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_217.symm
  · constructor
    · change 1517692234 < 2147483647 ∧ 1936279112 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 26) : Int)) = 381682688 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_218.symm
  · constructor
    · change 1936279112 < 2147483647 ∧ 629791413 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 27) : Int)) = 918553600 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_219.symm
  · constructor
    · change 1050410086 < 2147483647 ∧ 1073301032 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 28) : Int)) = 247464960 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_220.symm
  · constructor
    · change 1073301032 < 2147483647 ∧ 1097073561 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 29) : Int)) = 784335872 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_221.symm
  · constructor
    · change 558333589 < 2147483647 ∧ 618725725 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 30) : Int)) = 515900416 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_222.symm
  · constructor
    · change 618725725 < 2147483647 ∧ 1589150058 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 31) : Int)) = 1052771328 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_223.symm
  · constructor
    · change 188438465 < 2147483647 ∧ 212575099 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 32) : Int)) = 29361152 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_224.symm
  · constructor
    · change 212575099 < 2147483647 ∧ 1959045182 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 33) : Int)) = 566232064 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_225.symm
  · constructor
    · change 2107512806 < 2147483647 ∧ 635240816 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 34) : Int)) = 297796608 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_226.symm
  · constructor
    · change 635240816 < 2147483647 ∧ 39970841 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 35) : Int)) = 834667520 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_227.symm
  · constructor
    · change 1351399750 < 2147483647 ∧ 1217896196 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 36) : Int)) = 163578880 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_228.symm
  · constructor
    · change 1217896196 < 2147483647 ∧ 796083897 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 37) : Int)) = 700449792 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_229.symm
  · constructor
    · change 740661540 < 2147483647 ∧ 1927215114 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 38) : Int)) = 432014336 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_230.symm
  · constructor
    · change 1927215114 < 2147483647 ∧ 1406822107 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 39) : Int)) = 968885248 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_231.symm
  · constructor
    · change 558100220 < 2147483647 ∧ 1980501108 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 40) : Int)) = 96470016 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_232.symm
  · constructor
    · change 1980501108 < 2147483647 ∧ 1589383427 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 41) : Int)) = 633340928 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_233.symm
  · constructor
    · change 2109249359 < 2147483647 ∧ 247223496 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 42) : Int)) = 364905472 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_234.symm
  · constructor
    · change 247223496 < 2147483647 ∧ 38234288 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 43) : Int)) = 901776384 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_235.symm
  · constructor
    · change 1012525923 < 2147483647 ∧ 71691935 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 44) : Int)) = 230687744 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_236.symm
  · constructor
    · change 71691935 < 2147483647 ∧ 1134957724 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 45) : Int)) = 767558656 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_237.symm
  · constructor
    · change 1828798623 < 2147483647 ∧ 27117548 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 46) : Int)) = 499123200 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_238.symm
  · constructor
    · change 27117548 < 2147483647 ∧ 318685024 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 47) : Int)) = 1035994112 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_239.symm
  · constructor
    · change 2039959946 < 2147483647 ∧ 1457037680 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 48) : Int)) = 62915584 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_240.symm
  · constructor
    · change 1457037680 < 2147483647 ∧ 107523701 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 49) : Int)) = 599786496 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_241.symm
  · constructor
    · change 2038288495 < 2147483647 ∧ 670227777 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 50) : Int)) = 331351040 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_242.symm
  · constructor
    · change 670227777 < 2147483647 ∧ 109195152 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 51) : Int)) = 868221952 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_243.symm
  · constructor
    · change 209663158 < 2147483647 ∧ 168116384 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 52) : Int)) = 197133312 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_244.symm
  · constructor
    · change 168116384 < 2147483647 ∧ 1937820489 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 53) : Int)) = 734004224 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_245.symm
  · constructor
    · change 984290948 < 2147483647 ∧ 99941766 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 54) : Int)) = 465568768 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_246.symm
  · constructor
    · change 99941766 < 2147483647 ∧ 1163192699 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 55) : Int)) = 1002439680 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_247.symm
  · constructor
    · change 1252927563 < 2147483647 ∧ 799345076 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 56) : Int)) = 130024448 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_248.symm
  · constructor
    · change 799345076 < 2147483647 ∧ 894556084 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 57) : Int)) = 666895360 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_249.symm
  · constructor
    · change 419428947 < 2147483647 ∧ 1890870518 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 58) : Int)) = 398459904 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_250.symm
  · constructor
    · change 1890870518 < 2147483647 ∧ 1728054700 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 59) : Int)) = 935330816 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_251.symm
  · constructor
    · change 1157494553 < 2147483647 ∧ 1817015079 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 60) : Int)) = 264242176 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_252.symm
  · constructor
    · change 1817015079 < 2147483647 ∧ 989989094 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 61) : Int)) = 801113088 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_253.symm
  · constructor
    · change 891334987 < 2147483647 ∧ 1040656207 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 62) : Int)) = 532677632 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_254.symm
  · constructor
    · change 1040656207 < 2147483647 ∧ 1256148660 < 2147483647
      decide
    · have he : (1024 + 2097152 * (reverseBits 9 (192 + 63) : Int)) = 1069548544 := by norm_num [reverseBits]
      rw [he]
      simpa only [geometryRawCM, absCM31, absM31, UScalar.ofNatCore_val_eq, Nat.cast_ofNat] using geometry_A_255.symm

#print axioms geometry_A_192
#print axioms geometry_A_193
#print axioms geometry_A_194
#print axioms geometry_A_195
#print axioms geometry_A_196
#print axioms geometry_A_197
#print axioms geometry_A_198
#print axioms geometry_A_199
#print axioms geometry_A_200
#print axioms geometry_A_201
#print axioms geometry_A_202
#print axioms geometry_A_203
#print axioms geometry_A_204
#print axioms geometry_A_205
#print axioms geometry_A_206
#print axioms geometry_A_207
#print axioms geometry_A_208
#print axioms geometry_A_209
#print axioms geometry_A_210
#print axioms geometry_A_211
#print axioms geometry_A_212
#print axioms geometry_A_213
#print axioms geometry_A_214
#print axioms geometry_A_215
#print axioms geometry_A_216
#print axioms geometry_A_217
#print axioms geometry_A_218
#print axioms geometry_A_219
#print axioms geometry_A_220
#print axioms geometry_A_221
#print axioms geometry_A_222
#print axioms geometry_A_223
#print axioms geometry_A_224
#print axioms geometry_A_225
#print axioms geometry_A_226
#print axioms geometry_A_227
#print axioms geometry_A_228
#print axioms geometry_A_229
#print axioms geometry_A_230
#print axioms geometry_A_231
#print axioms geometry_A_232
#print axioms geometry_A_233
#print axioms geometry_A_234
#print axioms geometry_A_235
#print axioms geometry_A_236
#print axioms geometry_A_237
#print axioms geometry_A_238
#print axioms geometry_A_239
#print axioms geometry_A_240
#print axioms geometry_A_241
#print axioms geometry_A_242
#print axioms geometry_A_243
#print axioms geometry_A_244
#print axioms geometry_A_245
#print axioms geometry_A_246
#print axioms geometry_A_247
#print axioms geometry_A_248
#print axioms geometry_A_249
#print axioms geometry_A_250
#print axioms geometry_A_251
#print axioms geometry_A_252
#print axioms geometry_A_253
#print axioms geometry_A_254
#print axioms geometry_A_255
#print axioms geometryABlock3_certificate
end AspisRefine
