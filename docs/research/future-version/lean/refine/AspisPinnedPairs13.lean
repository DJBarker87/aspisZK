import AspisPinnedPairs12
import OracleDecisionMultiTree
set_option autoImplicit false
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
def reply0416 : State := byteState ((octets [33,192,251,70,127,143,246,242,128,192,162,226,125,54,210,221,75,118,174,197,252,32,172,97,214,157,213,238,228,242,28,146]))
def request0416 : Bytes := (octets [18,249,117,121,1,142,40,33,120,47,98,13,35,142,209,189,89,226,126,219,236,224,247,112,140,188,164,87,184,88,125,4,39,184,16,7,35,252,133,100,188,31,130,130,228,212,69,49,235,90,43,3,78,86,12,20,241,137,170,62,210,24,148,8,134])
def pair0416 : Bytes × State := (request0416,reply0416)
def reply0417 : State := byteState ((octets [97,66,66,216,39,218,245,147,209,199,123,52,55,21,155,46,171,118,9,96,217,65,93,173,36,29,16,94,59,103,170,106]))
def request0417 : Bytes := (octets [18,233,158,85,143,179,255,83,99,214,223,186,141,188,246,157,25,207,175,141,61,238,88,135,62,104,17,165,220,22,97,94,193,61,227,22,138,26,251,13,26,101,16,227,117,162,51,113,166,159,98,207,183,1,37,178,67,4,103,228,151,129,104,61,83])
def pair0417 : Bytes × State := (request0417,reply0417)
def reply0418 : State := byteState ((octets [238,139,73,172,213,122,116,6,108,185,89,16,244,209,1,236,30,172,144,120,133,0,108,130,190,27,240,101,39,156,101,186]))
def request0418 : Bytes := AspisR1.BinMerkle32Path.nodeInput (AspisR1.OracleDecisionMultiTree.children (reply0398) (byteState segment057))
def pair0418 : Bytes × State := (request0418,reply0418)
def reply0419 : State := byteState ((octets [253,71,223,75,148,185,128,250,254,156,25,203,57,250,82,135,27,171,233,111,219,61,245,139,172,20,47,221,227,250,48,179]))
def request0419 : Bytes := (octets [18,100,158,150,106,112,22,91,25,67,226,67,193,216,121,43,116,224,84,102,2,28,143,16,25,240,101,63,169,19,5,187,202,207,197,168,19,250,245,50,206,107,113,100,113,64,121,199,27,0,30,12,138,117,15,154,193,77,246,50,126,167,15,81,197])
def pair0419 : Bytes × State := (request0419,reply0419)
def reply0420 : State := byteState ((octets [221,144,203,145,251,149,10,72,50,35,8,3,198,143,247,255,190,229,187,201,64,221,142,132,128,153,8,49,191,103,35,118]))
def request0420 : Bytes := (octets [18,229,138,1,84,28,124,123,76,89,228,135,218,119,22,160,206,166,190,250,66,63,111,83,209,167,71,139,107,153,11,17,220,28,3,207,111,133,160,78,230,116,106,63,148,25,125,108,24,175,215,84,140,105,207,199,85,26,227,159,219,224,105,194,70])
def pair0420 : Bytes × State := (request0420,reply0420)
def reply0421 : State := byteState ((octets [226,116,152,20,112,191,83,96,49,255,191,226,121,156,156,213,76,65,145,148,233,15,214,177,54,157,221,214,69,46,87,133]))
def request0421 : Bytes := (octets [18,221,14,110,165,199,249,174,28,126,12,131,224,207,208,118,224,54,171,15,166,169,83,83,86,95,94,225,63,156,151,148,132,42,96,191,240,63,21,247,224,54,191,185,123,181,13,229,194,201,7,151,43,65,188,83,98,149,11,93,215,4,2,242,174])
def pair0421 : Bytes × State := (request0421,reply0421)
def reply0422 : State := byteState ((octets [247,238,161,182,58,127,159,224,58,178,166,39,48,100,237,205,246,165,115,80,252,231,47,172,41,19,233,230,74,149,64,255]))
def request0422 : Bytes := (octets [18,102,63,3,104,190,206,201,96,22,34,117,34,247,138,134,12,8,161,181,208,71,148,238,107,100,24,197,83,226,62,60,197,0,198,142,242,93,148,22,80,176,180,215,21,207,135,182,92,141,71,86,240,167,18,173,138,170,3,52,234,11,108,195,146])
def pair0422 : Bytes × State := (request0422,reply0422)
def reply0423 : State := byteState ((octets [205,191,229,244,24,26,91,40,235,11,37,80,61,213,219,249,31,165,196,234,109,141,230,175,158,109,115,42,107,235,215,42]))
def request0423 : Bytes := (octets [18,110,191,42,76,175,147,195,178,33,233,139,166,202,208,99,182,196,187,249,36,215,203,57,68,208,183,137,130,112,122,157,40,109,105,33,15,138,70,63,162,246,144,177,160,142,49,172,180,218,242,199,177,99,196,200,70,240,124,253,238,51,200,6,63])
def pair0423 : Bytes × State := (request0423,reply0423)
def reply0424 : State := byteState ((octets [218,207,170,181,3,69,138,247,156,189,135,131,44,0,47,144,132,101,228,18,103,121,229,232,120,40,89,181,145,171,25,201]))
def request0424 : Bytes := (octets [18,76,56,8,158,101,23,29,48,217,51,23,168,25,213,171,242,25,91,156,125,61,152,191,82,131,111,164,243,32,164,167,242,130,170,206,24,137,0,146,190,125,247,214,47,11,99,203,144,254,74,71,74,169,45,36,105,149,37,198,106,167,105,81,165])
def pair0424 : Bytes × State := (request0424,reply0424)
def reply0425 : State := byteState ((octets [241,8,54,25,137,251,221,224,127,195,168,108,144,22,220,20,118,168,32,233,250,138,67,209,188,148,196,239,156,4,94,211]))
def request0425 : Bytes := (octets [18,156,126,230,82,223,11,242,65,179,137,169,237,161,90,234,155,71,89,77,59,255,37,121,202,183,71,218,89,69,142,206,171,5,190,130,57,248,128,44,88,128,131,117,145,6,100,252,159,171,153,11,177,82,196,126,111,8,233,148,177,6,196,46,177])
def pair0425 : Bytes × State := (request0425,reply0425)
def reply0426 : State := byteState ((octets [104,41,25,132,204,238,110,118,200,174,107,192,58,230,88,215,50,252,53,208,84,58,83,119,214,27,153,87,229,186,9,25]))
def request0426 : Bytes := (octets [18,75,85,6,16,20,111,125,187,133,83,118,188,46,146,25,185,203,111,132,215,6,218,214,176,130,154,133,35,26,141,147,125,21,63,104,177,60,105,73,37,200,40,19,59,173,125,164,244,31,57,225,232,202,189,143,208,109,248,114,165,136,226,191,144])
def pair0426 : Bytes × State := (request0426,reply0426)
def reply0427 : State := byteState ((octets [153,172,19,104,50,189,255,234,247,10,176,124,150,189,113,243,8,98,222,196,129,239,231,36,122,54,25,231,208,174,113,40]))
def request0427 : Bytes := (octets [18,45,251,84,201,156,132,122,137,248,86,237,148,16,116,173,109,188,179,139,241,203,253,216,200,109,252,25,64,181,35,185,96,152,137,3,160,220,136,41,85,190,238,164,17,153,45,239,158,3,10,173,206,96,57,73,197,179,225,149,239,42,104,10,215])
def pair0427 : Bytes × State := (request0427,reply0427)
def reply0428 : State := byteState ((octets [63,84,128,129,43,162,146,215,176,17,82,79,175,146,16,220,108,31,204,172,187,93,169,92,237,19,77,21,94,78,132,230]))
def request0428 : Bytes := (octets [18,227,41,105,166,76,175,102,203,207,7,40,241,12,181,211,107,90,77,164,9,243,98,154,233,86,73,197,75,115,19,48,218,49,104,45,141,142,5,169,78,253,175,37,21,129,175,25,110,135,89,93,76,20,39,242,18,234,219,30,96,34,29,126,72])
def pair0428 : Bytes × State := (request0428,reply0428)
def reply0429 : State := byteState ((octets [17,56,105,231,57,136,136,152,169,240,7,18,176,67,51,134,221,90,65,25,239,160,215,224,6,245,206,57,112,87,46,183]))
def request0429 : Bytes := (octets [18,96,22,249,125,122,241,116,3,168,175,31,154,175,61,249,210,108,84,127,33,123,221,25,152,129,33,53,151,194,72,64,222,119,79,120,95,82,164,97,171,152,106,26,59,143,239,184,32,212,46,28,255,139,188,91,95,95,136,5,158,93,214,39,127])
def pair0429 : Bytes × State := (request0429,reply0429)
def reply0430 : State := byteState ((octets [158,151,17,123,170,9,22,11,63,74,212,114,234,188,186,127,219,69,214,141,251,243,183,137,52,17,86,174,173,101,43,101]))
def request0430 : Bytes := (octets [18,40,78,46,39,114,39,3,69,165,104,100,156,190,37,133,143,36,65,40,251,85,119,177,161,204,131,43,141,100,126,3,71,95,116,176,244,234,39,250,191,223,83,60,22,66,26,215,252,112,145,180,4,157,247,34,181,33,26,202,144,29,215,150,83])
def pair0430 : Bytes × State := (request0430,reply0430)
def reply0431 : State := byteState ((octets [246,169,204,100,17,201,97,1,153,206,195,22,239,54,45,137,90,179,239,131,129,208,195,146,87,168,143,73,18,61,187,209]))
def request0431 : Bytes := (octets [18,216,87,244,39,93,253,250,213,242,77,208,73,130,50,148,44,60,70,23,12,233,176,229,188,154,36,239,67,213,7,90,60,124,226,57,135,118,145,22,176,37,143,69,188,2,182,191,86,39,131,255,251,201,66,103,14,44,88,197,41,42,172,88,41])
def pair0431 : Bytes × State := (request0431,reply0431)
def reply0432 : State := byteState ((octets [73,46,102,33,209,247,150,21,181,212,183,93,151,137,73,206,148,29,106,8,77,1,22,113,242,219,206,149,199,104,24,218]))
def request0432 : Bytes := (octets [18,220,121,152,6,87,153,87,95,93,149,190,160,192,248,249,253,243,190,248,13,61,133,211,38,47,65,150,217,154,236,255,229,67,177,45,24,12,53,242,57,85,233,218,149,255,226,96,87,47,169,83,6,28,205,54,228,226,179,110,121,63,196,7,36])
def pair0432 : Bytes × State := (request0432,reply0432)
def reply0433 : State := byteState ((octets [76,239,172,216,105,7,186,11,247,32,194,190,246,39,122,176,139,132,29,4,93,96,23,69,31,67,237,49,171,151,83,13]))
def request0433 : Bytes := (octets [18,96,211,99,104,59,173,156,77,134,250,242,103,185,4,189,152,144,177,203,108,35,218,26,237,78,0,15,41,255,194,128,70,52,15,144,233,241,36,134,224,53,216,156,137,33,16,178,72,200,109,215,247,40,8,178,123,161,25,182,250,55,27,49,130])
def pair0433 : Bytes × State := (request0433,reply0433)
def reply0434 : State := byteState ((octets [40,88,228,206,64,202,118,242,123,3,80,10,161,216,57,220,40,41,131,164,237,110,122,67,152,129,206,206,207,216,219,31]))
def request0434 : Bytes := (octets [18,132,182,192,158,164,129,101,87,137,86,212,200,142,88,45,127,77,149,233,60,80,167,96,51,168,23,93,101,251,20,212,133,16,168,210,136,75,64,247,30,19,36,198,228,102,49,214,37,237,7,4,225,28,24,175,130,202,181,165,228,90,249,242,169])
def pair0434 : Bytes × State := (request0434,reply0434)
def reply0435 : State := byteState ((octets [124,51,240,23,81,251,162,174,115,206,65,78,214,249,193,153,220,195,248,7,209,27,97,90,109,73,75,167,4,248,125,27]))
def request0435 : Bytes := (octets [18,112,43,130,29,188,244,255,186,25,29,51,50,250,35,199,56,32,146,18,108,24,2,197,89,155,197,84,38,166,211,8,228,33,192,251,70,127,143,246,242,128,192,162,226,125,54,210,221,75,118,174,197,252,32,172,97,214,157,213,238,228,242,28,146])
def pair0435 : Bytes × State := (request0435,reply0435)
def reply0436 : State := byteState ((octets [134,252,61,114,169,89,147,120,133,148,94,0,170,73,108,115,160,81,242,1,45,115,230,241,215,85,226,207,65,196,165,240]))
def request0436 : Bytes := (octets [18,237,132,125,46,208,105,73,245,161,149,167,158,48,162,45,156,172,255,115,0,59,145,166,140,188,177,232,111,22,241,93,247,97,66,66,216,39,218,245,147,209,199,123,52,55,21,155,46,171,118,9,96,217,65,93,173,36,29,16,94,59,103,170,106])
def pair0436 : Bytes × State := (request0436,reply0436)
def reply0437 : State := byteState ((octets [222,247,59,100,16,151,171,48,163,37,200,181,56,95,120,106,6,129,167,225,187,144,226,235,126,101,166,247,243,203,116,29]))
def request0437 : Bytes := AspisR1.BinMerkle32Path.nodeInput (AspisR1.OracleDecisionMultiTree.children (reply0418) (byteState segment059))
def pair0437 : Bytes × State := (request0437,reply0437)
def reply0438 : State := byteState ((octets [87,234,32,17,42,218,35,61,55,145,81,30,81,190,156,91,86,177,8,77,189,172,95,101,202,249,136,74,125,192,171,122]))
def request0438 : Bytes := (octets [18,253,71,223,75,148,185,128,250,254,156,25,203,57,250,82,135,27,171,233,111,219,61,245,139,172,20,47,221,227,250,48,179,130,199,109,181,106,234,145,21,52,77,24,59,187,247,140,197,92,124,162,108,143,178,117,221,80,91,130,215,52,74,34,117])
def pair0438 : Bytes × State := (request0438,reply0438)
def reply0439 : State := byteState ((octets [66,46,99,205,70,149,244,225,110,110,4,26,251,152,186,60,194,191,242,144,239,147,225,178,156,163,180,158,72,128,61,104]))
def request0439 : Bytes := (octets [18,221,144,203,145,251,149,10,72,50,35,8,3,198,143,247,255,190,229,187,201,64,221,142,132,128,153,8,49,191,103,35,118,226,116,152,20,112,191,83,96,49,255,191,226,121,156,156,213,76,65,145,148,233,15,214,177,54,157,221,214,69,46,87,133])
def pair0439 : Bytes × State := (request0439,reply0439)
def reply0440 : State := byteState ((octets [139,102,67,223,53,113,79,143,106,121,179,46,233,155,66,19,217,221,186,94,189,121,119,254,56,115,164,21,139,253,48,128]))
def request0440 : Bytes := (octets [18,43,253,172,131,83,134,204,235,244,73,247,92,13,44,150,243,87,26,98,233,75,42,139,200,187,172,164,255,126,179,45,165,247,238,161,182,58,127,159,224,58,178,166,39,48,100,237,205,246,165,115,80,252,231,47,172,41,19,233,230,74,149,64,255])
def pair0440 : Bytes × State := (request0440,reply0440)
def reply0441 : State := byteState ((octets [252,231,137,193,144,197,78,29,88,202,46,184,0,106,151,208,198,53,177,139,2,0,10,25,153,62,45,80,88,68,140,187]))
def request0441 : Bytes := (octets [18,205,191,229,244,24,26,91,40,235,11,37,80,61,213,219,249,31,165,196,234,109,141,230,175,158,109,115,42,107,235,215,42,218,207,170,181,3,69,138,247,156,189,135,131,44,0,47,144,132,101,228,18,103,121,229,232,120,40,89,181,145,171,25,201])
def pair0441 : Bytes × State := (request0441,reply0441)
def reply0442 : State := byteState ((octets [143,218,209,207,32,243,25,194,191,158,164,32,207,31,22,169,207,37,94,255,102,117,105,37,1,42,19,108,32,227,129,156]))
def request0442 : Bytes := (octets [18,241,8,54,25,137,251,221,224,127,195,168,108,144,22,220,20,118,168,32,233,250,138,67,209,188,148,196,239,156,4,94,211,104,41,25,132,204,238,110,118,200,174,107,192,58,230,88,215,50,252,53,208,84,58,83,119,214,27,153,87,229,186,9,25])
def pair0442 : Bytes × State := (request0442,reply0442)
def reply0443 : State := byteState ((octets [155,254,27,228,156,181,71,116,171,221,110,86,48,185,48,11,46,177,32,215,71,15,98,181,77,108,112,78,174,239,247,160]))
def request0443 : Bytes := (octets [18,111,215,145,167,243,19,101,140,224,186,89,165,33,186,217,149,123,125,157,159,105,142,27,224,201,254,165,187,131,1,200,149,153,172,19,104,50,189,255,234,247,10,176,124,150,189,113,243,8,98,222,196,129,239,231,36,122,54,25,231,208,174,113,40])
def pair0443 : Bytes × State := (request0443,reply0443)
def reply0444 : State := byteState ((octets [83,138,227,183,15,87,38,230,139,233,199,72,35,64,175,5,178,9,60,115,173,174,10,17,121,165,71,190,38,213,131,26]))
def request0444 : Bytes := (octets [18,63,84,128,129,43,162,146,215,176,17,82,79,175,146,16,220,108,31,204,172,187,93,169,92,237,19,77,21,94,78,132,230,17,56,105,231,57,136,136,152,169,240,7,18,176,67,51,134,221,90,65,25,239,160,215,224,6,245,206,57,112,87,46,183])
def pair0444 : Bytes × State := (request0444,reply0444)
def reply0445 : State := byteState ((octets [91,25,22,190,187,207,59,56,221,2,246,206,30,83,73,108,177,135,134,78,59,64,57,131,44,250,179,167,91,43,190,74]))
def request0445 : Bytes := (octets [18,158,151,17,123,170,9,22,11,63,74,212,114,234,188,186,127,219,69,214,141,251,243,183,137,52,17,86,174,173,101,43,101,246,169,204,100,17,201,97,1,153,206,195,22,239,54,45,137,90,179,239,131,129,208,195,146,87,168,143,73,18,61,187,209])
def pair0445 : Bytes × State := (request0445,reply0445)
def reply0446 : State := byteState ((octets [48,39,143,249,226,227,177,103,185,171,206,37,44,210,205,153,225,95,140,86,51,230,184,229,7,150,200,134,38,253,214,10]))
def request0446 : Bytes := (octets [18,73,46,102,33,209,247,150,21,181,212,183,93,151,137,73,206,148,29,106,8,77,1,22,113,242,219,206,149,199,104,24,218,76,239,172,216,105,7,186,11,247,32,194,190,246,39,122,176,139,132,29,4,93,96,23,69,31,67,237,49,171,151,83,13])
def pair0446 : Bytes × State := (request0446,reply0446)
def reply0447 : State := byteState ((octets [139,240,215,75,242,46,86,151,68,232,237,40,214,37,38,146,238,182,247,65,208,176,169,203,153,211,23,213,120,86,39,219]))
def request0447 : Bytes := (octets [18,40,88,228,206,64,202,118,242,123,3,80,10,161,216,57,220,40,41,131,164,237,110,122,67,152,129,206,206,207,216,219,31,120,72,221,211,255,159,127,33,223,106,25,37,235,186,188,60,20,171,207,18,154,78,234,99,150,55,107,191,189,111,195,179])
def pair0447 : Bytes × State := (request0447,reply0447)
def pairs13 : List (Bytes × State) := [pair0416,pair0417,pair0418,pair0419,pair0420,pair0421,pair0422,pair0423,pair0424,pair0425,pair0426,pair0427,pair0428,pair0429,pair0430,pair0431,pair0432,pair0433,pair0434,pair0435,pair0436,pair0437,pair0438,pair0439,pair0440,pair0441,pair0442,pair0443,pair0444,pair0445,pair0446,pair0447]
theorem pair0416_mem : pair0416 ∈ pairs13 := by
  unfold pairs13
  exact List.mem_cons.mpr (Or.inl rfl)
theorem pair0417_mem : pair0417 ∈ pairs13 := by
  unfold pairs13
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
theorem pair0418_mem : pair0418 ∈ pairs13 := by
  unfold pairs13
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))
theorem pair0419_mem : pair0419 ∈ pairs13 := by
  unfold pairs13
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))
theorem pair0420_mem : pair0420 ∈ pairs13 := by
  unfold pairs13
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))
theorem pair0421_mem : pair0421 ∈ pairs13 := by
  unfold pairs13
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))
theorem pair0422_mem : pair0422 ∈ pairs13 := by
  unfold pairs13
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))
theorem pair0423_mem : pair0423 ∈ pairs13 := by
  unfold pairs13
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))
theorem pair0424_mem : pair0424 ∈ pairs13 := by
  unfold pairs13
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))
theorem pair0425_mem : pair0425 ∈ pairs13 := by
  unfold pairs13
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))
theorem pair0426_mem : pair0426 ∈ pairs13 := by
  unfold pairs13
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))
theorem pair0427_mem : pair0427 ∈ pairs13 := by
  unfold pairs13
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))
theorem pair0428_mem : pair0428 ∈ pairs13 := by
  unfold pairs13
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))
theorem pair0429_mem : pair0429 ∈ pairs13 := by
  unfold pairs13
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))
theorem pair0430_mem : pair0430 ∈ pairs13 := by
  unfold pairs13
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))
theorem pair0431_mem : pair0431 ∈ pairs13 := by
  unfold pairs13
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))
theorem pair0432_mem : pair0432 ∈ pairs13 := by
  unfold pairs13
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))
theorem pair0433_mem : pair0433 ∈ pairs13 := by
  unfold pairs13
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))
theorem pair0434_mem : pair0434 ∈ pairs13 := by
  unfold pairs13
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))
theorem pair0435_mem : pair0435 ∈ pairs13 := by
  unfold pairs13
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))
theorem pair0436_mem : pair0436 ∈ pairs13 := by
  unfold pairs13
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))
theorem pair0437_mem : pair0437 ∈ pairs13 := by
  unfold pairs13
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))
theorem pair0438_mem : pair0438 ∈ pairs13 := by
  unfold pairs13
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))
theorem pair0439_mem : pair0439 ∈ pairs13 := by
  unfold pairs13
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0440_mem : pair0440 ∈ pairs13 := by
  unfold pairs13
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0441_mem : pair0441 ∈ pairs13 := by
  unfold pairs13
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0442_mem : pair0442 ∈ pairs13 := by
  unfold pairs13
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0443_mem : pair0443 ∈ pairs13 := by
  unfold pairs13
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0444_mem : pair0444 ∈ pairs13 := by
  unfold pairs13
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0445_mem : pair0445 ∈ pairs13 := by
  unfold pairs13
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0446_mem : pair0446 ∈ pairs13 := by
  unfold pairs13
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0447_mem : pair0447 ∈ pairs13 := by
  unfold pairs13
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end AspisRefine.Pinned
