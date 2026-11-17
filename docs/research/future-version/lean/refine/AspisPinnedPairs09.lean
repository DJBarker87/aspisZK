import AspisPinnedPairs08
import OracleDecisionMultiTree
set_option autoImplicit false
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
def reply0288 : State := byteState ((octets [123,22,13,92,237,130,64,28,48,93,120,133,28,199,49,140,61,118,114,105,109,31,67,186,45,191,224,106,56,242,115,165]))
def request0288 : Bytes := (octets [18,13,95,146,142,217,24,123,177,232,147,25,39,85,194,179,110,55,222,28,98,181,196,150,64,69,229,27,135,18,158,108,54,165,87,69,60,240,61,28,153,214,76,254,233,110,116,150,135,155,110,185,60,6,108,9,252,152,29,13,131,177,37,9,133])
def pair0288 : Bytes × State := (request0288,reply0288)
def reply0289 : State := byteState ((octets [64,183,246,108,27,169,84,139,114,45,93,215,64,52,244,197,0,141,242,136,82,244,250,116,236,104,52,194,245,207,144,160]))
def request0289 : Bytes := (octets [18,116,152,86,123,174,163,233,237,77,168,118,151,177,34,163,160,102,70,125,209,207,23,47,5,44,57,221,48,55,11,108,191,166,153,27,45,162,41,75,151,69,8,22,55,181,150,201,146,36,181,8,196,162,155,137,31,63,97,44,17,54,106,15,209])
def pair0289 : Bytes × State := (request0289,reply0289)
def reply0290 : State := byteState ((octets [177,174,60,202,251,119,159,62,4,95,222,176,19,233,100,132,152,21,49,129,93,71,214,224,111,192,154,226,101,11,161,11]))
def request0290 : Bytes := AspisR1.BinMerkle32Path.nodeInput (AspisR1.OracleDecisionMultiTree.children (byteState segment045) (reply0268))
def pair0290 : Bytes × State := (request0290,reply0290)
def reply0291 : State := byteState ((octets [46,27,108,198,69,188,111,251,173,66,30,225,33,249,130,35,120,167,118,144,147,162,62,238,16,13,106,8,199,119,140,235]))
def request0291 : Bytes := (octets [18,102,153,126,159,83,82,83,163,233,107,60,78,157,252,235,79,203,145,16,169,200,187,16,178,78,36,212,178,217,178,253,135,15,20,207,10,104,67,187,176,176,71,120,196,148,41,128,30,91,166,129,109,190,254,171,120,60,137,118,109,43,112,106,191])
def pair0291 : Bytes × State := (request0291,reply0291)
def reply0292 : State := byteState ((octets [99,204,88,255,40,69,142,224,244,22,79,222,161,248,234,202,242,217,213,33,0,100,16,30,18,21,203,128,30,66,84,137]))
def request0292 : Bytes := (octets [18,218,84,136,143,132,205,171,45,102,169,36,1,142,10,234,254,72,227,248,146,179,169,87,70,53,97,155,96,77,161,79,239,242,51,56,122,80,167,212,219,73,179,0,210,127,50,164,171,71,173,87,220,133,170,207,246,226,43,179,68,191,175,239,147])
def pair0292 : Bytes × State := (request0292,reply0292)
def reply0293 : State := byteState ((octets [122,183,28,126,189,90,205,7,118,228,167,22,90,171,200,152,53,140,36,128,19,165,159,53,212,41,244,111,239,24,165,81]))
def request0293 : Bytes := (octets [18,53,15,212,216,210,168,76,225,209,131,91,214,138,18,236,162,222,228,102,182,211,15,148,43,43,207,225,71,100,33,117,245,213,116,16,49,101,241,11,137,109,184,193,45,209,119,130,128,76,232,44,196,211,199,52,64,219,118,37,223,47,63,12,57])
def pair0293 : Bytes × State := (request0293,reply0293)
def reply0294 : State := byteState ((octets [232,244,225,132,149,19,59,255,252,72,187,244,180,86,242,103,212,100,119,7,62,246,9,114,181,15,0,183,165,53,189,222]))
def request0294 : Bytes := (octets [18,208,106,190,71,1,159,144,45,170,52,96,36,184,98,209,250,125,153,227,114,60,206,179,89,31,100,71,45,168,42,186,41,198,12,252,61,60,144,152,5,194,43,95,126,186,194,227,163,240,81,78,180,168,38,179,133,102,206,42,35,183,111,63,188])
def pair0294 : Bytes × State := (request0294,reply0294)
def reply0295 : State := byteState ((octets [4,12,192,90,18,5,215,240,65,218,1,207,88,205,126,3,111,185,15,92,212,185,155,196,20,255,175,84,145,28,217,205]))
def request0295 : Bytes := (octets [18,38,42,222,164,51,88,11,139,173,146,146,166,2,102,208,120,213,229,44,61,247,155,93,130,142,129,225,45,207,213,74,214,121,193,193,105,193,126,68,109,225,249,183,243,52,144,239,18,55,149,157,112,243,212,202,24,114,169,183,43,140,223,86,28])
def pair0295 : Bytes × State := (request0295,reply0295)
def reply0296 : State := byteState ((octets [194,118,143,100,124,95,181,227,19,123,127,103,16,148,230,66,237,204,150,41,140,55,236,57,54,98,91,98,190,8,110,68]))
def request0296 : Bytes := (octets [18,132,43,224,3,207,236,1,243,252,126,203,183,173,127,126,94,105,194,20,207,103,14,62,231,46,246,127,211,47,164,79,137,6,80,204,161,15,84,58,168,5,129,28,157,203,132,181,230,216,3,233,58,239,49,7,205,184,230,219,128,188,243,236,253])
def pair0296 : Bytes × State := (request0296,reply0296)
def reply0297 : State := byteState ((octets [26,35,162,184,7,205,8,166,222,126,67,15,59,37,96,235,105,202,215,82,234,86,211,74,40,93,216,127,163,56,93,104]))
def request0297 : Bytes := (octets [18,29,159,203,148,246,12,212,191,103,176,28,129,79,116,52,222,214,93,219,13,253,185,5,71,216,248,55,114,31,13,102,204,30,138,111,10,76,198,133,41,125,166,212,146,202,95,166,113,75,117,68,146,87,122,188,89,254,230,2,197,58,39,231,108])
def pair0297 : Bytes × State := (request0297,reply0297)
def reply0298 : State := byteState ((octets [207,161,47,58,118,239,10,139,82,62,20,101,219,66,234,233,233,7,133,95,40,36,4,186,196,199,138,188,179,217,17,125]))
def request0298 : Bytes := (octets [18,0,6,195,54,121,121,44,247,92,242,141,201,46,147,125,52,56,166,9,120,53,219,3,227,16,160,63,102,14,46,40,103,188,118,178,187,226,146,77,172,104,46,102,133,186,158,3,47,133,97,215,125,244,110,238,246,117,255,253,121,134,242,241,155])
def pair0298 : Bytes × State := (request0298,reply0298)
def reply0299 : State := byteState ((octets [67,190,140,222,214,65,136,216,31,36,132,173,106,101,191,35,174,225,200,175,101,50,101,64,79,10,216,179,92,126,69,185]))
def request0299 : Bytes := (octets [18,179,177,177,76,231,79,121,46,229,27,254,191,205,169,55,171,28,237,130,224,90,36,195,60,141,140,57,53,44,1,178,82,48,77,104,107,253,231,132,199,247,143,35,218,112,218,94,15,176,46,244,223,183,55,108,73,176,245,190,38,161,9,189,182])
def pair0299 : Bytes × State := (request0299,reply0299)
def reply0300 : State := byteState ((octets [246,122,162,77,127,107,188,86,87,159,78,73,39,34,21,195,95,158,104,212,17,228,239,133,127,180,124,161,167,64,78,83]))
def request0300 : Bytes := (octets [18,207,111,233,205,125,106,186,205,103,100,202,88,21,210,73,212,246,140,113,181,155,138,224,91,151,227,44,112,38,49,77,168,208,222,241,87,2,154,202,237,193,35,10,102,15,41,218,250,122,55,91,23,88,228,14,183,27,70,4,131,119,213,143,88])
def pair0300 : Bytes × State := (request0300,reply0300)
def reply0301 : State := byteState ((octets [131,198,164,70,69,177,13,205,154,112,73,204,113,172,38,108,207,151,111,145,45,84,184,232,208,142,212,90,32,220,69,208]))
def request0301 : Bytes := (octets [18,42,68,126,4,111,68,95,218,172,89,239,74,106,58,50,120,241,147,135,204,161,134,6,35,223,177,109,148,72,45,185,158,253,230,248,31,150,202,144,65,106,40,162,48,215,32,251,197,9,215,105,97,124,24,36,97,99,52,10,95,54,226,233,76])
def pair0301 : Bytes × State := (request0301,reply0301)
def reply0302 : State := byteState ((octets [64,184,151,54,14,129,127,37,57,106,200,185,244,156,233,31,250,171,139,81,86,182,161,250,18,120,120,92,140,190,84,46]))
def request0302 : Bytes := (octets [18,252,61,53,182,254,125,255,28,124,217,64,146,182,224,133,232,125,130,127,124,68,214,51,240,209,136,145,131,200,193,65,162,166,147,12,145,15,151,99,136,163,103,18,23,56,225,214,245,222,254,48,47,165,1,99,63,140,75,76,128,92,14,156,32])
def pair0302 : Bytes × State := (request0302,reply0302)
def reply0303 : State := byteState ((octets [97,113,87,9,29,214,154,22,223,232,42,124,117,251,28,30,34,195,188,119,176,21,144,224,134,132,139,127,154,191,31,253]))
def request0303 : Bytes := (octets [18,136,110,147,208,116,189,89,211,105,100,26,159,43,159,197,58,136,203,28,167,75,168,165,223,24,9,22,30,200,192,187,65,98,1,108,163,168,138,248,15,235,227,205,58,6,113,139,28,71,117,155,224,84,176,238,235,240,131,92,211,58,213,179,65])
def pair0303 : Bytes × State := (request0303,reply0303)
def reply0304 : State := byteState ((octets [1,111,232,174,158,13,211,4,148,61,129,123,150,163,49,41,180,54,250,26,110,242,77,15,3,141,160,125,153,190,106,78]))
def request0304 : Bytes := (octets [18,232,231,243,175,45,182,104,206,96,247,220,253,53,145,166,169,140,58,120,168,134,159,174,38,85,62,23,255,188,209,101,52,46,36,212,72,22,70,239,215,132,94,150,132,63,16,67,48,108,227,244,141,192,48,79,51,183,177,216,31,249,111,17,92])
def pair0304 : Bytes × State := (request0304,reply0304)
def reply0305 : State := byteState ((octets [185,125,41,123,223,230,212,103,240,223,92,106,31,227,255,246,249,11,185,6,117,43,152,176,249,140,197,66,148,103,2,214]))
def request0305 : Bytes := (octets [18,4,133,86,203,54,134,230,136,39,240,43,53,85,176,228,213,209,126,228,140,97,193,41,42,12,93,226,60,23,210,196,121,93,169,32,96,69,227,229,218,190,166,182,42,91,212,78,248,81,252,52,239,251,248,193,222,162,148,5,250,239,252,246,228])
def pair0305 : Bytes × State := (request0305,reply0305)
def reply0306 : State := byteState ((octets [79,94,204,82,122,57,33,39,73,97,200,234,105,255,105,72,246,247,155,118,169,80,207,87,53,17,177,152,91,131,174,137]))
def request0306 : Bytes := (octets [18,196,233,134,196,9,80,156,227,69,254,201,10,31,246,157,173,14,232,147,65,61,213,55,140,64,50,181,204,240,97,9,186,108,128,87,86,165,169,78,222,71,120,194,102,121,117,181,187,13,236,87,23,1,109,42,148,222,160,102,21,204,86,67,42])
def pair0306 : Bytes × State := (request0306,reply0306)
def reply0307 : State := byteState ((octets [194,185,123,251,207,0,22,25,117,24,129,29,145,109,96,120,233,200,162,224,62,38,149,136,240,98,44,37,150,221,223,20]))
def request0307 : Bytes := (octets [18,115,232,58,104,150,162,181,108,48,144,214,207,138,138,227,185,121,232,221,195,29,130,119,124,43,114,95,72,247,85,143,179,206,111,230,18,251,239,238,183,52,179,240,82,75,13,2,171,26,173,208,41,170,115,199,190,253,77,194,62,121,68,122,181])
def pair0307 : Bytes × State := (request0307,reply0307)
def reply0308 : State := byteState ((octets [28,149,147,182,130,52,63,76,35,12,239,66,226,110,252,33,133,37,11,231,148,110,240,72,229,107,126,206,42,216,160,138]))
def request0308 : Bytes := (octets [18,61,109,253,44,99,6,150,116,251,30,242,146,196,13,168,16,75,148,210,112,237,2,252,205,154,73,179,134,232,49,217,183,62,217,158,236,163,168,50,184,12,70,242,80,222,106,53,219,76,104,19,197,171,179,95,30,159,62,122,78,249,153,163,23])
def pair0308 : Bytes × State := (request0308,reply0308)
def reply0309 : State := byteState ((octets [233,139,230,178,105,24,242,50,46,231,115,163,100,199,138,70,161,157,54,172,111,167,78,165,39,246,144,70,25,72,233,129]))
def request0309 : Bytes := (octets [18,70,117,74,104,198,183,52,27,123,207,24,43,13,142,218,52,100,70,247,137,179,219,192,92,68,77,195,20,153,14,85,102,86,76,219,220,128,112,212,50,109,74,104,73,58,130,32,46,8,149,105,236,244,169,121,228,239,230,171,154,129,80,199,255])
def pair0309 : Bytes × State := (request0309,reply0309)
def reply0310 : State := byteState ((octets [84,191,39,36,26,224,191,28,86,80,204,19,136,146,31,41,114,27,225,38,179,143,205,112,145,11,236,184,9,197,126,176]))
def request0310 : Bytes := (octets [18,123,22,13,92,237,130,64,28,48,93,120,133,28,199,49,140,61,118,114,105,109,31,67,186,45,191,224,106,56,242,115,165,68,232,40,54,79,83,98,22,208,14,91,62,84,49,49,111,90,15,106,137,41,27,175,177,181,107,135,159,193,148,221,209])
def pair0310 : Bytes × State := (request0310,reply0310)
def reply0311 : State := byteState ((octets [203,232,216,166,241,226,134,102,95,250,116,20,127,223,243,162,227,230,117,96,91,101,95,145,41,12,96,45,224,139,96,178]))
def request0311 : Bytes := (octets [18,140,25,239,134,213,157,179,139,241,171,173,252,0,36,115,9,55,130,126,165,240,72,224,168,127,103,148,31,156,211,3,130,64,183,246,108,27,169,84,139,114,45,93,215,64,52,244,197,0,141,242,136,82,244,250,116,236,104,52,194,245,207,144,160])
def pair0311 : Bytes × State := (request0311,reply0311)
def reply0312 : State := byteState ((octets [97,240,189,122,189,128,13,160,57,11,145,40,98,231,255,131,80,40,211,174,194,66,206,58,82,69,253,7,243,114,119,26]))
def request0312 : Bytes := AspisR1.BinMerkle32Path.nodeInput (AspisR1.OracleDecisionMultiTree.children (reply0290) (byteState segment047))
def pair0312 : Bytes × State := (request0312,reply0312)
def reply0313 : State := byteState ((octets [110,58,0,245,68,4,54,19,120,1,174,223,49,92,69,93,251,161,121,140,253,217,216,12,125,100,16,154,250,231,49,38]))
def request0313 : Bytes := (octets [18,46,27,108,198,69,188,111,251,173,66,30,225,33,249,130,35,120,167,118,144,147,162,62,238,16,13,106,8,199,119,140,235,63,31,244,37,52,181,239,81,175,139,220,237,75,209,124,136,169,126,55,151,255,248,141,105,197,123,239,82,242,82,78,25])
def pair0313 : Bytes × State := (request0313,reply0313)
def reply0314 : State := byteState ((octets [79,20,226,108,204,57,217,100,228,77,255,213,38,83,181,238,203,182,200,28,194,177,70,50,41,35,203,192,222,196,55,70]))
def request0314 : Bytes := (octets [18,203,90,84,26,78,235,47,219,39,29,112,65,154,92,212,135,144,18,139,240,64,24,94,145,240,241,101,241,99,44,102,208,99,204,88,255,40,69,142,224,244,22,79,222,161,248,234,202,242,217,213,33,0,100,16,30,18,21,203,128,30,66,84,137])
def pair0314 : Bytes × State := (request0314,reply0314)
def reply0315 : State := byteState ((octets [70,46,181,9,6,110,226,99,196,111,239,61,223,66,121,250,146,209,150,5,229,54,96,113,36,107,203,149,186,119,248,165]))
def request0315 : Bytes := (octets [18,39,90,92,160,90,88,235,247,233,141,41,84,91,248,166,22,13,167,125,235,129,166,81,161,230,124,36,32,3,149,8,174,122,183,28,126,189,90,205,7,118,228,167,22,90,171,200,152,53,140,36,128,19,165,159,53,212,41,244,111,239,24,165,81])
def pair0315 : Bytes × State := (request0315,reply0315)
def reply0316 : State := byteState ((octets [174,9,188,120,102,247,129,100,203,185,94,172,128,206,152,114,32,201,20,195,226,125,103,102,100,161,94,75,173,69,67,29]))
def request0316 : Bytes := (octets [18,58,171,122,42,236,62,137,174,64,144,235,21,15,126,74,1,66,156,49,204,147,233,55,84,176,202,229,158,163,40,160,65,232,244,225,132,149,19,59,255,252,72,187,244,180,86,242,103,212,100,119,7,62,246,9,114,181,15,0,183,165,53,189,222])
def pair0316 : Bytes × State := (request0316,reply0316)
def reply0317 : State := byteState ((octets [94,64,92,155,194,79,23,79,117,199,223,162,90,59,207,242,224,0,165,208,93,13,76,101,96,108,12,102,160,156,204,34]))
def request0317 : Bytes := (octets [18,4,12,192,90,18,5,215,240,65,218,1,207,88,205,126,3,111,185,15,92,212,185,155,196,20,255,175,84,145,28,217,205,130,160,83,33,240,20,56,110,188,109,250,128,19,60,118,149,41,67,113,100,210,179,33,137,3,190,99,173,95,54,77,77])
def pair0317 : Bytes × State := (request0317,reply0317)
def reply0318 : State := byteState ((octets [88,138,167,233,108,231,233,123,35,15,178,96,50,78,19,209,101,122,167,94,138,127,17,123,209,51,112,234,254,170,220,61]))
def request0318 : Bytes := (octets [18,194,118,143,100,124,95,181,227,19,123,127,103,16,148,230,66,237,204,150,41,140,55,236,57,54,98,91,98,190,8,110,68,183,12,153,83,207,70,60,127,96,174,175,196,170,135,107,113,50,236,93,150,54,216,157,35,169,225,190,191,47,6,113,198])
def pair0318 : Bytes × State := (request0318,reply0318)
def reply0319 : State := byteState ((octets [88,246,107,156,244,116,114,171,203,104,138,219,210,112,3,211,235,118,171,156,226,97,144,230,50,161,34,155,57,161,26,174]))
def request0319 : Bytes := (octets [18,26,35,162,184,7,205,8,166,222,126,67,15,59,37,96,235,105,202,215,82,234,86,211,74,40,93,216,127,163,56,93,104,77,208,176,248,41,79,48,207,208,197,187,117,196,70,252,1,53,95,226,180,130,86,9,189,199,1,244,116,124,169,41,50])
def pair0319 : Bytes × State := (request0319,reply0319)
def pairs09 : List (Bytes × State) := [pair0288,pair0289,pair0290,pair0291,pair0292,pair0293,pair0294,pair0295,pair0296,pair0297,pair0298,pair0299,pair0300,pair0301,pair0302,pair0303,pair0304,pair0305,pair0306,pair0307,pair0308,pair0309,pair0310,pair0311,pair0312,pair0313,pair0314,pair0315,pair0316,pair0317,pair0318,pair0319]
theorem pair0288_mem : pair0288 ∈ pairs09 := by
  unfold pairs09
  exact List.mem_cons.mpr (Or.inl rfl)
theorem pair0289_mem : pair0289 ∈ pairs09 := by
  unfold pairs09
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
theorem pair0290_mem : pair0290 ∈ pairs09 := by
  unfold pairs09
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))
theorem pair0291_mem : pair0291 ∈ pairs09 := by
  unfold pairs09
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))
theorem pair0292_mem : pair0292 ∈ pairs09 := by
  unfold pairs09
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))
theorem pair0293_mem : pair0293 ∈ pairs09 := by
  unfold pairs09
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))
theorem pair0294_mem : pair0294 ∈ pairs09 := by
  unfold pairs09
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))
theorem pair0295_mem : pair0295 ∈ pairs09 := by
  unfold pairs09
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))
theorem pair0296_mem : pair0296 ∈ pairs09 := by
  unfold pairs09
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))
theorem pair0297_mem : pair0297 ∈ pairs09 := by
  unfold pairs09
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))
theorem pair0298_mem : pair0298 ∈ pairs09 := by
  unfold pairs09
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))
theorem pair0299_mem : pair0299 ∈ pairs09 := by
  unfold pairs09
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))
theorem pair0300_mem : pair0300 ∈ pairs09 := by
  unfold pairs09
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))
theorem pair0301_mem : pair0301 ∈ pairs09 := by
  unfold pairs09
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))
theorem pair0302_mem : pair0302 ∈ pairs09 := by
  unfold pairs09
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))
theorem pair0303_mem : pair0303 ∈ pairs09 := by
  unfold pairs09
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))
theorem pair0304_mem : pair0304 ∈ pairs09 := by
  unfold pairs09
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))
theorem pair0305_mem : pair0305 ∈ pairs09 := by
  unfold pairs09
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))
theorem pair0306_mem : pair0306 ∈ pairs09 := by
  unfold pairs09
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))
theorem pair0307_mem : pair0307 ∈ pairs09 := by
  unfold pairs09
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))
theorem pair0308_mem : pair0308 ∈ pairs09 := by
  unfold pairs09
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))
theorem pair0309_mem : pair0309 ∈ pairs09 := by
  unfold pairs09
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))
theorem pair0310_mem : pair0310 ∈ pairs09 := by
  unfold pairs09
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))
theorem pair0311_mem : pair0311 ∈ pairs09 := by
  unfold pairs09
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0312_mem : pair0312 ∈ pairs09 := by
  unfold pairs09
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0313_mem : pair0313 ∈ pairs09 := by
  unfold pairs09
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0314_mem : pair0314 ∈ pairs09 := by
  unfold pairs09
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0315_mem : pair0315 ∈ pairs09 := by
  unfold pairs09
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0316_mem : pair0316 ∈ pairs09 := by
  unfold pairs09
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0317_mem : pair0317 ∈ pairs09 := by
  unfold pairs09
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0318_mem : pair0318 ∈ pairs09 := by
  unfold pairs09
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0319_mem : pair0319 ∈ pairs09 := by
  unfold pairs09
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end AspisRefine.Pinned
