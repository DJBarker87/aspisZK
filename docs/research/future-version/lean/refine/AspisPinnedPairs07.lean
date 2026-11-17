import AspisPinnedPairs06
import OracleDecisionMultiTree
set_option autoImplicit false
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
def reply0224 : State := byteState ((octets [249,165,216,89,224,250,22,170,239,72,157,160,239,61,198,251,92,85,214,229,108,215,168,247,130,66,10,232,134,111,41,161]))
def request0224 : Bytes := AspisR1.BinMerkle32Path.nodeInput (AspisR1.OracleDecisionMultiTree.children (reply0202) (byteState segment039))
def pair0224 : Bytes × State := (request0224,reply0224)
def reply0225 : State := byteState ((octets [255,89,151,245,122,205,127,46,61,92,199,3,158,48,52,111,94,167,142,223,242,251,96,182,187,216,150,237,14,181,209,98]))
def request0225 : Bytes := (octets [18,93,199,160,121,90,209,85,74,81,51,58,125,204,15,190,194,65,24,153,213,6,253,78,200,0,103,61,28,216,193,112,72,245,198,84,44,118,105,229,47,146,240,150,49,153,246,16,137,46,235,217,236,34,30,137,78,172,198,69,118,73,76,148,165])
def pair0225 : Bytes × State := (request0225,reply0225)
def reply0226 : State := byteState ((octets [58,124,6,145,33,252,37,236,44,242,184,212,99,124,239,65,236,160,47,254,213,61,202,3,173,237,42,114,154,179,125,113]))
def request0226 : Bytes := (octets [18,27,131,73,145,123,112,28,212,217,196,29,62,165,238,96,133,136,161,135,58,39,228,123,210,79,169,11,16,78,167,96,143,143,13,153,164,221,187,70,210,8,83,169,231,197,192,168,85,54,54,246,129,152,128,247,193,201,133,18,242,69,48,48,221])
def pair0226 : Bytes × State := (request0226,reply0226)
def reply0227 : State := byteState ((octets [148,6,205,105,240,193,35,64,108,29,212,99,115,25,81,5,134,208,45,148,199,109,61,89,27,45,85,99,115,3,190,71]))
def request0227 : Bytes := (octets [18,137,90,24,196,211,185,69,119,139,243,192,28,149,29,46,209,200,60,175,19,253,213,2,211,182,94,45,11,254,166,25,77,153,244,80,205,43,187,116,9,46,145,206,96,209,47,140,108,200,234,41,92,118,156,76,34,149,26,20,205,251,162,168,120])
def pair0227 : Bytes × State := (request0227,reply0227)
def reply0228 : State := byteState ((octets [189,123,222,55,190,66,29,54,195,135,186,206,74,132,228,8,218,77,174,176,101,95,95,133,12,202,69,100,238,11,214,42]))
def request0228 : Bytes := (octets [18,185,222,164,116,55,83,95,141,51,114,77,144,46,168,89,147,237,25,161,23,106,3,120,20,67,71,88,47,233,109,157,6,83,241,36,70,156,117,97,185,57,177,167,50,215,127,153,217,234,73,8,238,55,217,44,49,187,69,229,209,173,166,201,183])
def pair0228 : Bytes × State := (request0228,reply0228)
def reply0229 : State := byteState ((octets [2,137,254,208,107,92,157,52,89,147,201,192,137,66,244,4,224,151,203,171,241,15,152,154,29,185,66,33,231,41,15,65]))
def request0229 : Bytes := (octets [18,137,113,84,251,172,66,29,103,198,54,102,59,69,44,169,94,108,0,189,37,195,122,72,106,93,132,205,236,184,152,173,3,219,223,68,242,169,210,152,199,60,64,42,226,27,22,14,170,93,70,137,6,187,131,129,100,32,169,141,87,181,206,146,230])
def pair0229 : Bytes × State := (request0229,reply0229)
def reply0230 : State := byteState ((octets [8,126,80,92,62,182,233,160,86,67,133,112,3,58,9,133,238,115,91,237,64,58,162,2,255,125,143,101,148,35,10,144]))
def request0230 : Bytes := (octets [18,67,207,28,252,123,231,52,53,207,198,183,54,139,26,74,180,148,6,163,137,4,235,147,82,74,31,1,116,248,177,114,13,42,139,11,68,248,150,176,191,218,156,225,232,215,251,147,252,208,105,191,172,79,246,140,231,158,56,121,188,77,251,8,138])
def pair0230 : Bytes × State := (request0230,reply0230)
def reply0231 : State := byteState ((octets [233,213,215,172,180,132,171,145,140,224,185,15,214,46,5,34,171,225,195,141,157,100,15,143,166,246,133,224,12,92,198,222]))
def request0231 : Bytes := (octets [18,59,26,50,176,152,221,17,67,73,248,181,240,150,111,27,143,93,242,124,6,197,218,191,112,193,83,42,208,22,170,37,107,188,113,245,140,197,237,198,53,240,15,100,221,77,155,91,216,183,89,80,172,102,250,9,48,92,0,136,193,18,92,136,25])
def pair0231 : Bytes × State := (request0231,reply0231)
def reply0232 : State := byteState ((octets [218,217,244,48,93,83,158,6,167,210,199,212,106,114,159,81,220,105,82,54,0,176,251,25,183,6,56,202,75,117,114,118]))
def request0232 : Bytes := (octets [18,46,192,208,188,128,27,195,137,99,203,83,159,42,160,126,251,136,115,215,145,115,130,135,142,87,86,208,144,86,175,192,38,165,254,37,205,216,171,124,203,190,199,44,175,56,167,47,185,7,54,103,88,76,94,217,15,244,2,159,189,36,12,144,158])
def pair0232 : Bytes × State := (request0232,reply0232)
def reply0233 : State := byteState ((octets [74,124,151,106,241,64,46,145,15,149,119,47,61,79,167,197,154,56,79,178,252,227,146,245,137,54,37,129,50,125,36,46]))
def request0233 : Bytes := (octets [18,254,218,139,157,205,75,224,127,6,106,49,120,81,236,108,143,225,155,120,92,81,42,246,85,201,218,68,129,95,9,108,24,195,68,70,23,25,46,231,182,246,164,114,152,157,20,104,131,43,207,183,102,9,103,35,138,37,111,31,189,163,140,254,215])
def pair0233 : Bytes × State := (request0233,reply0233)
def reply0234 : State := byteState ((octets [228,143,227,149,66,152,153,55,48,34,55,71,120,142,167,85,68,252,45,99,126,226,216,8,10,30,46,148,157,231,34,146]))
def request0234 : Bytes := (octets [18,125,140,226,5,176,92,237,32,117,246,85,24,202,195,140,10,117,227,93,1,237,119,121,254,66,103,130,123,57,200,123,187,109,153,41,30,21,100,85,181,174,6,136,78,117,167,211,86,211,126,11,87,51,176,137,196,159,251,40,123,6,82,45,109])
def pair0234 : Bytes × State := (request0234,reply0234)
def reply0235 : State := byteState ((octets [9,160,252,235,216,34,137,49,179,214,116,187,151,19,181,0,106,147,4,143,43,27,108,152,193,169,194,194,92,218,72,17]))
def request0235 : Bytes := (octets [18,155,81,233,131,117,184,176,23,139,204,108,253,55,5,115,134,22,219,65,114,10,35,240,107,48,98,78,3,180,99,126,46,77,217,112,53,241,163,56,217,30,166,255,50,57,21,14,166,154,205,104,239,67,242,134,95,122,20,185,166,112,198,17,71])
def pair0235 : Bytes × State := (request0235,reply0235)
def reply0236 : State := byteState ((octets [187,190,18,247,196,249,229,19,48,66,76,33,104,164,109,88,229,67,64,193,76,1,101,61,164,22,200,40,179,67,54,28]))
def request0236 : Bytes := (octets [18,184,101,83,135,223,208,131,156,121,61,205,39,207,213,219,66,198,81,229,160,150,171,175,146,32,86,105,182,205,141,43,243,22,137,104,98,166,140,32,247,38,213,113,141,157,218,5,1,235,192,246,201,47,3,41,219,4,56,184,19,107,78,146,198])
def pair0236 : Bytes × State := (request0236,reply0236)
def reply0237 : State := byteState ((octets [50,237,177,136,14,230,16,253,137,94,15,110,36,209,124,176,235,203,62,148,84,42,212,186,103,183,216,51,194,149,27,62]))
def request0237 : Bytes := (octets [18,68,189,212,12,168,142,163,74,105,101,105,40,78,239,17,86,171,39,72,166,152,73,235,106,253,190,218,2,229,71,69,21,253,105,209,198,4,171,82,153,145,76,248,108,220,94,132,180,25,69,168,125,51,29,34,184,250,40,251,211,19,151,103,255])
def pair0237 : Bytes × State := (request0237,reply0237)
def reply0238 : State := byteState ((octets [116,210,81,253,100,83,232,22,209,188,134,183,248,65,237,80,118,77,235,30,100,142,85,207,47,91,111,32,113,226,52,42]))
def request0238 : Bytes := (octets [18,127,70,232,31,217,94,167,195,194,98,27,80,100,127,224,56,92,108,92,111,97,234,198,242,183,163,163,221,158,72,109,184,51,116,14,220,72,37,62,224,50,223,111,245,183,28,164,252,60,206,93,220,254,239,148,43,133,28,161,22,208,56,1,228])
def pair0238 : Bytes × State := (request0238,reply0238)
def reply0239 : State := byteState ((octets [65,76,136,180,253,177,154,154,43,232,54,211,132,245,230,184,69,61,85,65,18,143,52,69,57,22,112,203,139,3,243,43]))
def request0239 : Bytes := (octets [18,48,164,93,57,192,165,42,93,108,144,236,221,186,79,130,142,2,138,193,214,224,155,17,148,22,65,21,173,198,125,34,230,131,24,251,14,249,182,95,163,196,19,204,181,222,79,236,227,253,85,67,136,65,39,200,24,234,145,67,16,198,62,71,50])
def pair0239 : Bytes × State := (request0239,reply0239)
def reply0240 : State := byteState ((octets [145,63,23,94,150,33,1,59,231,107,2,25,89,45,52,39,142,198,90,231,52,31,133,113,250,169,139,105,217,253,54,65]))
def request0240 : Bytes := (octets [18,20,7,69,64,16,96,232,149,38,166,59,159,133,105,199,144,255,194,160,202,13,41,206,33,222,3,230,143,154,217,224,158,31,28,196,163,71,146,62,212,223,47,124,55,246,160,65,230,208,48,78,9,132,59,80,137,117,222,69,194,247,14,185,12])
def pair0240 : Bytes × State := (request0240,reply0240)
def reply0241 : State := byteState ((octets [86,213,37,246,70,252,82,116,84,9,193,31,225,142,247,103,176,97,152,245,35,54,135,88,233,171,118,225,166,96,128,224]))
def request0241 : Bytes := (octets [18,162,127,98,203,0,210,242,56,157,105,136,191,95,64,93,98,144,156,112,231,51,48,127,130,74,245,83,103,40,104,187,6,17,250,113,230,137,124,110,118,65,137,254,37,238,43,129,25,71,77,154,190,150,64,115,115,17,100,196,168,15,243,134,223])
def pair0241 : Bytes × State := (request0241,reply0241)
def reply0242 : State := byteState ((octets [86,190,237,250,48,132,95,74,14,146,99,249,89,76,225,55,253,25,184,172,17,249,109,63,92,232,136,247,172,206,88,186]))
def request0242 : Bytes := (octets [18,34,78,130,48,39,26,40,153,86,174,39,101,132,200,121,193,118,242,56,194,97,148,229,245,132,58,39,186,76,146,97,201,64,26,179,254,82,122,143,84,224,53,59,110,66,141,50,232,86,241,228,160,188,205,55,28,207,180,227,100,222,215,74,109])
def pair0242 : Bytes × State := (request0242,reply0242)
def reply0243 : State := byteState ((octets [73,242,55,61,97,209,124,201,34,79,191,42,250,64,192,221,235,227,64,94,142,91,25,33,162,85,239,33,158,100,115,104]))
def request0243 : Bytes := (octets [18,93,19,204,255,206,138,31,126,14,154,117,41,74,236,62,169,248,0,133,0,35,29,71,16,85,4,27,147,159,91,26,59,163,89,93,165,182,140,137,108,160,213,156,253,141,39,50,22,157,72,197,133,1,68,90,49,118,214,77,11,60,150,167,35])
def pair0243 : Bytes × State := (request0243,reply0243)
def reply0244 : State := byteState ((octets [188,232,213,99,9,200,93,245,247,6,113,100,210,252,18,230,63,208,136,136,242,246,172,243,120,109,65,5,60,174,86,15]))
def request0244 : Bytes := (octets [18,208,240,207,163,102,192,6,48,149,102,229,199,131,189,151,160,88,109,192,165,127,56,79,180,235,196,146,77,69,102,149,29,213,21,240,1,154,113,84,154,13,68,220,74,166,49,33,127,159,104,63,213,14,23,83,32,144,108,133,119,122,4,74,166])
def pair0244 : Bytes × State := (request0244,reply0244)
def reply0245 : State := byteState ((octets [61,52,101,183,167,27,36,34,219,219,165,180,229,92,123,229,111,190,182,37,83,204,66,70,34,250,252,116,75,78,229,216]))
def request0245 : Bytes := (octets [18,98,241,31,157,177,52,150,12,74,113,157,99,207,227,140,187,1,131,7,213,255,92,212,245,162,17,101,71,207,9,1,11,166,253,105,15,71,168,179,224,255,255,72,241,50,113,254,183,48,204,108,116,8,178,227,210,85,144,161,112,43,207,127,230])
def pair0245 : Bytes × State := (request0245,reply0245)
def reply0246 : State := byteState ((octets [131,191,81,72,164,39,238,180,41,231,98,32,181,18,176,206,152,165,18,240,134,169,58,3,243,148,19,149,150,157,28,24]))
def request0246 : Bytes := AspisR1.BinMerkle32Path.nodeInput (AspisR1.OracleDecisionMultiTree.children (reply0224) (byteState segment041))
def pair0246 : Bytes × State := (request0246,reply0246)
def reply0247 : State := byteState ((octets [62,200,233,37,181,228,25,199,218,197,121,170,90,113,78,28,167,193,80,43,205,145,142,68,176,95,159,122,5,20,173,215]))
def request0247 : Bytes := (octets [18,255,89,151,245,122,205,127,46,61,92,199,3,158,48,52,111,94,167,142,223,242,251,96,182,187,216,150,237,14,181,209,98,161,252,137,9,43,73,191,9,238,107,216,158,239,216,100,218,230,0,200,11,92,15,17,189,36,216,75,186,149,88,153,214])
def pair0247 : Bytes × State := (request0247,reply0247)
def reply0248 : State := byteState ((octets [234,93,29,28,45,69,238,91,52,230,164,219,165,217,250,92,104,99,37,250,182,84,78,137,99,79,168,41,249,193,116,87]))
def request0248 : Bytes := (octets [18,222,53,95,21,45,85,155,203,140,205,146,25,23,79,189,21,36,41,31,128,60,212,57,218,130,212,37,179,193,74,149,47,58,124,6,145,33,252,37,236,44,242,184,212,99,124,239,65,236,160,47,254,213,61,202,3,173,237,42,114,154,179,125,113])
def pair0248 : Bytes × State := (request0248,reply0248)
def reply0249 : State := byteState ((octets [12,188,168,121,53,233,202,11,28,55,58,202,195,94,68,136,114,192,11,121,65,188,157,172,183,223,23,149,173,190,183,243]))
def request0249 : Bytes := (octets [18,70,241,91,144,38,188,227,83,216,207,237,219,87,52,77,90,149,16,135,252,220,41,46,142,0,174,199,227,214,238,196,207,148,6,205,105,240,193,35,64,108,29,212,99,115,25,81,5,134,208,45,148,199,109,61,89,27,45,85,99,115,3,190,71])
def pair0249 : Bytes × State := (request0249,reply0249)
def reply0250 : State := byteState ((octets [196,247,97,58,4,2,172,213,17,20,149,36,23,79,34,129,52,44,68,227,156,169,68,49,212,175,182,225,145,240,252,33]))
def request0250 : Bytes := (octets [18,4,97,8,187,133,167,29,49,8,154,198,169,145,36,222,164,184,170,87,250,152,147,15,44,55,210,205,66,211,4,230,111,189,123,222,55,190,66,29,54,195,135,186,206,74,132,228,8,218,77,174,176,101,95,95,133,12,202,69,100,238,11,214,42])
def pair0250 : Bytes × State := (request0250,reply0250)
def reply0251 : State := byteState ((octets [82,169,222,223,13,60,99,193,119,92,112,87,29,246,21,185,96,254,133,170,74,221,122,123,231,47,113,93,166,162,1,93]))
def request0251 : Bytes := (octets [18,52,129,152,112,105,174,29,80,25,71,78,195,190,40,173,93,183,213,17,133,251,169,54,106,75,190,135,35,50,56,216,135,2,137,254,208,107,92,157,52,89,147,201,192,137,66,244,4,224,151,203,171,241,15,152,154,29,185,66,33,231,41,15,65])
def pair0251 : Bytes × State := (request0251,reply0251)
def reply0252 : State := byteState ((octets [62,188,85,252,142,136,234,114,241,29,190,32,107,50,38,183,125,96,19,49,6,121,251,5,231,223,23,29,23,222,152,170]))
def request0252 : Bytes := (octets [18,8,126,80,92,62,182,233,160,86,67,133,112,3,58,9,133,238,115,91,237,64,58,162,2,255,125,143,101,148,35,10,144,129,97,1,180,27,41,144,155,52,249,61,154,211,216,43,121,59,223,73,30,60,160,165,185,88,35,186,192,41,235,188,173])
def pair0252 : Bytes × State := (request0252,reply0252)
def reply0253 : State := byteState ((octets [219,127,247,32,231,39,243,85,127,14,85,172,89,254,201,200,99,135,193,73,237,150,10,47,96,146,148,90,214,96,173,200]))
def request0253 : Bytes := (octets [18,202,178,96,204,195,54,79,44,217,66,214,206,123,110,17,98,83,254,114,117,250,176,149,44,116,70,236,143,153,16,97,164,233,213,215,172,180,132,171,145,140,224,185,15,214,46,5,34,171,225,195,141,157,100,15,143,166,246,133,224,12,92,198,222])
def pair0253 : Bytes × State := (request0253,reply0253)
def reply0254 : State := byteState ((octets [92,83,169,234,222,106,247,130,226,153,195,159,120,116,103,66,203,248,153,126,18,107,14,176,33,160,87,14,58,230,43,145]))
def request0254 : Bytes := (octets [18,239,147,203,3,215,16,101,237,211,23,49,39,194,186,62,165,144,68,15,0,248,76,94,145,56,248,205,43,23,49,228,216,218,217,244,48,93,83,158,6,167,210,199,212,106,114,159,81,220,105,82,54,0,176,251,25,183,6,56,202,75,117,114,118])
def pair0254 : Bytes × State := (request0254,reply0254)
def reply0255 : State := byteState ((octets [30,102,128,169,109,116,44,94,163,15,128,60,129,107,0,101,191,205,124,83,25,11,101,50,59,178,34,190,34,225,242,189]))
def request0255 : Bytes := (octets [18,39,84,102,67,41,172,149,100,180,45,248,246,46,91,124,0,6,174,186,37,150,79,81,244,76,158,112,14,131,109,238,93,74,124,151,106,241,64,46,145,15,149,119,47,61,79,167,197,154,56,79,178,252,227,146,245,137,54,37,129,50,125,36,46])
def pair0255 : Bytes × State := (request0255,reply0255)
def pairs07 : List (Bytes × State) := [pair0224,pair0225,pair0226,pair0227,pair0228,pair0229,pair0230,pair0231,pair0232,pair0233,pair0234,pair0235,pair0236,pair0237,pair0238,pair0239,pair0240,pair0241,pair0242,pair0243,pair0244,pair0245,pair0246,pair0247,pair0248,pair0249,pair0250,pair0251,pair0252,pair0253,pair0254,pair0255]
theorem pair0224_mem : pair0224 ∈ pairs07 := by
  unfold pairs07
  exact List.mem_cons.mpr (Or.inl rfl)
theorem pair0225_mem : pair0225 ∈ pairs07 := by
  unfold pairs07
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
theorem pair0226_mem : pair0226 ∈ pairs07 := by
  unfold pairs07
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))
theorem pair0227_mem : pair0227 ∈ pairs07 := by
  unfold pairs07
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))
theorem pair0228_mem : pair0228 ∈ pairs07 := by
  unfold pairs07
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))
theorem pair0229_mem : pair0229 ∈ pairs07 := by
  unfold pairs07
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))
theorem pair0230_mem : pair0230 ∈ pairs07 := by
  unfold pairs07
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))
theorem pair0231_mem : pair0231 ∈ pairs07 := by
  unfold pairs07
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))
theorem pair0232_mem : pair0232 ∈ pairs07 := by
  unfold pairs07
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))
theorem pair0233_mem : pair0233 ∈ pairs07 := by
  unfold pairs07
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))
theorem pair0234_mem : pair0234 ∈ pairs07 := by
  unfold pairs07
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))
theorem pair0235_mem : pair0235 ∈ pairs07 := by
  unfold pairs07
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))
theorem pair0236_mem : pair0236 ∈ pairs07 := by
  unfold pairs07
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))
theorem pair0237_mem : pair0237 ∈ pairs07 := by
  unfold pairs07
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))
theorem pair0238_mem : pair0238 ∈ pairs07 := by
  unfold pairs07
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))
theorem pair0239_mem : pair0239 ∈ pairs07 := by
  unfold pairs07
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))
theorem pair0240_mem : pair0240 ∈ pairs07 := by
  unfold pairs07
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))
theorem pair0241_mem : pair0241 ∈ pairs07 := by
  unfold pairs07
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))
theorem pair0242_mem : pair0242 ∈ pairs07 := by
  unfold pairs07
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))
theorem pair0243_mem : pair0243 ∈ pairs07 := by
  unfold pairs07
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))
theorem pair0244_mem : pair0244 ∈ pairs07 := by
  unfold pairs07
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))
theorem pair0245_mem : pair0245 ∈ pairs07 := by
  unfold pairs07
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))
theorem pair0246_mem : pair0246 ∈ pairs07 := by
  unfold pairs07
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))
theorem pair0247_mem : pair0247 ∈ pairs07 := by
  unfold pairs07
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0248_mem : pair0248 ∈ pairs07 := by
  unfold pairs07
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0249_mem : pair0249 ∈ pairs07 := by
  unfold pairs07
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0250_mem : pair0250 ∈ pairs07 := by
  unfold pairs07
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0251_mem : pair0251 ∈ pairs07 := by
  unfold pairs07
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0252_mem : pair0252 ∈ pairs07 := by
  unfold pairs07
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0253_mem : pair0253 ∈ pairs07 := by
  unfold pairs07
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0254_mem : pair0254 ∈ pairs07 := by
  unfold pairs07
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0255_mem : pair0255 ∈ pairs07 := by
  unfold pairs07
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end AspisRefine.Pinned
