import AspisPinnedPairs10
import OracleDecisionMultiTree
set_option autoImplicit false
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
def reply0352 : State := byteState ((octets [0,170,239,184,36,31,246,20,116,171,164,173,173,59,5,178,199,230,218,128,183,112,62,238,162,207,178,232,179,238,217,31]))
def request0352 : Bytes := (octets [18,24,145,225,190,126,54,181,172,84,132,48,135,163,247,87,231,35,180,40,222,75,118,22,99,116,138,81,41,123,183,153,27,202,144,166,78,17,41,157,199,95,34,154,93,252,114,166,135,7,43,97,69,76,255,246,103,209,117,120,162,241,137,148,79])
def pair0352 : Bytes × State := (request0352,reply0352)
def reply0353 : State := byteState ((octets [27,155,213,118,180,10,224,52,40,226,61,9,213,29,83,148,59,8,205,18,54,102,150,247,215,72,54,82,111,88,203,55]))
def request0353 : Bytes := (octets [18,240,166,76,13,226,202,35,96,94,175,61,102,66,50,1,29,12,137,148,168,66,10,10,145,20,241,90,11,118,45,46,78,86,44,10,173,140,25,109,36,175,6,223,163,159,124,25,221,74,79,160,113,117,179,150,207,123,231,19,186,236,50,44,203])
def pair0353 : Bytes × State := (request0353,reply0353)
def reply0354 : State := byteState ((octets [20,218,87,45,109,242,56,178,168,106,168,222,26,100,221,40,233,56,90,20,134,153,185,103,177,66,197,150,240,55,17,201]))
def request0354 : Bytes := (octets [18,64,231,108,112,219,152,4,92,90,186,60,4,63,190,16,26,175,109,24,193,231,76,12,11,4,213,133,89,80,58,128,229,149,41,86,16,202,161,97,163,21,222,130,67,119,251,249,182,254,98,128,99,32,92,245,102,194,128,170,255,131,29,52,129])
def pair0354 : Bytes × State := (request0354,reply0354)
def reply0355 : State := byteState ((octets [125,139,212,37,68,202,218,63,236,112,66,153,141,90,245,159,121,40,85,225,125,43,220,73,8,96,181,40,116,185,160,133]))
def request0355 : Bytes := (octets [18,88,147,254,57,129,122,5,82,60,121,116,197,155,181,42,108,47,172,32,130,96,17,240,144,39,41,147,147,218,81,41,176,117,157,160,90,39,192,166,207,151,225,53,71,113,204,220,141,233,141,226,196,6,221,72,52,180,28,144,247,128,220,97,146])
def pair0355 : Bytes × State := (request0355,reply0355)
def reply0356 : State := byteState ((octets [1,212,138,8,98,241,142,69,86,17,183,67,181,159,187,221,42,134,30,164,37,11,73,48,152,179,236,190,163,157,189,32]))
def request0356 : Bytes := AspisR1.BinMerkle32Path.nodeInput (AspisR1.OracleDecisionMultiTree.children (byteState segment051) (reply0334))
def pair0356 : Bytes × State := (request0356,reply0356)
def reply0357 : State := byteState ((octets [157,118,27,12,191,96,157,185,96,126,82,104,187,1,84,69,249,122,41,22,170,207,162,239,181,93,151,48,184,57,22,38]))
def request0357 : Bytes := (octets [18,220,4,39,198,106,87,206,213,218,116,227,42,63,50,50,100,189,184,249,49,232,155,176,75,114,118,134,121,111,42,23,100,220,240,94,69,132,71,190,175,149,28,198,175,97,215,184,13,160,153,86,34,231,128,233,34,142,162,252,90,104,224,42,166])
def pair0357 : Bytes × State := (request0357,reply0357)
def reply0358 : State := byteState ((octets [109,0,237,150,229,22,214,116,106,248,197,175,11,81,113,97,11,92,65,160,96,167,127,246,217,213,21,24,107,20,196,254]))
def request0358 : Bytes := (octets [18,212,88,168,13,126,20,144,144,145,239,105,242,8,59,251,68,247,255,69,125,111,155,57,6,119,99,97,176,166,127,173,27,216,60,9,86,224,31,223,166,165,94,44,194,147,111,88,207,151,186,118,226,210,252,133,224,189,99,126,206,199,240,50,50])
def pair0358 : Bytes × State := (request0358,reply0358)
def reply0359 : State := byteState ((octets [83,43,56,79,239,65,61,133,60,192,248,42,224,151,174,63,91,145,51,55,194,192,105,86,19,124,191,55,203,111,199,254]))
def request0359 : Bytes := (octets [18,140,156,149,53,99,219,26,73,51,91,56,199,28,241,67,143,167,155,108,65,135,93,72,172,109,46,186,172,45,180,184,100,67,106,199,228,100,11,7,181,66,53,117,87,103,156,214,172,230,107,24,64,70,114,18,193,26,89,178,148,18,65,220,87])
def pair0359 : Bytes × State := (request0359,reply0359)
def reply0360 : State := byteState ((octets [166,215,146,18,164,22,81,53,221,229,140,56,196,44,107,33,241,10,119,162,161,73,223,12,201,149,157,131,195,134,240,68]))
def request0360 : Bytes := (octets [18,199,59,111,47,100,194,222,153,207,108,169,27,249,223,110,236,66,56,114,187,38,40,155,248,195,137,133,121,20,17,145,191,178,149,210,94,75,82,240,51,243,207,230,11,236,202,129,96,25,249,154,61,103,199,226,10,213,167,35,111,141,196,50,234])
def pair0360 : Bytes × State := (request0360,reply0360)
def reply0361 : State := byteState ((octets [168,33,174,231,76,168,94,43,243,80,216,128,190,233,252,30,48,213,212,81,39,171,39,176,177,245,82,54,171,62,136,7]))
def request0361 : Bytes := (octets [18,213,78,226,135,21,166,180,74,131,32,217,37,122,86,93,102,229,224,165,118,180,73,105,203,192,194,214,161,14,85,51,70,11,225,11,72,23,185,137,67,61,129,194,252,18,8,216,62,73,109,49,211,110,105,167,87,208,8,85,69,51,112,135,75])
def pair0361 : Bytes × State := (request0361,reply0361)
def reply0362 : State := byteState ((octets [120,173,151,238,53,159,28,203,193,235,77,185,217,231,248,104,95,171,136,254,149,96,159,60,234,44,148,204,99,232,49,193]))
def request0362 : Bytes := (octets [18,185,226,25,170,185,23,194,138,5,129,47,153,209,122,28,9,241,68,160,251,246,238,116,81,69,22,81,28,22,163,166,238,169,41,90,196,46,91,172,16,101,42,66,146,223,91,204,102,143,204,13,164,15,177,215,196,253,135,131,155,131,229,251,192])
def pair0362 : Bytes × State := (request0362,reply0362)
def reply0363 : State := byteState ((octets [35,139,80,8,109,49,212,149,48,144,106,116,16,67,18,23,24,216,110,202,227,0,66,114,97,207,220,241,36,104,1,5]))
def request0363 : Bytes := (octets [18,116,189,159,135,7,17,196,58,5,240,124,120,131,195,213,5,147,195,152,157,196,37,5,115,138,201,25,37,118,223,155,92,252,80,64,87,157,5,234,18,101,198,164,234,245,217,200,147,128,215,103,111,233,48,9,33,123,40,71,234,76,75,157,232])
def pair0363 : Bytes × State := (request0363,reply0363)
def reply0364 : State := byteState ((octets [143,152,3,41,150,226,24,255,220,69,239,138,179,140,238,63,191,121,16,64,20,14,8,99,209,211,25,210,254,106,72,163]))
def request0364 : Bytes := (octets [18,235,177,248,212,79,124,132,253,70,238,185,68,21,46,231,46,219,83,165,56,100,135,28,151,231,218,140,28,42,183,139,174,141,194,83,246,179,215,26,68,114,159,210,8,226,86,249,216,173,118,242,229,54,80,18,53,70,175,190,240,185,86,151,105])
def pair0364 : Bytes × State := (request0364,reply0364)
def reply0365 : State := byteState ((octets [18,194,95,168,38,83,185,102,74,127,22,124,103,226,3,75,76,125,172,85,140,14,143,226,69,237,79,38,6,101,198,98]))
def request0365 : Bytes := (octets [18,215,157,133,118,187,191,89,209,239,121,33,90,232,49,230,40,153,134,133,4,234,186,227,38,161,86,170,101,38,235,27,89,189,155,37,85,189,117,255,198,179,112,164,99,21,90,179,242,184,85,128,220,65,96,181,190,243,139,43,226,171,88,80,65])
def pair0365 : Bytes × State := (request0365,reply0365)
def reply0366 : State := byteState ((octets [163,49,170,191,164,44,108,136,61,150,94,126,69,34,16,177,151,148,195,171,181,252,19,156,92,144,5,20,172,251,70,71]))
def request0366 : Bytes := (octets [18,44,178,140,102,240,0,185,161,50,248,51,158,156,163,118,161,165,65,62,200,54,146,2,234,137,104,80,189,133,82,145,34,34,249,191,237,237,60,214,129,66,28,184,50,39,34,22,247,227,99,229,213,196,127,120,202,40,5,1,194,246,116,155,38])
def pair0366 : Bytes × State := (request0366,reply0366)
def reply0367 : State := byteState ((octets [104,166,247,102,57,136,255,145,224,190,187,216,176,58,156,131,136,0,220,208,15,229,121,234,35,119,21,255,55,56,0,147]))
def request0367 : Bytes := (octets [18,15,1,201,8,196,99,121,137,181,220,61,40,5,132,162,214,3,56,41,247,63,107,249,49,184,21,149,83,226,40,168,251,16,162,22,11,115,97,89,123,67,66,163,18,21,191,2,59,232,179,244,87,115,37,230,176,222,161,147,77,33,133,236,189])
def pair0367 : Bytes × State := (request0367,reply0367)
def reply0368 : State := byteState ((octets [235,241,228,200,90,99,118,194,14,95,250,169,95,135,200,30,112,94,223,34,148,241,48,33,83,170,213,46,224,180,62,60]))
def request0368 : Bytes := (octets [18,47,165,99,119,78,123,78,81,223,119,53,95,87,92,81,185,136,130,221,248,9,138,110,76,231,188,167,215,134,188,99,67,239,191,39,29,84,1,137,87,15,106,114,223,135,222,229,103,77,109,153,8,228,105,234,143,176,107,164,7,10,32,52,69])
def pair0368 : Bytes × State := (request0368,reply0368)
def reply0369 : State := byteState ((octets [64,49,101,227,183,57,231,119,215,228,194,189,86,12,41,250,96,5,73,109,151,94,47,223,177,249,204,147,191,197,219,88]))
def request0369 : Bytes := (octets [18,134,149,166,133,76,51,116,124,250,83,41,154,1,17,150,179,5,97,245,243,209,41,155,175,183,22,51,182,18,105,254,17,97,135,112,6,21,162,237,93,215,183,75,114,109,91,139,167,157,58,40,164,240,6,96,124,153,48,130,78,218,132,189,15])
def pair0369 : Bytes × State := (request0369,reply0369)
def reply0370 : State := byteState ((octets [29,212,85,47,226,31,106,170,75,83,108,232,8,212,68,12,136,240,244,104,46,221,152,28,38,230,23,97,242,22,246,73]))
def request0370 : Bytes := (octets [18,11,161,156,75,102,228,36,60,130,116,100,193,185,121,204,148,135,198,160,31,160,146,26,12,90,232,52,145,239,214,159,198,141,36,215,132,89,39,170,255,178,199,114,6,12,169,77,239,206,251,52,226,112,213,87,214,227,253,47,101,30,86,156,140])
def pair0370 : Bytes × State := (request0370,reply0370)
def reply0371 : State := byteState ((octets [189,165,93,216,96,187,53,137,28,95,242,56,229,232,51,154,200,178,73,37,71,206,39,88,49,35,159,137,75,50,107,28]))
def request0371 : Bytes := (octets [18,221,223,115,94,67,58,94,155,131,200,118,23,68,191,174,57,79,196,203,234,75,54,139,194,120,103,46,53,128,225,143,18,70,188,2,198,117,183,139,117,38,61,136,155,14,154,170,128,203,126,76,19,128,55,196,87,171,45,66,199,92,54,220,57])
def pair0371 : Bytes × State := (request0371,reply0371)
def reply0372 : State := byteState ((octets [85,173,153,35,117,241,217,140,216,151,193,122,156,112,31,30,129,228,26,247,250,51,147,136,49,94,56,174,46,37,93,177]))
def request0372 : Bytes := (octets [18,106,9,1,152,149,170,47,65,14,68,213,191,152,2,110,152,210,226,204,225,158,32,29,193,207,20,38,245,59,4,64,102,188,168,191,181,77,94,62,236,61,242,118,205,12,95,53,15,213,214,149,100,168,237,173,246,252,139,2,137,46,185,24,126])
def pair0372 : Bytes × State := (request0372,reply0372)
def reply0373 : State := byteState ((octets [73,100,40,2,251,167,130,190,228,140,197,132,42,91,213,120,187,97,214,37,199,230,242,243,88,234,42,22,77,50,80,221]))
def request0373 : Bytes := (octets [18,103,154,239,37,131,215,178,31,184,129,241,163,11,135,19,182,232,199,102,104,220,200,180,191,255,188,231,243,190,80,46,107,171,136,11,111,4,231,171,214,23,203,84,74,45,105,254,169,62,8,19,35,201,198,56,248,241,253,227,216,183,73,101,110])
def pair0373 : Bytes × State := (request0373,reply0373)
def reply0374 : State := byteState ((octets [156,25,243,187,229,216,35,170,72,253,39,77,84,130,82,47,230,95,63,125,183,7,232,7,6,174,111,153,20,165,214,37]))
def request0374 : Bytes := (octets [18,133,136,148,229,105,71,214,106,240,133,11,152,189,122,109,252,58,171,156,18,221,247,92,127,61,183,155,83,221,48,247,34,0,170,239,184,36,31,246,20,116,171,164,173,173,59,5,178,199,230,218,128,183,112,62,238,162,207,178,232,179,238,217,31])
def pair0374 : Bytes × State := (request0374,reply0374)
def reply0375 : State := byteState ((octets [166,195,35,245,80,246,201,219,123,153,68,117,51,6,7,205,140,209,39,25,81,140,42,0,40,212,99,191,247,9,233,240]))
def request0375 : Bytes := (octets [18,226,116,153,39,239,217,133,155,92,204,18,165,62,92,155,196,145,244,159,189,81,105,117,160,115,43,164,26,252,27,218,227,27,155,213,118,180,10,224,52,40,226,61,9,213,29,83,148,59,8,205,18,54,102,150,247,215,72,54,82,111,88,203,55])
def pair0375 : Bytes × State := (request0375,reply0375)
def reply0376 : State := byteState ((octets [32,93,191,125,210,49,248,19,165,234,248,44,130,9,139,113,5,165,148,15,228,106,242,118,113,215,146,98,47,16,151,98]))
def request0376 : Bytes := (octets [18,20,218,87,45,109,242,56,178,168,106,168,222,26,100,221,40,233,56,90,20,134,153,185,103,177,66,197,150,240,55,17,201,125,139,212,37,68,202,218,63,236,112,66,153,141,90,245,159,121,40,85,225,125,43,220,73,8,96,181,40,116,185,160,133])
def pair0376 : Bytes × State := (request0376,reply0376)
def reply0377 : State := byteState ((octets [122,186,246,209,232,116,38,105,180,254,152,31,7,76,90,55,108,215,65,229,123,189,91,155,109,91,34,47,142,35,60,141]))
def request0377 : Bytes := AspisR1.BinMerkle32Path.nodeInput (AspisR1.OracleDecisionMultiTree.children (byteState segment053) (reply0356))
def pair0377 : Bytes × State := (request0377,reply0377)
def reply0378 : State := byteState ((octets [163,111,227,236,34,211,220,144,0,85,26,188,0,181,182,103,95,165,218,115,181,173,234,235,72,159,250,166,224,1,169,33]))
def request0378 : Bytes := (octets [18,157,118,27,12,191,96,157,185,96,126,82,104,187,1,84,69,249,122,41,22,170,207,162,239,181,93,151,48,184,57,22,38,179,148,167,5,234,97,221,151,192,57,80,80,103,166,235,77,176,28,115,170,10,113,32,55,191,90,238,227,121,73,147,175])
def pair0378 : Bytes × State := (request0378,reply0378)
def reply0379 : State := byteState ((octets [215,191,47,196,59,92,95,128,119,193,225,251,55,93,248,94,246,172,238,125,67,73,42,44,135,196,212,243,65,44,109,156]))
def request0379 : Bytes := (octets [18,109,0,237,150,229,22,214,116,106,248,197,175,11,81,113,97,11,92,65,160,96,167,127,246,217,213,21,24,107,20,196,254,87,233,140,124,155,37,122,210,110,187,10,138,97,72,64,84,214,167,171,78,20,255,248,202,168,127,1,224,164,14,93,61])
def pair0379 : Bytes × State := (request0379,reply0379)
def reply0380 : State := byteState ((octets [101,66,37,77,226,251,41,154,119,160,228,126,203,201,99,26,209,63,110,9,81,52,141,229,90,9,8,215,153,236,199,114]))
def request0380 : Bytes := (octets [18,118,9,202,237,74,71,8,128,233,110,20,129,251,249,90,40,81,42,63,83,96,214,49,26,116,109,74,168,114,180,46,242,83,43,56,79,239,65,61,133,60,192,248,42,224,151,174,63,91,145,51,55,194,192,105,86,19,124,191,55,203,111,199,254])
def pair0380 : Bytes × State := (request0380,reply0380)
def reply0381 : State := byteState ((octets [60,91,68,137,39,1,90,48,118,162,205,51,71,139,152,43,213,56,93,207,157,154,123,208,13,207,103,206,44,69,14,205]))
def request0381 : Bytes := (octets [18,235,198,151,195,106,165,228,133,87,150,149,240,24,149,215,128,226,18,235,130,14,160,12,116,108,185,229,66,184,221,126,207,166,215,146,18,164,22,81,53,221,229,140,56,196,44,107,33,241,10,119,162,161,73,223,12,201,149,157,131,195,134,240,68])
def pair0381 : Bytes × State := (request0381,reply0381)
def reply0382 : State := byteState ((octets [111,173,107,154,90,107,228,35,201,173,167,103,37,82,65,254,201,189,251,98,217,36,21,107,14,198,234,12,57,194,115,2]))
def request0382 : Bytes := (octets [18,55,163,126,121,51,60,14,40,91,89,21,62,252,0,97,123,227,202,113,115,16,80,212,152,140,211,10,193,33,255,123,15,168,33,174,231,76,168,94,43,243,80,216,128,190,233,252,30,48,213,212,81,39,171,39,176,177,245,82,54,171,62,136,7])
def pair0382 : Bytes × State := (request0382,reply0382)
def reply0383 : State := byteState ((octets [147,128,70,209,193,43,190,73,205,253,63,141,237,182,248,40,159,147,179,36,214,85,228,70,75,173,20,19,75,50,131,37]))
def request0383 : Bytes := (octets [18,67,74,92,227,115,190,222,195,70,86,42,208,199,106,38,205,233,48,136,90,137,162,168,125,122,77,216,48,175,129,187,28,120,173,151,238,53,159,28,203,193,235,77,185,217,231,248,104,95,171,136,254,149,96,159,60,234,44,148,204,99,232,49,193])
def pair0383 : Bytes × State := (request0383,reply0383)
def pairs11 : List (Bytes × State) := [pair0352,pair0353,pair0354,pair0355,pair0356,pair0357,pair0358,pair0359,pair0360,pair0361,pair0362,pair0363,pair0364,pair0365,pair0366,pair0367,pair0368,pair0369,pair0370,pair0371,pair0372,pair0373,pair0374,pair0375,pair0376,pair0377,pair0378,pair0379,pair0380,pair0381,pair0382,pair0383]
theorem pair0352_mem : pair0352 ∈ pairs11 := by
  unfold pairs11
  exact List.mem_cons.mpr (Or.inl rfl)
theorem pair0353_mem : pair0353 ∈ pairs11 := by
  unfold pairs11
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
theorem pair0354_mem : pair0354 ∈ pairs11 := by
  unfold pairs11
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))
theorem pair0355_mem : pair0355 ∈ pairs11 := by
  unfold pairs11
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))
theorem pair0356_mem : pair0356 ∈ pairs11 := by
  unfold pairs11
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))
theorem pair0357_mem : pair0357 ∈ pairs11 := by
  unfold pairs11
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))
theorem pair0358_mem : pair0358 ∈ pairs11 := by
  unfold pairs11
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))
theorem pair0359_mem : pair0359 ∈ pairs11 := by
  unfold pairs11
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))
theorem pair0360_mem : pair0360 ∈ pairs11 := by
  unfold pairs11
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))
theorem pair0361_mem : pair0361 ∈ pairs11 := by
  unfold pairs11
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))
theorem pair0362_mem : pair0362 ∈ pairs11 := by
  unfold pairs11
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))
theorem pair0363_mem : pair0363 ∈ pairs11 := by
  unfold pairs11
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))
theorem pair0364_mem : pair0364 ∈ pairs11 := by
  unfold pairs11
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))
theorem pair0365_mem : pair0365 ∈ pairs11 := by
  unfold pairs11
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))
theorem pair0366_mem : pair0366 ∈ pairs11 := by
  unfold pairs11
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))
theorem pair0367_mem : pair0367 ∈ pairs11 := by
  unfold pairs11
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))
theorem pair0368_mem : pair0368 ∈ pairs11 := by
  unfold pairs11
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))
theorem pair0369_mem : pair0369 ∈ pairs11 := by
  unfold pairs11
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))
theorem pair0370_mem : pair0370 ∈ pairs11 := by
  unfold pairs11
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))
theorem pair0371_mem : pair0371 ∈ pairs11 := by
  unfold pairs11
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))
theorem pair0372_mem : pair0372 ∈ pairs11 := by
  unfold pairs11
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))
theorem pair0373_mem : pair0373 ∈ pairs11 := by
  unfold pairs11
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))
theorem pair0374_mem : pair0374 ∈ pairs11 := by
  unfold pairs11
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))
theorem pair0375_mem : pair0375 ∈ pairs11 := by
  unfold pairs11
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0376_mem : pair0376 ∈ pairs11 := by
  unfold pairs11
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0377_mem : pair0377 ∈ pairs11 := by
  unfold pairs11
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0378_mem : pair0378 ∈ pairs11 := by
  unfold pairs11
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0379_mem : pair0379 ∈ pairs11 := by
  unfold pairs11
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0380_mem : pair0380 ∈ pairs11 := by
  unfold pairs11
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0381_mem : pair0381 ∈ pairs11 := by
  unfold pairs11
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0382_mem : pair0382 ∈ pairs11 := by
  unfold pairs11
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0383_mem : pair0383 ∈ pairs11 := by
  unfold pairs11
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end AspisRefine.Pinned
