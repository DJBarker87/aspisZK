import AspisPinnedProofData
import OracleDecisionMultiTree
set_option autoImplicit false
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
def reply0000 : State := byteState ((octets [95,28,0,114,82,208,87,198,210,111,89,62,58,217,31,240,251,167,26,46,231,65,134,239,15,55,184,68,92,165,182,80]))
def request0000 : Bytes := AspisR1.PublicInitFrame.frame publicBytes root
def pair0000 : Bytes × State := (request0000,reply0000)
def reply0001 : State := byteState ((octets [120,165,22,72,173,217,232,215,215,47,70,4,97,124,56,156,173,246,254,55,253,211,35,151,188,76,234,254,221,28,175,140]))
def request0001 : Bytes := bytes reply0000 ++ [0,160,0,0,0,0,0]
def pair0001 : Bytes × State := (request0001,reply0001)
def reply0002 : State := byteState ((octets [216,17,215,210,193,64,238,103,227,70,164,125,13,153,43,230,77,52,231,6,174,151,147,170,237,195,30,206,192,173,116,196]))
def request0002 : Bytes := bytes reply0001 ++ [1]
def pair0002 : Bytes × State := (request0002,reply0002)
def reply0003 : State := byteState ((octets [54,208,234,45,112,238,34,207,190,61,230,111,221,225,77,6,22,72,56,200,31,238,3,181,99,119,81,27,56,244,153,30]))
def request0003 : Bytes := bytes reply0001 ++ [2]
def pair0003 : Bytes × State := (request0003,reply0003)
def reply0004 : State := byteState ((octets [111,248,6,145,94,28,216,45,117,55,79,21,173,212,182,225,52,35,113,151,106,116,179,162,32,75,211,22,217,221,103,12]))
def request0004 : Bytes := (octets [54,208,234,45,112,238,34,207,190,61,230,111,221,225,77,6,22,72,56,200,31,238,3,181,99,119,81,27,56,244,153,30,0,161,0,0,0,0,0])
def pair0004 : Bytes × State := (request0004,reply0004)
def reply0005 : State := byteState ((octets [74,87,98,211,179,197,64,196,200,132,76,225,127,31,205,79,129,191,253,122,223,123,66,32,73,40,170,186,206,99,141,211]))
def request0005 : Bytes := (octets [111,248,6,145,94,28,216,45,117,55,79,21,173,212,182,225,52,35,113,151,106,116,179,162,32,75,211,22,217,221,103,12,1])
def pair0005 : Bytes × State := (request0005,reply0005)
def reply0006 : State := byteState ((octets [119,182,253,100,71,107,2,198,179,4,89,236,75,59,192,21,98,66,129,99,75,160,116,49,208,42,177,72,181,5,141,213]))
def request0006 : Bytes := (octets [111,248,6,145,94,28,216,45,117,55,79,21,173,212,182,225,52,35,113,151,106,116,179,162,32,75,211,22,217,221,103,12,2])
def pair0006 : Bytes × State := (request0006,reply0006)
def reply0007 : State := byteState ((octets [193,239,163,116,181,98,197,85,165,215,122,138,148,114,191,80,133,208,62,69,61,50,235,173,154,254,78,79,102,168,242,123]))
def request0007 : Bytes := (octets [119,182,253,100,71,107,2,198,179,4,89,236,75,59,192,21,98,66,129,99,75,160,116,49,208,42,177,72,181,5,141,213,0,162,1,32,0,0,0,107,89,76,24,186,198,156,47,16,46,181,8,77,176,232,40,219,76,189,70,83,165,33,238,179,38,15,94,46,254,199,112])
def pair0007 : Bytes × State := (request0007,reply0007)
def reply0008 : State := byteState ((octets [181,97,52,78,88,225,81,37,218,105,18,78,201,78,96,231,142,87,52,244,230,175,6,9,20,114,33,203,236,150,103,237]))
def request0008 : Bytes := (octets [193,239,163,116,181,98,197,85,165,215,122,138,148,114,191,80,133,208,62,69,61,50,235,173,154,254,78,79,102,168,242,123,1])
def pair0008 : Bytes × State := (request0008,reply0008)
def reply0009 : State := byteState ((octets [128,197,20,167,112,119,188,130,204,55,25,107,48,189,8,120,198,60,176,103,249,46,195,129,183,84,129,229,207,142,152,179]))
def request0009 : Bytes := (octets [193,239,163,116,181,98,197,85,165,215,122,138,148,114,191,80,133,208,62,69,61,50,235,173,154,254,78,79,102,168,242,123,2])
def pair0009 : Bytes × State := (request0009,reply0009)
def reply0010 : State := byteState ((octets [161,153,126,54,100,39,164,153,48,64,67,115,24,241,4,33,224,14,157,158,168,57,47,230,78,51,179,14,168,227,58,40]))
def request0010 : Bytes := (octets [128,197,20,167,112,119,188,130,204,55,25,107,48,189,8,120,198,60,176,103,249,46,195,129,183,84,129,229,207,142,152,179,0,163,0,0,0,0,0])
def pair0010 : Bytes × State := (request0010,reply0010)
def reply0011 : State := byteState ((octets [95,195,14,202,59,169,102,170,111,228,221,93,130,30,1,186,121,210,24,103,4,47,51,50,208,216,6,112,124,14,116,136]))
def request0011 : Bytes := (octets [161,153,126,54,100,39,164,153,48,64,67,115,24,241,4,33,224,14,157,158,168,57,47,230,78,51,179,14,168,227,58,40,1])
def pair0011 : Bytes × State := (request0011,reply0011)
def reply0012 : State := byteState ((octets [55,230,67,47,199,246,206,58,204,116,13,21,238,188,193,120,125,107,255,143,44,208,10,28,128,215,4,181,13,251,229,26]))
def request0012 : Bytes := (octets [161,153,126,54,100,39,164,153,48,64,67,115,24,241,4,33,224,14,157,158,168,57,47,230,78,51,179,14,168,227,58,40,2])
def pair0012 : Bytes × State := (request0012,reply0012)
def reply0013 : State := byteState ((octets [62,249,92,176,149,141,212,141,116,32,23,153,43,31,251,177,71,16,91,201,175,20,133,235,170,168,159,3,142,67,125,203]))
def request0013 : Bytes := (octets [55,230,67,47,199,246,206,58,204,116,13,21,238,188,193,120,125,107,255,143,44,208,10,28,128,215,4,181,13,251,229,26,0,164,0,0,0,0,0])
def pair0013 : Bytes × State := (request0013,reply0013)
def reply0014 : State := byteState ((octets [62,91,245,52,1,131,145,27,251,110,27,53,48,31,20,252,127,89,208,104,199,197,45,109,183,164,3,12,144,152,222,8]))
def request0014 : Bytes := (octets [62,249,92,176,149,141,212,141,116,32,23,153,43,31,251,177,71,16,91,201,175,20,133,235,170,168,159,3,142,67,125,203,1])
def pair0014 : Bytes × State := (request0014,reply0014)
def reply0015 : State := byteState ((octets [143,41,95,246,218,180,148,176,11,171,155,9,249,85,146,41,83,179,138,182,160,45,128,254,29,119,95,212,162,201,142,194]))
def request0015 : Bytes := (octets [62,249,92,176,149,141,212,141,116,32,23,153,43,31,251,177,71,16,91,201,175,20,133,235,170,168,159,3,142,67,125,203,2])
def pair0015 : Bytes × State := (request0015,reply0015)
def reply0016 : State := byteState ((octets [60,241,79,231,118,115,143,32,127,128,66,85,218,111,2,123,101,143,167,16,251,161,14,64,73,201,48,134,156,15,85,134]))
def request0016 : Bytes := (octets [143,41,95,246,218,180,148,176,11,171,155,9,249,85,146,41,83,179,138,182,160,45,128,254,29,119,95,212,162,201,142,194,0,165,0,0,0,0,0])
def pair0016 : Bytes × State := (request0016,reply0016)
def reply0017 : State := byteState ((octets [12,178,60,102,59,196,196,48,175,244,32,87,75,108,27,247,125,125,4,32,16,224,143,102,203,248,84,164,160,107,255,41]))
def request0017 : Bytes := (octets [60,241,79,231,118,115,143,32,127,128,66,85,218,111,2,123,101,143,167,16,251,161,14,64,73,201,48,134,156,15,85,134,1])
def pair0017 : Bytes × State := (request0017,reply0017)
def reply0018 : State := byteState ((octets [120,223,102,140,168,66,121,74,131,69,194,48,165,204,106,231,98,119,21,229,83,12,197,101,21,31,116,14,80,65,247,96]))
def request0018 : Bytes := (octets [60,241,79,231,118,115,143,32,127,128,66,85,218,111,2,123,101,143,167,16,251,161,14,64,73,201,48,134,156,15,85,134,2])
def pair0018 : Bytes × State := (request0018,reply0018)
def reply0019 : State := byteState ((octets [167,13,142,255,144,165,109,247,106,253,126,95,178,60,248,128,198,149,75,245,120,75,134,152,16,226,105,69,254,244,137,163]))
def request0019 : Bytes := (octets [120,223,102,140,168,66,121,74,131,69,194,48,165,204,106,231,98,119,21,229,83,12,197,101,21,31,116,14,80,65,247,96,0,166,0,0,0,0,0])
def pair0019 : Bytes × State := (request0019,reply0019)
def reply0020 : State := byteState ((octets [23,7,215,140,209,225,72,40,212,165,73,50,161,68,164,167,29,110,184,24,145,137,120,183,205,201,219,245,210,236,196,230]))
def request0020 : Bytes := (octets [167,13,142,255,144,165,109,247,106,253,126,95,178,60,248,128,198,149,75,245,120,75,134,152,16,226,105,69,254,244,137,163,1])
def pair0020 : Bytes × State := (request0020,reply0020)
def reply0021 : State := byteState ((octets [236,55,68,250,65,162,125,254,153,134,92,191,22,88,238,98,0,80,76,96,88,253,128,125,93,9,94,109,181,30,244,72]))
def request0021 : Bytes := (octets [167,13,142,255,144,165,109,247,106,253,126,95,178,60,248,128,198,149,75,245,120,75,134,152,16,226,105,69,254,244,137,163,2])
def pair0021 : Bytes × State := (request0021,reply0021)
def reply0022 : State := byteState ((octets [72,236,178,33,250,13,238,122,53,179,74,1,105,72,169,46,200,98,219,114,3,151,48,247,166,27,11,220,70,105,211,242]))
def request0022 : Bytes := (octets [236,55,68,250,65,162,125,254,153,134,92,191,22,88,238,98,0,80,76,96,88,253,128,125,93,9,94,109,181,30,244,72,0,167,0,0,0,0,0])
def pair0022 : Bytes × State := (request0022,reply0022)
def reply0023 : State := byteState ((octets [201,214,67,184,134,211,168,175,126,62,24,220,21,94,57,192,227,20,186,86,214,17,166,196,195,27,77,162,188,101,108,56]))
def request0023 : Bytes := (octets [72,236,178,33,250,13,238,122,53,179,74,1,105,72,169,46,200,98,219,114,3,151,48,247,166,27,11,220,70,105,211,242,1])
def pair0023 : Bytes × State := (request0023,reply0023)
def reply0024 : State := byteState ((octets [138,93,220,123,231,175,221,19,99,150,59,108,108,91,9,61,128,29,52,182,235,155,10,208,50,43,254,199,188,88,144,252]))
def request0024 : Bytes := (octets [72,236,178,33,250,13,238,122,53,179,74,1,105,72,169,46,200,98,219,114,3,151,48,247,166,27,11,220,70,105,211,242,2])
def pair0024 : Bytes × State := (request0024,reply0024)
def reply0025 : State := byteState ((octets [57,113,182,251,122,150,151,89,238,191,144,25,109,83,254,9,36,96,133,201,146,166,239,148,123,234,76,114,141,39,93,121]))
def request0025 : Bytes := (octets [138,93,220,123,231,175,221,19,99,150,59,108,108,91,9,61,128,29,52,182,235,155,10,208,50,43,254,199,188,88,144,252,0,168,0,0,0,0,0])
def pair0025 : Bytes × State := (request0025,reply0025)
def reply0026 : State := byteState ((octets [160,110,253,27,17,216,160,187,103,22,44,208,9,134,185,84,209,139,229,103,124,228,81,154,9,59,98,230,61,33,112,120]))
def request0026 : Bytes := (octets [57,113,182,251,122,150,151,89,238,191,144,25,109,83,254,9,36,96,133,201,146,166,239,148,123,234,76,114,141,39,93,121,1])
def pair0026 : Bytes × State := (request0026,reply0026)
def reply0027 : State := byteState ((octets [31,82,98,31,219,191,191,109,43,51,26,200,203,9,84,154,149,52,121,159,210,71,243,55,42,131,118,77,2,131,2,202]))
def request0027 : Bytes := (octets [57,113,182,251,122,150,151,89,238,191,144,25,109,83,254,9,36,96,133,201,146,166,239,148,123,234,76,114,141,39,93,121,2])
def pair0027 : Bytes × State := (request0027,reply0027)
def reply0028 : State := byteState ((octets [126,221,68,178,96,25,83,3,22,86,233,23,212,89,85,223,10,33,167,53,32,143,24,138,148,133,82,131,247,96,217,61]))
def request0028 : Bytes := (octets [31,82,98,31,219,191,191,109,43,51,26,200,203,9,84,154,149,52,121,159,210,71,243,55,42,131,118,77,2,131,2,202,0,169,0,0,0,0,0])
def pair0028 : Bytes × State := (request0028,reply0028)
def reply0029 : State := byteState ((octets [162,203,237,170,23,203,3,132,178,142,31,133,6,145,18,185,5,156,106,181,179,75,223,198,120,93,125,67,20,128,123,63]))
def request0029 : Bytes := (octets [126,221,68,178,96,25,83,3,22,86,233,23,212,89,85,223,10,33,167,53,32,143,24,138,148,133,82,131,247,96,217,61,1])
def pair0029 : Bytes × State := (request0029,reply0029)
def reply0030 : State := byteState ((octets [235,101,199,18,130,1,2,72,178,14,114,90,198,166,182,168,251,98,89,170,50,194,175,3,61,70,68,241,22,143,93,219]))
def request0030 : Bytes := (octets [126,221,68,178,96,25,83,3,22,86,233,23,212,89,85,223,10,33,167,53,32,143,24,138,148,133,82,131,247,96,217,61,2])
def pair0030 : Bytes × State := (request0030,reply0030)
def reply0031 : State := byteState ((octets [253,6,212,59,55,174,62,79,127,84,76,197,116,228,55,73,185,199,28,49,251,219,105,153,85,183,22,192,37,133,39,178]))
def request0031 : Bytes := (octets [235,101,199,18,130,1,2,72,178,14,114,90,198,166,182,168,251,98,89,170,50,194,175,3,61,70,68,241,22,143,93,219,0,170,0,0,0,0,0])
def pair0031 : Bytes × State := (request0031,reply0031)
def pairs00 : List (Bytes × State) := [pair0000,pair0001,pair0002,pair0003,pair0004,pair0005,pair0006,pair0007,pair0008,pair0009,pair0010,pair0011,pair0012,pair0013,pair0014,pair0015,pair0016,pair0017,pair0018,pair0019,pair0020,pair0021,pair0022,pair0023,pair0024,pair0025,pair0026,pair0027,pair0028,pair0029,pair0030,pair0031]
theorem pair0000_mem : pair0000 ∈ pairs00 := by
  unfold pairs00
  exact List.mem_cons.mpr (Or.inl rfl)
theorem pair0001_mem : pair0001 ∈ pairs00 := by
  unfold pairs00
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
theorem pair0002_mem : pair0002 ∈ pairs00 := by
  unfold pairs00
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))
theorem pair0003_mem : pair0003 ∈ pairs00 := by
  unfold pairs00
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))
theorem pair0004_mem : pair0004 ∈ pairs00 := by
  unfold pairs00
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))
theorem pair0005_mem : pair0005 ∈ pairs00 := by
  unfold pairs00
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))
theorem pair0006_mem : pair0006 ∈ pairs00 := by
  unfold pairs00
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))
theorem pair0007_mem : pair0007 ∈ pairs00 := by
  unfold pairs00
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))
theorem pair0008_mem : pair0008 ∈ pairs00 := by
  unfold pairs00
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))
theorem pair0009_mem : pair0009 ∈ pairs00 := by
  unfold pairs00
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))
theorem pair0010_mem : pair0010 ∈ pairs00 := by
  unfold pairs00
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))
theorem pair0011_mem : pair0011 ∈ pairs00 := by
  unfold pairs00
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))
theorem pair0012_mem : pair0012 ∈ pairs00 := by
  unfold pairs00
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))
theorem pair0013_mem : pair0013 ∈ pairs00 := by
  unfold pairs00
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))
theorem pair0014_mem : pair0014 ∈ pairs00 := by
  unfold pairs00
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))
theorem pair0015_mem : pair0015 ∈ pairs00 := by
  unfold pairs00
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))
theorem pair0016_mem : pair0016 ∈ pairs00 := by
  unfold pairs00
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))
theorem pair0017_mem : pair0017 ∈ pairs00 := by
  unfold pairs00
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))
theorem pair0018_mem : pair0018 ∈ pairs00 := by
  unfold pairs00
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))
theorem pair0019_mem : pair0019 ∈ pairs00 := by
  unfold pairs00
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))
theorem pair0020_mem : pair0020 ∈ pairs00 := by
  unfold pairs00
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))
theorem pair0021_mem : pair0021 ∈ pairs00 := by
  unfold pairs00
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))
theorem pair0022_mem : pair0022 ∈ pairs00 := by
  unfold pairs00
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))
theorem pair0023_mem : pair0023 ∈ pairs00 := by
  unfold pairs00
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0024_mem : pair0024 ∈ pairs00 := by
  unfold pairs00
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0025_mem : pair0025 ∈ pairs00 := by
  unfold pairs00
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0026_mem : pair0026 ∈ pairs00 := by
  unfold pairs00
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0027_mem : pair0027 ∈ pairs00 := by
  unfold pairs00
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0028_mem : pair0028 ∈ pairs00 := by
  unfold pairs00
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0029_mem : pair0029 ∈ pairs00 := by
  unfold pairs00
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0030_mem : pair0030 ∈ pairs00 := by
  unfold pairs00
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0031_mem : pair0031 ∈ pairs00 := by
  unfold pairs00
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end AspisRefine.Pinned
