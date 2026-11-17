import AspisPinnedPairs31
import OracleDecisionMultiTree
set_option autoImplicit false
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
def reply1024 : State := byteState ((octets [173,13,163,230,3,60,208,127,224,150,225,40,240,192,69,153,109,131,83,19,78,88,106,135,115,252,42,178,13,91,162,252]))
def request1024 : Bytes := (octets [18,113,14,44,58,19,42,153,33,151,84,238,127,136,82,43,166,142,5,172,171,182,121,51,71,223,66,140,87,209,18,15,26,125,36,56,212,219,51,217,177,53,178,131,42,36,238,1,192,152,162,212,194,108,100,159,240,151,90,154,254,213,83,203,251])
def pair1024 : Bytes × State := (request1024,reply1024)
def reply1025 : State := byteState ((octets [66,7,186,58,5,233,231,90,105,188,201,197,184,145,142,192,110,168,151,234,196,111,30,108,202,219,43,25,27,168,142,187]))
def request1025 : Bytes := (octets [18,183,86,205,226,65,76,182,206,91,52,254,222,77,19,27,7,41,172,167,215,243,150,39,54,185,88,233,49,75,87,250,194,3,151,154,197,126,196,1,150,155,253,55,71,165,232,18,207,163,24,78,168,3,24,111,77,32,107,66,227,7,117,87,37])
def pair1025 : Bytes × State := (request1025,reply1025)
def reply1026 : State := byteState ((octets [157,157,33,7,126,35,181,35,194,171,146,131,210,170,130,72,107,160,181,57,116,59,100,61,75,85,190,243,48,225,150,16]))
def request1026 : Bytes := (octets [18,162,54,214,132,12,254,154,119,16,8,10,123,63,109,32,27,231,99,69,253,123,3,196,226,64,159,191,164,112,201,240,215,209,108,140,195,201,235,95,180,38,118,206,153,107,131,115,112,192,21,133,72,194,33,98,150,226,194,7,49,162,99,7,214])
def pair1026 : Bytes × State := (request1026,reply1026)
def reply1027 : State := byteState ((octets [124,135,53,26,172,0,147,251,235,125,233,104,139,175,0,228,112,129,29,180,219,205,53,202,231,8,154,175,119,144,96,54]))
def request1027 : Bytes := (octets [18,121,252,221,69,211,214,240,100,60,100,136,218,12,181,11,40,90,97,154,55,14,219,245,54,88,109,32,42,91,75,65,166,184,94,126,92,172,193,212,78,15,10,23,178,255,201,171,17,118,252,84,109,190,118,112,186,110,183,221,142,90,56,104,110])
def pair1027 : Bytes × State := (request1027,reply1027)
def reply1028 : State := byteState ((octets [100,94,231,169,63,215,63,108,86,17,50,101,220,42,127,200,4,39,57,110,45,21,147,51,164,116,242,15,226,81,252,122]))
def request1028 : Bytes := (octets [18,7,237,197,126,60,142,8,182,133,98,15,36,89,189,243,7,86,113,187,139,116,120,21,208,145,207,201,199,112,81,61,125,96,55,116,92,133,217,95,18,190,126,63,9,163,214,207,120,193,200,161,185,81,50,160,3,170,78,127,190,139,140,156,238])
def pair1028 : Bytes × State := (request1028,reply1028)
def reply1029 : State := byteState ((octets [149,170,223,137,55,218,112,220,0,171,223,34,192,79,39,70,170,236,77,234,156,37,5,61,120,69,168,225,208,46,210,104]))
def request1029 : Bytes := (octets [18,122,14,14,29,154,10,42,8,46,124,63,161,20,8,62,56,66,216,185,82,23,17,12,216,51,165,118,106,3,148,111,85,226,127,52,234,229,62,251,108,9,15,15,250,245,203,145,166,85,209,23,89,62,69,106,97,94,183,89,6,12,54,70,183])
def pair1029 : Bytes × State := (request1029,reply1029)
def reply1030 : State := byteState ((octets [232,46,225,174,226,224,163,228,215,3,64,139,216,147,235,88,29,111,30,19,159,86,150,62,241,33,97,186,181,228,62,22]))
def request1030 : Bytes := (octets [18,108,116,22,88,159,73,139,29,229,186,63,136,9,19,113,89,113,75,205,44,131,222,124,206,71,168,119,100,186,5,160,96,54,198,153,17,162,71,45,220,162,108,97,190,100,143,27,162,253,62,228,31,222,125,146,166,73,238,230,116,53,23,204,93])
def pair1030 : Bytes × State := (request1030,reply1030)
def reply1031 : State := byteState ((octets [101,102,196,35,240,152,133,104,244,140,124,50,233,90,246,196,101,111,178,63,21,45,221,177,190,35,118,6,154,207,119,220]))
def request1031 : Bytes := (octets [18,65,103,43,27,107,65,65,178,26,20,213,125,165,116,89,25,104,116,94,112,20,243,58,152,243,200,47,138,84,56,247,214,99,130,219,61,35,70,211,155,184,245,77,212,108,131,25,72,212,255,245,243,74,61,166,196,200,35,10,162,184,140,96,135])
def pair1031 : Bytes × State := (request1031,reply1031)
def reply1032 : State := byteState ((octets [161,61,236,150,226,124,37,5,27,33,155,80,151,106,181,73,115,44,107,155,150,206,189,105,206,23,141,2,146,34,148,156]))
def request1032 : Bytes := (octets [18,67,204,91,230,214,57,188,97,109,194,211,179,133,18,222,250,71,4,75,29,119,94,217,46,11,53,164,155,209,121,170,236,32,235,240,189,13,252,175,153,206,103,22,177,139,81,185,56,232,247,209,123,99,151,97,43,44,95,148,191,189,182,184,56])
def pair1032 : Bytes × State := (request1032,reply1032)
def reply1033 : State := byteState ((octets [54,195,195,86,154,84,195,144,111,245,32,155,172,236,239,3,4,59,158,134,134,246,161,49,65,72,221,195,123,97,27,40]))
def request1033 : Bytes := (octets [18,105,57,248,103,63,130,68,220,188,64,101,129,179,94,8,157,251,74,248,82,83,33,203,216,64,123,98,45,141,155,142,75,0,240,100,29,123,8,196,171,55,23,138,217,176,140,197,194,213,95,149,58,189,142,232,110,152,230,192,218,66,30,86,2])
def pair1033 : Bytes × State := (request1033,reply1033)
def reply1034 : State := byteState ((octets [183,242,70,22,21,35,237,168,121,203,77,244,155,196,118,202,227,219,95,196,177,144,73,117,121,120,56,33,25,251,76,49]))
def request1034 : Bytes := (octets [18,25,246,34,92,111,15,85,47,29,208,46,159,61,222,224,13,171,169,61,25,131,241,68,70,111,219,152,224,146,118,65,56,50,35,31,210,29,216,82,174,134,169,134,66,93,134,175,167,162,37,171,144,19,131,194,238,0,111,245,177,123,164,128,21])
def pair1034 : Bytes × State := (request1034,reply1034)
def reply1035 : State := byteState ((octets [55,158,190,0,49,191,22,236,41,68,122,57,126,233,111,82,78,174,45,148,73,41,141,44,189,141,63,24,136,48,139,240]))
def request1035 : Bytes := (octets [18,164,73,26,176,134,240,51,15,176,134,243,188,165,206,181,130,243,47,3,49,158,21,0,146,125,239,190,237,93,241,196,94,121,251,103,182,119,109,248,67,4,97,118,224,118,189,114,118,151,94,190,175,29,241,201,158,70,183,120,113,94,14,39,0])
def pair1035 : Bytes × State := (request1035,reply1035)
def reply1036 : State := byteState ((octets [128,197,204,78,185,38,216,172,152,143,138,70,127,143,14,136,194,161,244,108,61,201,73,32,84,20,168,236,220,151,144,31]))
def request1036 : Bytes := (octets [18,115,159,16,197,150,96,93,15,198,203,186,76,26,175,56,163,246,113,50,184,237,51,240,131,180,26,206,248,161,199,125,7,16,152,115,52,166,45,225,180,234,116,128,218,189,20,213,73,224,212,250,161,204,32,212,212,184,150,253,23,177,5,161,122])
def pair1036 : Bytes × State := (request1036,reply1036)
def reply1037 : State := byteState ((octets [179,151,70,33,38,33,106,13,179,145,110,33,51,34,200,201,52,134,95,225,226,207,103,169,2,31,246,252,76,234,234,191]))
def request1037 : Bytes := (octets [18,94,239,149,46,217,111,82,149,90,186,47,59,147,190,234,253,64,89,53,134,26,99,240,50,77,210,90,212,102,198,130,215,173,192,60,49,21,167,188,199,150,143,41,156,9,235,162,121,112,15,83,193,101,24,96,85,224,155,242,66,96,191,204,108])
def pair1037 : Bytes × State := (request1037,reply1037)
def reply1038 : State := byteState ((octets [50,102,18,249,15,73,22,132,177,17,196,23,220,130,40,199,113,192,238,8,15,191,38,213,161,44,113,234,65,7,206,121]))
def request1038 : Bytes := (octets [18,47,25,92,28,138,130,130,90,220,149,248,226,251,111,118,194,199,63,226,67,52,153,15,229,59,241,177,96,237,233,155,78,128,31,221,194,97,241,33,218,127,44,131,63,77,239,192,42,131,89,30,41,22,70,146,106,220,97,115,94,66,219,58,166])
def pair1038 : Bytes × State := (request1038,reply1038)
def reply1039 : State := byteState ((octets [176,38,68,158,45,115,31,228,168,236,214,67,67,182,57,224,30,68,94,185,4,14,63,11,99,2,198,64,196,111,41,159]))
def request1039 : Bytes := (octets [18,121,175,93,93,210,37,30,101,179,247,175,54,63,168,164,8,137,82,19,92,132,123,162,142,108,12,217,118,200,54,110,92,81,115,133,141,225,141,23,155,0,94,48,67,199,199,133,116,187,126,167,120,16,241,102,228,140,131,14,233,16,150,156,222])
def pair1039 : Bytes × State := (request1039,reply1039)
def reply1040 : State := byteState ((octets [66,101,63,99,78,140,96,153,222,216,34,91,43,156,50,219,131,12,53,157,138,168,235,188,81,157,140,82,35,182,145,139]))
def request1040 : Bytes := (octets [18,122,212,8,112,133,82,120,212,110,215,204,5,111,107,141,247,193,98,101,205,115,165,83,238,182,91,9,143,133,110,242,218,37,21,247,160,50,172,110,137,18,76,223,43,146,42,212,7,169,100,65,8,222,6,192,92,251,240,10,242,145,220,100,26])
def pair1040 : Bytes × State := (request1040,reply1040)
def reply1041 : State := byteState ((octets [63,0,64,68,3,214,48,166,39,39,169,8,114,144,55,17,254,36,164,197,177,45,155,48,236,209,123,129,6,216,1,204]))
def request1041 : Bytes := (octets [18,200,188,47,231,84,49,142,46,249,116,148,4,176,132,86,148,58,226,199,249,189,116,209,142,88,229,134,11,70,68,118,4,29,166,178,139,177,230,108,123,195,186,30,210,208,12,123,203,159,97,101,242,70,147,34,91,23,196,250,47,153,54,167,94])
def pair1041 : Bytes × State := (request1041,reply1041)
def reply1042 : State := byteState ((octets [117,179,59,161,138,124,171,75,238,126,206,160,104,187,127,110,72,215,157,160,164,193,22,150,64,48,125,154,64,26,30,96]))
def request1042 : Bytes := (octets [18,215,243,180,219,92,230,201,60,53,230,19,96,103,255,42,212,123,129,124,78,189,251,11,214,250,151,51,11,12,142,15,87,81,245,228,237,200,88,41,181,215,224,49,204,243,129,186,216,81,57,8,139,32,46,231,93,211,226,56,44,104,146,210,236])
def pair1042 : Bytes × State := (request1042,reply1042)
def reply1043 : State := byteState ((octets [169,140,191,189,107,84,34,188,14,113,231,237,89,187,179,252,172,198,249,147,225,162,73,238,124,29,125,244,254,37,123,18]))
def request1043 : Bytes := (octets [18,169,94,170,191,98,74,129,70,198,182,191,150,173,118,4,244,244,106,116,106,169,36,78,20,174,108,102,45,71,233,10,61,247,59,243,70,79,194,132,169,7,203,33,211,180,147,6,178,9,120,4,239,12,160,218,233,69,205,19,105,203,129,198,78])
def pair1043 : Bytes × State := (request1043,reply1043)
def reply1044 : State := byteState ((octets [199,136,69,54,39,0,176,197,114,23,227,106,210,84,193,199,70,175,62,249,91,29,231,58,117,71,155,33,136,65,183,139]))
def request1044 : Bytes := (octets [18,114,97,119,23,89,161,176,139,248,115,242,224,47,97,246,56,205,169,28,197,53,242,247,210,161,179,150,70,149,241,253,12,173,13,163,230,3,60,208,127,224,150,225,40,240,192,69,153,109,131,83,19,78,88,106,135,115,252,42,178,13,91,162,252])
def pair1044 : Bytes × State := (request1044,reply1044)
def reply1045 : State := byteState ((octets [182,19,224,149,157,61,162,181,150,194,165,105,235,7,50,181,247,140,137,224,93,13,161,95,97,195,82,123,198,27,225,79]))
def request1045 : Bytes := (octets [18,66,7,186,58,5,233,231,90,105,188,201,197,184,145,142,192,110,168,151,234,196,111,30,108,202,219,43,25,27,168,142,187,173,59,106,140,49,0,233,49,125,78,94,61,248,203,160,185,74,68,38,97,37,29,126,119,39,7,5,78,198,93,143,119])
def pair1045 : Bytes × State := (request1045,reply1045)
def reply1046 : State := byteState ((octets [104,189,139,207,201,120,214,75,99,245,93,157,187,53,68,136,26,198,94,68,37,227,81,55,59,159,84,28,65,55,192,103]))
def request1046 : Bytes := (octets [18,16,96,3,234,180,19,164,105,214,92,11,31,179,66,203,129,90,119,10,222,95,42,26,238,31,203,49,235,5,0,142,169,157,157,33,7,126,35,181,35,194,171,146,131,210,170,130,72,107,160,181,57,116,59,100,61,75,85,190,243,48,225,150,16])
def pair1046 : Bytes × State := (request1046,reply1046)
def reply1047 : State := byteState ((octets [111,173,81,35,183,23,59,115,11,67,238,173,14,115,137,156,18,53,250,105,154,87,39,138,239,117,60,128,238,197,103,25]))
def request1047 : Bytes := (octets [18,124,135,53,26,172,0,147,251,235,125,233,104,139,175,0,228,112,129,29,180,219,205,53,202,231,8,154,175,119,144,96,54,169,26,247,77,114,155,7,59,228,155,255,76,164,109,238,127,81,146,80,168,148,83,181,211,221,245,203,57,34,79,131,121])
def pair1047 : Bytes × State := (request1047,reply1047)
def reply1048 : State := byteState ((octets [150,115,134,72,110,74,51,195,212,3,197,238,178,108,126,190,11,185,180,69,83,63,57,191,243,168,90,163,234,160,185,82]))
def request1048 : Bytes := (octets [18,100,94,231,169,63,215,63,108,86,17,50,101,220,42,127,200,4,39,57,110,45,21,147,51,164,116,242,15,226,81,252,122,149,170,223,137,55,218,112,220,0,171,223,34,192,79,39,70,170,236,77,234,156,37,5,61,120,69,168,225,208,46,210,104])
def pair1048 : Bytes × State := (request1048,reply1048)
def reply1049 : State := byteState ((octets [71,116,23,196,107,135,176,216,80,197,156,117,240,137,9,45,224,151,51,79,14,75,143,169,57,191,205,184,116,173,251,240]))
def request1049 : Bytes := (octets [18,48,152,39,179,10,28,206,74,168,122,90,176,20,224,17,94,234,226,195,29,250,236,163,57,10,193,121,24,37,10,32,27,232,46,225,174,226,224,163,228,215,3,64,139,216,147,235,88,29,111,30,19,159,86,150,62,241,33,97,186,181,228,62,22])
def pair1049 : Bytes × State := (request1049,reply1049)
def reply1050 : State := byteState ((octets [235,69,221,204,49,49,219,113,31,184,50,210,206,36,121,244,169,106,121,115,219,23,92,241,45,18,231,36,188,29,80,253]))
def request1050 : Bytes := (octets [18,13,94,48,231,221,45,141,252,208,10,252,84,115,154,169,63,29,73,144,27,232,165,60,240,75,175,6,72,10,124,120,148,101,102,196,35,240,152,133,104,244,140,124,50,233,90,246,196,101,111,178,63,21,45,221,177,190,35,118,6,154,207,119,220])
def pair1050 : Bytes × State := (request1050,reply1050)
def reply1051 : State := byteState ((octets [11,146,242,175,153,132,238,86,170,25,235,69,146,168,117,91,82,81,16,8,58,191,53,153,9,203,246,186,119,3,65,165]))
def request1051 : Bytes := (octets [18,161,61,236,150,226,124,37,5,27,33,155,80,151,106,181,73,115,44,107,155,150,206,189,105,206,23,141,2,146,34,148,156,232,169,61,170,5,114,21,8,39,59,44,56,77,0,241,142,60,189,28,30,45,47,89,191,102,134,118,40,113,105,220,84])
def pair1051 : Bytes × State := (request1051,reply1051)
def reply1052 : State := byteState ((octets [120,250,63,42,172,91,245,226,124,140,116,183,122,200,178,163,142,3,211,52,21,213,48,223,214,133,116,106,64,237,189,225]))
def request1052 : Bytes := (octets [18,54,195,195,86,154,84,195,144,111,245,32,155,172,236,239,3,4,59,158,134,134,246,161,49,65,72,221,195,123,97,27,40,219,212,160,184,241,67,8,16,74,18,240,165,234,189,231,241,169,127,25,242,169,156,145,120,128,0,216,147,231,20,216,7])
def pair1052 : Bytes × State := (request1052,reply1052)
def reply1053 : State := byteState ((octets [12,7,51,218,113,227,219,241,200,250,16,141,37,5,213,50,179,177,246,71,213,68,172,248,7,193,1,233,211,200,179,104]))
def request1053 : Bytes := (octets [18,183,242,70,22,21,35,237,168,121,203,77,244,155,196,118,202,227,219,95,196,177,144,73,117,121,120,56,33,25,251,76,49,55,158,190,0,49,191,22,236,41,68,122,57,126,233,111,82,78,174,45,148,73,41,141,44,189,141,63,24,136,48,139,240])
def pair1053 : Bytes × State := (request1053,reply1053)
def reply1054 : State := byteState ((octets [12,0,166,104,53,21,221,174,132,170,183,3,183,13,221,23,226,233,49,195,11,39,83,99,175,119,18,151,130,33,152,183]))
def request1054 : Bytes := (octets [18,3,67,224,139,204,230,32,223,41,209,52,83,133,229,27,155,145,30,190,215,252,159,201,142,120,147,178,104,114,86,130,235,128,197,204,78,185,38,216,172,152,143,138,70,127,143,14,136,194,161,244,108,61,201,73,32,84,20,168,236,220,151,144,31])
def pair1054 : Bytes × State := (request1054,reply1054)
def reply1055 : State := byteState ((octets [29,222,116,195,197,185,173,4,132,170,167,12,241,210,165,65,16,87,141,214,192,232,238,204,173,102,201,234,1,45,135,96]))
def request1055 : Bytes := (octets [18,179,151,70,33,38,33,106,13,179,145,110,33,51,34,200,201,52,134,95,225,226,207,103,169,2,31,246,252,76,234,234,191,50,102,18,249,15,73,22,132,177,17,196,23,220,130,40,199,113,192,238,8,15,191,38,213,161,44,113,234,65,7,206,121])
def pair1055 : Bytes × State := (request1055,reply1055)
def pairs32 : List (Bytes × State) := [pair1024,pair1025,pair1026,pair1027,pair1028,pair1029,pair1030,pair1031,pair1032,pair1033,pair1034,pair1035,pair1036,pair1037,pair1038,pair1039,pair1040,pair1041,pair1042,pair1043,pair1044,pair1045,pair1046,pair1047,pair1048,pair1049,pair1050,pair1051,pair1052,pair1053,pair1054,pair1055]
theorem pair1024_mem : pair1024 ∈ pairs32 := by
  unfold pairs32
  exact List.mem_cons.mpr (Or.inl rfl)
theorem pair1025_mem : pair1025 ∈ pairs32 := by
  unfold pairs32
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
theorem pair1026_mem : pair1026 ∈ pairs32 := by
  unfold pairs32
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))
theorem pair1027_mem : pair1027 ∈ pairs32 := by
  unfold pairs32
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))
theorem pair1028_mem : pair1028 ∈ pairs32 := by
  unfold pairs32
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))
theorem pair1029_mem : pair1029 ∈ pairs32 := by
  unfold pairs32
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))
theorem pair1030_mem : pair1030 ∈ pairs32 := by
  unfold pairs32
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))
theorem pair1031_mem : pair1031 ∈ pairs32 := by
  unfold pairs32
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))
theorem pair1032_mem : pair1032 ∈ pairs32 := by
  unfold pairs32
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))
theorem pair1033_mem : pair1033 ∈ pairs32 := by
  unfold pairs32
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))
theorem pair1034_mem : pair1034 ∈ pairs32 := by
  unfold pairs32
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))
theorem pair1035_mem : pair1035 ∈ pairs32 := by
  unfold pairs32
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))
theorem pair1036_mem : pair1036 ∈ pairs32 := by
  unfold pairs32
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))
theorem pair1037_mem : pair1037 ∈ pairs32 := by
  unfold pairs32
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))
theorem pair1038_mem : pair1038 ∈ pairs32 := by
  unfold pairs32
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))
theorem pair1039_mem : pair1039 ∈ pairs32 := by
  unfold pairs32
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))
theorem pair1040_mem : pair1040 ∈ pairs32 := by
  unfold pairs32
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))
theorem pair1041_mem : pair1041 ∈ pairs32 := by
  unfold pairs32
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))
theorem pair1042_mem : pair1042 ∈ pairs32 := by
  unfold pairs32
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))
theorem pair1043_mem : pair1043 ∈ pairs32 := by
  unfold pairs32
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))
theorem pair1044_mem : pair1044 ∈ pairs32 := by
  unfold pairs32
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))
theorem pair1045_mem : pair1045 ∈ pairs32 := by
  unfold pairs32
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))
theorem pair1046_mem : pair1046 ∈ pairs32 := by
  unfold pairs32
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))
theorem pair1047_mem : pair1047 ∈ pairs32 := by
  unfold pairs32
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))
theorem pair1048_mem : pair1048 ∈ pairs32 := by
  unfold pairs32
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair1049_mem : pair1049 ∈ pairs32 := by
  unfold pairs32
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair1050_mem : pair1050 ∈ pairs32 := by
  unfold pairs32
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair1051_mem : pair1051 ∈ pairs32 := by
  unfold pairs32
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair1052_mem : pair1052 ∈ pairs32 := by
  unfold pairs32
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair1053_mem : pair1053 ∈ pairs32 := by
  unfold pairs32
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair1054_mem : pair1054 ∈ pairs32 := by
  unfold pairs32
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair1055_mem : pair1055 ∈ pairs32 := by
  unfold pairs32
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end AspisRefine.Pinned
