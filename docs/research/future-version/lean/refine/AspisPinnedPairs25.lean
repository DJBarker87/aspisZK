import AspisPinnedPairs24
import OracleDecisionMultiTree
set_option autoImplicit false
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
def reply0800 : State := byteState ((octets [116,81,221,183,152,221,225,48,98,51,115,245,179,224,186,35,214,176,73,13,171,93,160,11,188,152,15,170,105,249,252,39]))
def request0800 : Bytes := (octets [16,114,221,67,160,100,72,92,128,32,39,37,181,69,155,24,152,120,6,10,189,42,139,82,169,104,75,253,203,62,76,231,136,3,94,111,84,66,120,223,119,118,244,37,37,64,242,89,216,26,143,49,157,63,245,183,178,111,227,78,111,71,82,105,191,41,192,215,119,30,1,32,57,66,54,173,173,118,169,119,246,52,227,63,78,15,3,45,75,12,218,15,16,114,65,20,80,23,201,95,27,99,98,118,218,122,219,192,92,46,137,220,145,43,59,171,250,56,213,9,164,115,24,136,192,81,129,41] ++ octets [12,46,209,174,21,216,126,47,118,219,5,19,88,52,40,78,156,198,29,65,11,163,191,57,178,66,240,195,210,192,116,50,129,40])
def pair0800 : Bytes × State := (request0800,reply0800)
def reply0801 : State := byteState ((octets [113,91,84,81,12,68,6,254,57,10,150,191,207,0,19,81,167,168,55,55,80,60,70,179,19,134,41,106,244,66,19,72]))
def request0801 : Bytes := (octets [16,114,135,251,34,91,67,163,83,16,49,33,86,10,216,140,192,98,225,35,55,54,54,86,109,120,251,219,65,89,118,249,65,4,31,247,153,38,88,65,96,13,155,210,173,103,26,91,181,21,87,160,86,66,183,111,112,91,11,65,251,111,158,18,115,106,241,161,189,55,245,8,236,37,161,149,47,124,157,180,117,113,125,8,127,29,99,112,216,65,73,17,218,30,138,132,17,122,126,245,235,108,126,186,77,30,70,68,219,27,28,52,220,45,78,16,42,75,55,209,100,58,47,67,69,110,215,133] ++ octets [19,50,237,16,46,52,248,96,65,238,112,205,166,111,36,94,19,54,193,1,66,103,255,193,59,208,22,129,203,47,198,205,120,116])
def pair0801 : Bytes × State := (request0801,reply0801)
def reply0802 : State := byteState ((octets [17,96,161,35,116,57,12,123,148,98,217,92,72,232,156,247,105,62,142,225,77,49,19,172,67,30,153,193,162,112,105,9]))
def request0802 : Bytes := (octets [16,114,216,112,111,113,195,164,114,118,131,176,145,49,103,62,50,72,77,129,35,12,143,61,201,40,0,97,15,91,0,70,28,42,245,5,8,85,212,206,152,86,143,100,104,87,42,26,49,79,84,144,205,36,251,120,221,86,180,165,229,7,128,2,89,82,67,230,4,74,25,97,69,120,130,169,108,54,216,233,152,37,189,112,255,57,63,37,63,38,174,72,132,55,178,49,190,21,243,154,91,27,144,100,109,117,149,193,43,20,58,25,68,13,254,178,213,65,238,126,18,7,118,54,229,9,66,21] ++ octets [163,81,43,7,154,55,142,11,1,188,180,123,49,225,103,227,166,98,113,130,110,61,169,95,73,108,97,21,153,250,56,129,205,167])
def pair0802 : Bytes × State := (request0802,reply0802)
def reply0803 : State := byteState ((octets [252,240,106,255,42,144,88,154,62,121,55,241,44,161,212,169,82,8,28,245,170,249,90,114,161,163,135,134,245,237,180,211]))
def request0803 : Bytes := (octets [16,114,61,35,95,121,39,228,149,20,135,84,110,86,227,10,1,85,221,39,47,19,182,156,101,64,17,14,37,11,113,61,6,2,241,135,223,48,83,81,159,110,165,100,126,8,107,100,192,112,167,142,153,12,157,67,54,52,209,138,48,107,51,184,178,43,66,119,46,68,50,184,100,34,180,252,145,72,86,6,165,95,216,172,49,84,71,241,179,122,122,245,16,5,203,45,149,121,192,24,1,107,18,109,64,108,103,226,109,87,185,189,208,93,151,1,96,92,137,132,80,106,247,57,244,121,117,57] ++ octets [5,72,28,183,125,9,233,21,201,122,87,214,58,102,31,53,109,48,50,58,79,9,25,165,70,143,179,1,85,45,136,86,195,95])
def pair0803 : Bytes × State := (request0803,reply0803)
def reply0804 : State := byteState ((octets [210,53,203,87,162,49,27,43,41,246,192,254,197,12,242,132,74,104,168,146,255,20,78,193,155,72,60,39,248,181,158,49]))
def request0804 : Bytes := (octets [16,114,245,175,183,123,195,101,225,68,231,73,75,64,178,132,101,83,172,44,185,1,246,213,214,16,66,229,108,56,29,17,157,40,239,12,224,105,25,27,122,77,114,95,92,43,151,221,212,31,242,155,106,49,26,18,225,117,9,113,43,48,251,43,170,46,220,147,118,79,96,18,198,87,155,77,124,21,40,222,39,112,240,70,49,127,10,2,102,78,96,110,127,0,1,43,40,35,117,25,22,120,29,156,18,42,99,106,206,35,66,88,53,125,63,231,237,32,246,44,30,17,62,40,88,39,87,248] ++ octets [182,24,38,78,28,180,21,104,87,75,134,73,136,212,5,15,25,32,209,95,2,76,222,222,110,185,202,233,118,159,208,23,165,40])
def pair0804 : Bytes × State := (request0804,reply0804)
def reply0805 : State := byteState ((octets [165,223,111,186,180,52,36,74,183,158,80,251,1,91,101,181,147,62,104,52,211,220,133,32,152,233,124,125,223,13,66,106]))
def request0805 : Bytes := (octets [16,114,23,196,24,86,254,89,51,91,19,62,120,55,221,211,255,113,135,180,116,60,204,24,216,33,23,164,161,77,116,136,255,9,161,5,237,21,32,231,133,94,176,217,154,123,209,147,189,89,169,128,80,8,43,32,227,5,234,51,83,50,82,162,139,116,250,87,55,47,112,198,239,28,130,4,238,37,46,160,154,48,60,31,209,82,252,223,202,83,158,0,5,56,39,6,238,104,108,58,153,108,197,120,176,14,47,172,105,110,193,55,198,96,223,49,94,125,145,122,208,17,222,101,125,23,223,48] ++ octets [201,25,134,0,223,105,55,129,63,139,151,7,225,35,11,65,22,82,163,234,49,57,233,114,156,140,216,86,139,167,81,245,35,225])
def pair0805 : Bytes × State := (request0805,reply0805)
def reply0806 : State := byteState ((octets [34,71,115,15,103,75,241,97,124,55,89,197,231,112,185,43,204,58,178,184,233,114,206,245,67,208,200,190,129,223,3,76]))
def request0806 : Bytes := (octets [16,114,41,174,242,100,179,18,75,80,107,205,148,112,198,86,116,80,94,184,21,83,200,179,156,77,240,107,254,34,51,70,140,4,214,62,185,30,56,243,23,125,63,148,63,122,23,166,134,90,134,180,231,5,95,69,76,36,30,154,102,98,150,158,110,16,233,68,1,23,74,0,168,106,52,44,60,21,144,138,233,105,28,100,179,71,235,30,241,31,182,236,184,19,139,40,250,109,53,192,31,3,105,50,38,16,149,56,140,1,45,242,19,33,129,134,187,63,7,137,161,85,163,239,56,64,48,18] ++ octets [253,87,89,41,132,137,1,210,216,185,244,206,158,28,21,229,245,64,195,87,53,121,131,68,7,53,154,140,4,98,54,219,65,93])
def pair0806 : Bytes × State := (request0806,reply0806)
def reply0807 : State := byteState ((octets [149,142,95,249,115,77,101,87,141,90,124,159,62,222,11,26,45,71,223,73,247,126,64,153,156,73,67,132,79,100,8,180]))
def request0807 : Bytes := (octets [16,114,250,168,208,69,37,136,105,57,165,167,17,56,200,62,0,4,40,7,239,123,126,182,200,107,175,91,196,97,164,108,170,82,233,195,215,103,163,218,60,102,87,173,153,62,242,68,10,16,73,8,31,8,224,105,101,55,47,153,234,93,107,84,214,97,9,167,252,104,19,178,214,45,88,245,54,119,46,206,150,73,170,92,212,101,88,163,119,10,176,239,7,28,147,30,171,100,12,192,246,122,46,129,159,43,225,156,165,111,132,247,47,29,74,159,229,109,71,187,2,102,26,113,164,93,108,44] ++ octets [186,119,245,218,18,99,195,184,214,223,12,25,181,180,91,165,228,150,188,23,85,171,219,252,157,254,165,238,203,186,24,51,72,248])
def pair0807 : Bytes × State := (request0807,reply0807)
def reply0808 : State := byteState ((octets [182,12,9,242,52,245,145,194,187,37,78,121,148,91,162,75,135,161,26,111,81,200,247,11,43,219,198,138,168,29,140,225]))
def request0808 : Bytes := (octets [16,114,148,89,128,3,245,120,109,8,116,12,124,118,62,81,227,1,194,123,69,80,100,48,197,3,99,248,159,119,155,98,255,23,190,239,195,122,34,11,178,6,227,62,166,3,80,107,142,73,88,95,244,107,170,187,175,90,155,201,99,80,247,220,162,84,182,162,246,89,221,141,160,106,181,193,249,65,60,163,233,38,250,194,216,25,57,70,227,84,92,82,127,112,240,163,6,104,147,188,211,13,12,62,88,95,31,193,242,101,143,172,38,57,71,216,42,114,121,245,57,2,24,206,111,85,239,118] ++ octets [179,115,134,118,127,108,201,180,95,138,14,79,180,237,93,225,61,230,201,66,214,245,14,231,110,251,64,101,162,62,86,166,235,87])
def pair0808 : Bytes × State := (request0808,reply0808)
def reply0809 : State := byteState ((octets [86,136,128,115,61,245,6,166,226,7,65,142,171,17,234,195,193,20,29,75,243,197,244,62,190,126,135,189,150,147,47,59]))
def request0809 : Bytes := (octets [16,114,40,16,209,125,163,46,92,127,132,68,67,77,110,108,121,96,122,227,164,61,135,138,3,37,69,252,245,67,72,90,33,34,156,74,135,72,109,28,47,95,253,128,255,104,246,227,96,122,26,204,198,121,137,197,116,123,28,103,7,100,156,242,5,65,249,157,196,89,115,36,33,98,98,155,161,66,182,62,229,10,150,123,6,99,242,31,183,112,21,2,85,14,197,23,168,21,121,176,166,47,117,209,115,83,153,96,212,68,168,106,137,36,35,40,129,6,121,19,166,67,186,158,202,39,170,53] ++ octets [100,77,223,185,101,39,26,221,188,120,83,139,31,142,7,170,200,127,238,39,170,105,134,218,2,110,16,50,238,185,182,65,117,121])
def pair0809 : Bytes × State := (request0809,reply0809)
def reply0810 : State := byteState ((octets [104,79,48,35,191,155,44,8,147,72,220,71,188,150,30,94,17,177,47,251,44,160,34,153,152,37,125,214,84,198,65,219]))
def request0810 : Bytes := (octets [16,114,119,82,163,50,109,107,127,27,103,175,244,100,18,189,144,111,140,86,24,77,210,154,172,16,12,64,63,16,87,106,34,64,19,171,227,32,84,31,5,18,77,109,141,15,233,73,188,55,142,150,153,8,168,219,162,21,218,215,9,98,225,21,2,126,53,33,193,29,153,147,62,93,234,11,2,0,202,93,177,84,114,181,41,50,96,93,175,72,109,197,94,21,22,129,30,55,174,182,104,89,150,127,119,93,174,70,80,50,156,195,146,89,74,161,45,78,174,207,79,73,83,246,150,107,159,71] ++ octets [43,58,9,26,125,94,111,237,89,95,94,218,50,117,148,199,208,111,233,75,60,240,66,218,107,220,3,4,194,84,222,185,3,210])
def pair0810 : Bytes × State := (request0810,reply0810)
def reply0811 : State := byteState ((octets [25,96,115,97,248,116,153,175,41,125,213,1,15,59,145,64,209,212,216,69,138,70,125,251,0,120,224,215,241,39,94,167]))
def request0811 : Bytes := (octets [16,114,87,222,160,81,238,145,172,82,29,181,146,0,129,191,219,38,193,235,158,20,221,182,237,98,160,214,108,116,116,21,185,25,110,232,132,25,153,178,132,103,177,46,79,28,50,82,42,83,25,154,94,117,79,242,110,102,130,237,81,28,127,146,1,26,15,197,49,9,188,33,211,113,179,226,120,125,147,21,38,52,45,206,51,119,49,23,108,43,199,21,146,6,213,252,17,84,213,68,70,19,214,220,177,93,115,101,157,78,122,141,164,80,127,30,108,78,68,30,244,105,8,57,24,27,214,126] ++ octets [68,28,41,179,151,38,233,188,178,176,129,142,199,154,28,137,132,79,126,169,210,15,243,65,49,213,55,136,35,209,20,8,116,200])
def pair0811 : Bytes × State := (request0811,reply0811)
def reply0812 : State := byteState ((octets [171,17,27,177,233,238,145,112,58,217,217,54,29,142,45,76,196,203,159,122,22,162,129,57,220,184,208,45,153,7,165,218]))
def request0812 : Bytes := (octets [16,114,232,76,186,37,8,162,134,116,101,208,65,25,154,98,18,77,68,61,142,8,131,22,135,90,214,50,45,52,221,111,127,68,202,109,204,14,171,114,114,71,221,73,32,69,253,166,248,100,119,68,251,72,129,115,67,121,16,161,189,66,43,121,148,40,61,64,230,17,8,253,201,10,34,80,26,6,4,161,114,27,162,112,213,49,27,163,71,102,45,84,18,9,201,44,110,47,89,169,241,89,24,77,191,60,143,140,205,15,73,200,117,109,136,109,34,25,29,242,179,54,109,142,75,48,48,7] ++ octets [166,13,57,175,181,195,179,115,28,57,241,191,24,239,127,228,49,151,25,173,56,203,223,79,252,34,201,43,95,194,75,102,250,242])
def pair0812 : Bytes × State := (request0812,reply0812)
def reply0813 : State := byteState ((octets [37,30,155,252,239,155,155,150,244,89,205,168,79,48,21,0,80,24,186,166,97,195,223,182,153,132,101,211,63,114,44,98]))
def request0813 : Bytes := (octets [16,114,116,179,160,29,202,136,192,75,5,99,11,89,11,202,22,123,99,61,49,115,39,219,241,122,54,161,2,21,151,171,24,61,107,251,219,26,13,97,190,124,247,120,191,99,177,174,198,55,149,235,201,124,139,127,56,122,43,114,176,91,58,67,230,61,13,57,157,30,179,221,243,21,136,104,19,57,128,114,205,39,254,57,116,117,109,167,247,45,129,153,77,120,62,99,130,33,36,172,123,45,48,217,104,85,231,212,121,44,80,106,66,1,38,42,194,48,148,188,229,91,12,23,135,103,33,154] ++ octets [150,108,69,156,166,87,177,141,253,112,227,206,102,154,229,186,163,11,56,56,220,98,58,19,122,5,15,47,164,48,237,201,55,54])
def pair0813 : Bytes × State := (request0813,reply0813)
def reply0814 : State := byteState ((octets [90,165,178,44,3,246,26,103,12,185,183,155,167,128,244,204,72,198,39,28,96,254,250,109,115,164,35,172,55,195,24,180]))
def request0814 : Bytes := (octets [16,114,134,184,91,101,70,154,173,80,9,252,161,51,104,75,16,44,40,66,118,86,132,75,165,53,108,74,239,105,14,81,63,13,37,117,31,16,87,60,78,67,205,3,26,108,72,98,0,0,220,235,128,98,31,86,172,15,242,38,105,15,228,126,250,17,211,199,74,67,150,55,78,2,246,93,225,37,81,61,100,80,24,14,155,2,58,233,195,75,169,125,246,81,251,236,238,32,228,142,47,30,229,176,26,123,67,2,151,44,108,205,244,9,79,49,11,80,162,109,76,55,225,166,143,92,238,218] ++ octets [81,121,97,58,254,24,56,53,55,215,211,42,255,63,227,235,212,87,152,53,205,10,93,248,228,213,242,71,166,208,249,41,30,193])
def pair0814 : Bytes × State := (request0814,reply0814)
def reply0815 : State := byteState ((octets [140,87,31,231,246,182,101,196,110,108,202,35,173,107,234,133,168,5,48,13,209,139,40,112,194,249,55,120,30,53,187,111]))
def request0815 : Bytes := (octets [16,114,225,209,77,3,84,207,233,97,239,73,1,52,85,201,218,108,137,27,108,86,152,214,230,58,85,37,161,112,38,96,210,75,248,244,250,94,20,221,55,34,223,118,56,113,69,190,215,98,48,106,79,75,138,209,53,60,38,176,253,105,237,198,62,33,41,7,194,77,116,157,179,61,174,60,71,70,27,130,218,110,140,93,14,2,177,19,160,38,194,118,110,12,146,125,144,100,238,255,218,33,97,161,230,31,127,99,93,84,57,154,126,3,163,100,203,127,41,224,112,0,20,203,170,24,0,218] ++ octets [183,65,191,179,49,136,28,84,248,72,47,215,134,92,50,244,191,158,25,117,144,26,77,217,203,157,83,252,168,221,19,202,62,115])
def pair0815 : Bytes × State := (request0815,reply0815)
def reply0816 : State := byteState ((octets [246,67,114,61,26,34,63,96,198,211,10,83,245,166,117,229,60,9,50,91,166,24,48,90,165,50,67,0,119,182,36,159]))
def request0816 : Bytes := (octets [18,250,90,122,220,234,25,39,128,18,45,63,160,190,45,106,225,206,183,41,149,222,158,248,56,37,24,227,178,187,59,43,59,92,94,220,116,217,240,120,111,19,83,240,237,227,71,85,223,76,232,185,141,143,36,203,129,18,10,113,32,165,140,235,146])
def pair0816 : Bytes × State := (request0816,reply0816)
def reply0817 : State := byteState ((octets [33,203,98,67,180,93,24,132,7,88,81,122,34,142,147,237,50,67,30,176,187,139,225,82,249,93,133,139,2,159,155,28]))
def request0817 : Bytes := (octets [18,77,180,153,91,32,42,39,243,213,249,36,107,178,13,47,221,122,180,174,12,53,54,148,124,219,152,159,188,254,5,159,198,161,207,66,222,30,169,80,106,190,223,24,226,142,253,52,150,130,40,91,128,174,67,50,70,245,114,179,22,11,225,195,100])
def pair0817 : Bytes × State := (request0817,reply0817)
def reply0818 : State := byteState ((octets [193,19,0,201,204,239,171,132,230,27,66,180,134,254,171,124,182,13,36,50,47,86,199,116,23,210,26,82,50,89,140,117]))
def request0818 : Bytes := (octets [18,72,32,105,101,124,133,80,225,46,109,213,4,31,4,192,103,148,98,233,237,150,201,94,59,68,214,180,123,107,137,143,252,88,229,163,132,110,9,206,145,22,37,24,151,51,190,242,155,102,75,38,232,47,133,69,243,226,64,166,147,178,76,26,170])
def pair0818 : Bytes × State := (request0818,reply0818)
def reply0819 : State := byteState ((octets [160,170,236,153,124,102,166,103,158,179,86,117,196,128,73,96,90,117,238,77,115,117,12,32,51,120,221,194,165,148,60,245]))
def request0819 : Bytes := (octets [18,114,245,220,47,7,249,20,3,170,104,115,184,240,184,222,133,92,207,86,97,235,70,141,55,205,232,73,196,185,13,57,25,121,237,34,190,89,60,38,75,111,55,251,38,210,232,239,133,91,20,195,163,88,52,178,136,150,137,162,79,216,115,101,87])
def pair0819 : Bytes × State := (request0819,reply0819)
def reply0820 : State := byteState ((octets [41,71,119,222,233,104,234,226,53,162,111,86,124,71,210,142,164,86,146,183,151,218,113,251,217,38,14,217,101,25,106,143]))
def request0820 : Bytes := (octets [18,88,248,136,193,25,219,143,118,179,60,195,61,162,187,100,66,62,98,61,232,194,69,108,132,218,70,159,155,235,164,189,7,183,126,44,11,83,212,110,199,74,135,15,252,184,59,200,233,120,4,177,255,51,10,83,104,22,37,64,104,205,217,66,42])
def pair0820 : Bytes × State := (request0820,reply0820)
def reply0821 : State := byteState ((octets [180,192,46,218,125,161,180,104,91,118,51,10,63,164,112,164,119,209,43,82,170,207,226,173,146,219,184,176,243,102,243,34]))
def request0821 : Bytes := (octets [18,43,179,46,164,113,118,137,211,218,170,57,183,56,193,203,227,34,119,98,23,168,23,72,254,169,119,97,181,254,114,59,67,170,108,75,74,154,7,22,147,188,70,171,162,203,8,197,231,116,34,107,18,0,66,228,45,47,146,134,187,243,67,4,238])
def pair0821 : Bytes × State := (request0821,reply0821)
def reply0822 : State := byteState ((octets [94,62,163,255,110,59,42,9,237,191,26,29,182,65,113,155,128,179,228,11,20,161,55,159,78,8,135,153,38,66,180,142]))
def request0822 : Bytes := (octets [18,116,81,221,183,152,221,225,48,98,51,115,245,179,224,186,35,214,176,73,13,171,93,160,11,188,152,15,170,105,249,252,39,79,68,13,207,252,30,156,152,211,137,180,12,179,104,146,192,101,139,6,134,86,158,26,181,149,151,231,186,187,169,250,120])
def pair0822 : Bytes × State := (request0822,reply0822)
def reply0823 : State := byteState ((octets [79,30,248,6,127,232,213,200,20,103,9,130,247,119,51,47,235,131,115,149,158,111,191,91,98,28,43,9,203,213,1,39]))
def request0823 : Bytes := (octets [18,113,91,84,81,12,68,6,254,57,10,150,191,207,0,19,81,167,168,55,55,80,60,70,179,19,134,41,106,244,66,19,72,223,224,240,29,7,121,196,252,91,179,161,112,207,138,92,23,173,154,213,38,32,5,0,130,195,49,135,128,99,202,128,171])
def pair0823 : Bytes × State := (request0823,reply0823)
def reply0824 : State := byteState ((octets [106,51,191,201,53,111,25,158,146,16,44,60,19,251,224,85,79,226,141,65,161,34,85,161,36,255,109,177,42,19,138,72]))
def request0824 : Bytes := (octets [18,17,96,161,35,116,57,12,123,148,98,217,92,72,232,156,247,105,62,142,225,77,49,19,172,67,30,153,193,162,112,105,9,26,47,150,209,90,219,107,217,164,33,251,162,200,251,98,145,147,153,188,69,125,196,225,11,183,12,43,48,33,114,141,44])
def pair0824 : Bytes × State := (request0824,reply0824)
def reply0825 : State := byteState ((octets [7,78,206,231,218,206,173,18,60,101,42,41,128,210,133,138,5,66,147,163,117,187,226,182,75,204,73,17,167,96,149,156]))
def request0825 : Bytes := (octets [18,22,224,2,238,116,80,252,248,175,230,127,238,135,164,217,84,32,159,19,200,101,126,133,92,20,188,36,0,40,91,180,77,252,240,106,255,42,144,88,154,62,121,55,241,44,161,212,169,82,8,28,245,170,249,90,114,161,163,135,134,245,237,180,211])
def pair0825 : Bytes × State := (request0825,reply0825)
def reply0826 : State := byteState ((octets [16,131,59,151,238,173,206,207,52,106,78,154,233,128,116,47,165,151,77,53,81,94,139,30,105,206,156,137,194,138,129,24]))
def request0826 : Bytes := (octets [18,30,2,25,119,56,164,54,195,161,33,39,34,107,13,226,244,36,81,54,11,202,186,60,122,125,205,179,48,218,25,251,130,210,53,203,87,162,49,27,43,41,246,192,254,197,12,242,132,74,104,168,146,255,20,78,193,155,72,60,39,248,181,158,49])
def pair0826 : Bytes × State := (request0826,reply0826)
def reply0827 : State := byteState ((octets [124,243,115,53,186,244,144,253,197,60,244,0,19,200,192,48,104,224,42,52,82,49,2,37,43,118,95,146,169,125,26,194]))
def request0827 : Bytes := (octets [18,231,212,81,81,45,247,161,29,62,52,35,120,120,202,212,60,81,152,13,34,221,77,7,128,88,214,255,127,128,237,252,117,165,223,111,186,180,52,36,74,183,158,80,251,1,91,101,181,147,62,104,52,211,220,133,32,152,233,124,125,223,13,66,106])
def pair0827 : Bytes × State := (request0827,reply0827)
def reply0828 : State := byteState ((octets [32,141,175,47,79,67,5,52,222,161,183,42,121,33,30,236,100,90,69,40,122,169,116,168,234,49,165,242,34,58,124,135]))
def request0828 : Bytes := (octets [18,34,71,115,15,103,75,241,97,124,55,89,197,231,112,185,43,204,58,178,184,233,114,206,245,67,208,200,190,129,223,3,76,232,68,130,195,154,40,156,123,44,7,22,193,139,25,57,234,190,166,1,111,37,245,12,23,87,173,10,64,191,191,251,153])
def pair0828 : Bytes × State := (request0828,reply0828)
def reply0829 : State := byteState ((octets [238,173,92,7,203,63,126,44,188,156,185,149,42,107,2,48,231,166,114,33,233,190,246,148,221,91,153,117,255,199,11,6]))
def request0829 : Bytes := (octets [18,149,142,95,249,115,77,101,87,141,90,124,159,62,222,11,26,45,71,223,73,247,126,64,153,156,73,67,132,79,100,8,180,83,23,57,133,74,20,72,185,37,89,140,223,4,110,243,193,206,146,211,165,191,6,165,86,226,28,1,47,48,251,187,25])
def pair0829 : Bytes × State := (request0829,reply0829)
def reply0830 : State := byteState ((octets [103,39,176,209,12,88,194,173,38,47,146,195,141,161,120,191,255,230,22,78,212,206,139,121,30,148,9,142,71,230,254,134]))
def request0830 : Bytes := (octets [18,248,79,232,119,70,255,241,76,219,173,238,29,241,198,13,29,119,86,102,114,212,216,149,81,254,14,128,221,65,146,136,212,182,12,9,242,52,245,145,194,187,37,78,121,148,91,162,75,135,161,26,111,81,200,247,11,43,219,198,138,168,29,140,225])
def pair0830 : Bytes × State := (request0830,reply0830)
def reply0831 : State := byteState ((octets [165,179,43,82,228,155,186,240,74,31,128,129,13,214,66,29,44,245,98,183,230,198,136,34,73,42,228,175,182,214,90,206]))
def request0831 : Bytes := (octets [18,86,136,128,115,61,245,6,166,226,7,65,142,171,17,234,195,193,20,29,75,243,197,244,62,190,126,135,189,150,147,47,59,1,45,36,152,81,232,8,206,178,59,220,132,231,29,18,139,192,220,35,14,231,151,23,112,195,245,155,199,243,94,98,146])
def pair0831 : Bytes × State := (request0831,reply0831)
def pairs25 : List (Bytes × State) := [pair0800,pair0801,pair0802,pair0803,pair0804,pair0805,pair0806,pair0807,pair0808,pair0809,pair0810,pair0811,pair0812,pair0813,pair0814,pair0815,pair0816,pair0817,pair0818,pair0819,pair0820,pair0821,pair0822,pair0823,pair0824,pair0825,pair0826,pair0827,pair0828,pair0829,pair0830,pair0831]
theorem pair0800_mem : pair0800 ∈ pairs25 := by
  unfold pairs25
  exact List.mem_cons.mpr (Or.inl rfl)
theorem pair0801_mem : pair0801 ∈ pairs25 := by
  unfold pairs25
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
theorem pair0802_mem : pair0802 ∈ pairs25 := by
  unfold pairs25
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))
theorem pair0803_mem : pair0803 ∈ pairs25 := by
  unfold pairs25
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))
theorem pair0804_mem : pair0804 ∈ pairs25 := by
  unfold pairs25
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))
theorem pair0805_mem : pair0805 ∈ pairs25 := by
  unfold pairs25
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))
theorem pair0806_mem : pair0806 ∈ pairs25 := by
  unfold pairs25
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))
theorem pair0807_mem : pair0807 ∈ pairs25 := by
  unfold pairs25
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))
theorem pair0808_mem : pair0808 ∈ pairs25 := by
  unfold pairs25
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))
theorem pair0809_mem : pair0809 ∈ pairs25 := by
  unfold pairs25
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))
theorem pair0810_mem : pair0810 ∈ pairs25 := by
  unfold pairs25
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))
theorem pair0811_mem : pair0811 ∈ pairs25 := by
  unfold pairs25
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))
theorem pair0812_mem : pair0812 ∈ pairs25 := by
  unfold pairs25
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))
theorem pair0813_mem : pair0813 ∈ pairs25 := by
  unfold pairs25
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))
theorem pair0814_mem : pair0814 ∈ pairs25 := by
  unfold pairs25
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))
theorem pair0815_mem : pair0815 ∈ pairs25 := by
  unfold pairs25
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))
theorem pair0816_mem : pair0816 ∈ pairs25 := by
  unfold pairs25
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))
theorem pair0817_mem : pair0817 ∈ pairs25 := by
  unfold pairs25
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))
theorem pair0818_mem : pair0818 ∈ pairs25 := by
  unfold pairs25
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))
theorem pair0819_mem : pair0819 ∈ pairs25 := by
  unfold pairs25
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))
theorem pair0820_mem : pair0820 ∈ pairs25 := by
  unfold pairs25
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))
theorem pair0821_mem : pair0821 ∈ pairs25 := by
  unfold pairs25
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))
theorem pair0822_mem : pair0822 ∈ pairs25 := by
  unfold pairs25
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))
theorem pair0823_mem : pair0823 ∈ pairs25 := by
  unfold pairs25
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0824_mem : pair0824 ∈ pairs25 := by
  unfold pairs25
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0825_mem : pair0825 ∈ pairs25 := by
  unfold pairs25
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0826_mem : pair0826 ∈ pairs25 := by
  unfold pairs25
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0827_mem : pair0827 ∈ pairs25 := by
  unfold pairs25
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0828_mem : pair0828 ∈ pairs25 := by
  unfold pairs25
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0829_mem : pair0829 ∈ pairs25 := by
  unfold pairs25
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0830_mem : pair0830 ∈ pairs25 := by
  unfold pairs25
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem pair0831_mem : pair0831 ∈ pairs25 := by
  unfold pairs25
  exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end AspisRefine.Pinned
