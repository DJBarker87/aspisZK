import d1replay.WGeom
import d1replay.DecodeCore

/-!
# W per-query opening proofs `left = 0` and `rightValue = rv` (queries 0..6)
-/

namespace V2Model.D1Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom V2.Sound.GeomDec
open V2.Sound.Concrete V2.Cost V2.Cost2
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option exponentiation.threshold 2048

def wRV_0 : G10 := (⟨(⟨1471053802, 1151755341, 1816742771, 2132687629, 625030104⟩ : F5), (⟨473395965, 486835527, 1295271304, 1534204811, 2123112248⟩ : F5)⟩ : G10)
private def wCsA_0 : List (ℕ × ℕ) := [(128, 0x4f5023a067583b7e3bae02c37560a4426381757f49eea5b503674459274ec0a90d8c79004046ab395258dd0e2bec0b282f37a90a22fd7dd33fb1c7691389db0b2d388d840ea82b2d22b2053224220e0a6f5ef5a32a71cf1306347bfb055053050cbb190c7a0cb697468d32f876af2a1e54221c7a545ef5b77a9c35185cfcdf0d), (128, 0x6491e080b7935772678932b1990e7be6a832e1054c3bddd70a6424e7209b61e3b6e61480d5a981e44b5491a61d6b37f31bf28bf29fa47c3375877b02d8a1adf4d49795e1d7987e62d918690090dfd88096940767c8a5e226ee048353240b7d040d12f1e4d2a944e178164ba368353445a7f26017308e41f04ffc4556b50a49b), (128, 0x53bb1a7f74efa45618c3967c15c98ca128070b4c541ee76a37d1fe0f03258c381048867f2dac4c214426e2bb7ddf411567c230926330d32f4ab915a40f00241d7b5533fb24afa47806f6bde57ceaaf3f458d263212d74d785b28b9214297afd6163b90a908be8f6a68d9c69231e38f2a18f104ad316893f16165605261dd1018), (128, 0x6e5f39325037f9ea68e858dd4b0c4a2f490a24ab7bfa70a66c69d5e00d3ecc385f2bca261d41f213500be6781a59eab847c4e4c8454195be620c23887976117d17f9e4c25ccb383c75c456b25a3ee00e1046c5064b0a135d6f0d07431a1624465bf42d30518785704cf2a12a48bed24014dc7b2646a16bff47b097a66825619f)]
private def wCsB_0 : List (ℕ × ℕ) := [(128, 0x2976ccc59c0af1a68af06c54b0f261731841847712dc0276ab872e15a7892b72f3ae133518aed82083d5c5a395cdb6975b350080700992301a1d8d93bfb618163bb061d20d81e1b12deb6de205169483204d52f506678a33a1d276f0ff05bb570b7f81e66fc7c5246cb25f1172818b27033a0796af2d7494d6325a43483f0a8), (32, 0x13ccfd4331cae82329156a840be6cda918529aab1d7e9c8a785992dc09d6b3d9)]
private def wCsF_0 : List (ℕ × ℕ) := [(128, 0x28ac011b115ce38069c4659b1e2b70fd15ea33e73347ceb6695f95a932023054484b9e242365b3f1786aeb0a3296da36008f6d0036007bbd1e1cce36295a38507ab93ecd5275d65968b5c2b50700bd8758ef62d87ef2f0931ae1853268571bb856ba219126f7c6705e568ccb6ac2c13b51b1ee0f6b387b1e1abf6a074dada0f2), (32, 0x3196b626d39c05a306a978f4ba45d2a4a7d6e2e6ef63cd154f510a83c040fb4)]
theorem wOpen_0 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨0, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨0, by decide⟩) = (wRV_0).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨0, by decide⟩
  rw [wOpeningsAt_0] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨0, by decide⟩)
    wAffine wFold0 wFold1
    (58056717 : M) (1975431449 : M) (1377981654 : M) (1655035666 : M)
    (1008822124 : M) (1467905625 : M) (532602489 : M) (1095451596 : M) (1166921182 : M) (179906642 : M)
    wCsA_0 wCsB_0 wCsF_0 wOpenS1_0 wOpenS2_0 wOpenSF_0 wRV_0
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_0, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsB_0, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsF_0, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_0.1 (by decide) (by decide)
    wGeom_0.2.1 wGeom_0.2.2.1 wGeom_0.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def wRV_1 : G10 := (⟨(⟨1842968441, 2063681688, 740637602, 1114486632, 658023461⟩ : F5), (⟨639366430, 1743917103, 1409347360, 1845738475, 1837256026⟩ : F5)⟩ : G10)
private def wCsA_1 : List (ℕ × ℕ) := [(128, 0x4fc7946b330a827647f648810f6994435b1f59fc2bf5beee306947eb1f29825e61d7206023060fee3036b254664722b51dcc70b71e2eed2234cf0af46bc77d8e7f0d364d0f969495574a8c29210f9e5a283284d3301feec16f13ce293a2498b767b3adb91c4cfda30852127b019d19b20e1e3e407493d6c70f71298c170ca73e), (128, 0x772c3434353aeb73af38dab2328db347f1ea6fc7605f6b129434a2d6117a1071e74512c152d60a0197cce8339d3c1a41db1f90e023469750e50245105304398247f27ae47a331031fa40a9474310442193791677181d035611539d25d72efe35d5bd8a55a542f6a6324500452b1b880004e5fd03f14ba785db961a34bdbae26), (128, 0x6776de634d8b6dde3f6a8f800ca3e6d737f9598040e11d853dba9e6b1059f824770ae16b685667e009615fa9470ea7ee63136c5825ecfc4827bf869b578d39a95e2d1fa93683613616b31e11643d9ec94ac4f4cb26dd75b02871367a67202dd26ce7535a3c56b9567fc6def43d99512d6e4fcf1e59337c813ffe8698476d0591), (128, 0x5ec69df130aae1215982d053eec326351f9783c2bd899720dac8d5307c6012c379d108c7d0c80423d9ef0dc38501f2902decf434afa016c0bd53384208a1fae3f98e340387b9dd3795e4ac52c5e4d2f2cf16ddf4300001c0694edf66fd2a869742b54201eeadf8627c5141d694c052868993d6651ca179d216e7fe61d8baf21)]
private def wCsB_1 : List (ℕ × ℕ) := [(128, 0x2198cf9c6ad106034f375b16229d11eb69b22044665cc5bc69096140164cc7560653d2b1058095b761eb207a23b7567c4e88e84338a88cdc6e0230ff1935a730435dc1e84aabfdc6474a5f58018ea2d1475136317e423b74206b0e784610a71619632af12e722e2d29f5f6527bfb50c25d4f7bd21164b0e8722e71b254963eeb), (32, 0x78c8c46e3f9a32cd5b28fe333d535c2f07bfddec3f2abf0a63a7f6b647923d56)]
private def wCsF_1 : List (ℕ × ℕ) := [(128, 0x41bb554a10df1f385917c2f91f16cee8257837ab05e0b4e831845fbc192101c619376ca126ba0b224470265b431122eb26885e1a7f14e3b17168b15c6cb78c3e1a19a38c500c5a9828f16d963685638a0315fc5b15cd34c948d0332a4dfeefdf1cde3e176516880a2e04a863723b575512671a2b760708b95525d6681a7d0e54), (32, 0x73c0a39a69bdc2741076b6c94ec3906910e144f967541df31b094b8d43f4f5de)]
theorem wOpen_1 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨1, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨1, by decide⟩) = (wRV_1).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨1, by decide⟩
  rw [wOpeningsAt_1] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨1, by decide⟩)
    wAffine wFold0 wFold1
    (235498632 : M) (1697901374 : M) (1510950413 : M) (195454769 : M)
    (1103854526 : M) (499502754 : M) (837557335 : M) (220331018 : M) (1591385642 : M) (1152263244 : M)
    wCsA_1 wCsB_1 wCsF_1 wOpenS1_1 wOpenS2_1 wOpenSF_1 wRV_1
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_1, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsB_1, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsF_1, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_1.1 (by decide) (by decide)
    wGeom_1.2.1 wGeom_1.2.2.1 wGeom_1.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def wRV_2 : G10 := (⟨(⟨232464098, 1042701391, 1657858523, 1156366946, 1195818049⟩ : F5), (⟨789498034, 1723889316, 1429766786, 1737981686, 1867817583⟩ : F5)⟩ : G10)
private def wCsA_2 : List (ℕ × ℕ) := [(128, 0x3b871e984a5620a766ab34a51a2786bf4d965479553130a8654344836c456b297a866b0d0eb94ae221d61c53217f6c962189778a5fcd687e1a9bf7966d2fdd1d02c619cd7d2a3bfb438184496734e2bd5be2b8b27309b3471a095c5047f9d7b13a3be27a074a986403fd32c14fcfdae703ce95b24de8fbf31009e93a447ddcc6), (128, 0x67ddbe9c13fb9e070e5501e905798d1946d6f39a3dc67ff4768d81d74b10808b41a9ae2e5c94f21947a4aca62a9cc40a7e9c8984699690902ade71f44fdd519a32284a993e7f1d9278a937954095f35e067fb7d830aa79e4087494c15cbc7d1d1c539f8f1b6fe9535f83e42b3e877fc66d21bd505935c0740963a432784104de), (128, 0x2571b0276156f44916ff980a4624de632e8d566e600e11ec6551d2990cf92d15227b2800153aebad05d01b707ccb732f0ed5803f438df4a2060853136e0ebd68176245481a66ddfa5301a7ee0131aadd1f2b55e37ce151682683fcc23fd3179629cc357e7e4087df59ad24807eeffbd91c5072a65ac0973e1041b59e5720e0d6), (128, 0x7b2ad70c049c2af6710cb8de33ae27da67b8e41015dd129d41c7383928a4b63a798c770a31f44d490c37af2c702729b75fc6c0f000ec347610a45b0243e4f59e3450213520efc0c855219f8e58d1ee2c4144ebbc2df6a29f626c3aac1ed2cc927f0999f1672ee6d039d004704a034726204576402e7c536672de40b867d0ad16)]
private def wCsB_2 : List (ℕ × ℕ) := [(128, 0x10b4d6e4a78e4c9683a99ab2219a748463e2e96657319350e215b3f2a47bd235de8e66e790543141718c4d76d02d2db3871f50571f855c76890389e41af106728431f4679531d304abbbfe95dc3ce402bafa3da3f2059543dd9972c6dc761be6085b980306156df1b69fae81c21869f57b16362146f8847407213c45e1d39cf), (32, 0x2314bd8e3d78ee27593511681484655d2a8932265da2d34957caa9b863c20d5b)]
private def wCsF_2 : List (ℕ × ℕ) := [(128, 0x4fcd874f059187c63ffc39f22e431936045d68236cee3d3831fd99db2659941778c0730d3ed3dee13ad8b2f27663b2b7760c1dc2442b02b03aeb2f2857dbeb6f50290e84136d8d6b0c0d68c241e6c24e51acc1063240c9755457777f361a459a20130b7b56fe0505004abb9f08f978de31e320d93fe95e5c027ea738050ce24e), (32, 0x15067f3a52c86b92378a03ad3bb5a73c3a8981191bbe421209974fb87fd1955d)]
theorem wOpen_2 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨2, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨2, by decide⟩) = (wRV_2).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨2, by decide⟩
  rw [wOpeningsAt_2] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨2, by decide⟩)
    wAffine wFold0 wFold1
    (913702382 : M) (1554142513 : M) (231382167 : M) (1560626982 : M)
    (204013236 : M) (1389328238 : M) (1839388388 : M) (1732447389 : M) (1896748446 : M) (803277894 : M)
    wCsA_2 wCsB_2 wCsF_2 wOpenS1_2 wOpenS2_2 wOpenSF_2 wRV_2
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_2, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsB_2, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsF_2, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_2.1 (by decide) (by decide)
    wGeom_2.2.1 wGeom_2.2.2.1 wGeom_2.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def wRV_3 : G10 := (⟨(⟨157078347, 1285094653, 86071612, 1022040041, 822200532⟩ : F5), (⟨840153824, 232658060, 1253894145, 1969402828, 771240511⟩ : F5)⟩ : G10)
private def wCsA_3 : List (ℕ × ℕ) := [(128, 0x4bfdf85b520634dc07ba4acf4b4afccf086988e42dfd96385726a2c251f57445007c6d6826e9260d262ebc8c256b054d39873ad549a3cb4749447aa71b5fc35b5ea7d120745efc686ee5355c3845757c18164c254e03752338cb7ae0395ffbfb7d3e9fe8521b58856779065c40344c770de353164fc4a76b05a7150179c91a3d), (128, 0x1f3697ca676fe50e79e896227369086e71727aa46a27843f0be1c97d4de6cadf60d4fa66413f76be2133d30027c3614a27eeb116736f4f674397a3b20f0592b102fbce0e75a5d49929c4b87436eddb8d028b5e6969a4c1da2d0d290c2afe60fb44706076278c2b740e730ef35db7e8b67263d6f5724c53bb6d0ec82c2e5ba5c7), (128, 0x70a4aac2d1ec4bc77793e4d254fae737f21dc3133bec39e45d7d98d3caa0b1105b1c3b22a983b527b52b906210f6e623843c76f157c29514154a72c5f8c208734c45a975fdab68526373af756d514be012b16cb2bf42207231a32d6254ba7c56db478de095b80527c273a7f2b320737664265c611dc239c3f25f1946e51fe6a), (128, 0x549590612670010a1cb6a45f69b82ad74cd352da61366a7b0fd48eea5aa55c29279e96b10c08544c47a5dd2a662ffbe30574045c1959bfd8560c551818233ac80b1818202cfa2bb7068d56c04e8a1ebf7e81e9ef5a32f53e3b6ad8de3fa4ae584a449f291165292a6f6a030217d5a2982353fb281887da8232b34d61171b47d5)]
private def wCsB_3 : List (ℕ × ℕ) := [(128, 0x712c05152c8f75e10445bee2c62970d1ecf69233d6f0e046ac9d7a60b5847c32d9e9d4a1cc2f1cb0f74741a6bacdb9e63637a93044679ce01d5104d24ab574c7b5a98026cb20b25512d8fa7495b177b046c49575cd9fa7109c7e8b61600b25e412155a619f2a9494adab4bc6ce0a0146709f7956ae180c33738e7383710ded3), (32, 0x70424f746f0b39992f7353055b0da6337d3476904e109bb02ef77e3b281f1577)]
private def wCsF_3 : List (ℕ × ℕ) := [(128, 0x1a3ec56150927d685ed29ea1130264765e40bbff2f0c046e5fe914400342cf3f2556d62c79e1451e460ad32d6ea50ff765e226707d5854da714e0a727506027055f7f54707da26fe3ad63a8f01ebf4d23de7f9cb47a649e608c444b23fbbfa0c0a0a0d584c47f0bd381f476e2e85076a0ac346a33a01ddf809e32a6969016581), (32, 0x15f938de213732011630222876339655377d788f6de257fd3063d98b46ae4091)]
theorem wOpen_3 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨3, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨3, by decide⟩) = (wRV_3).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨3, by decide⟩
  rw [wOpeningsAt_3] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨3, by decide⟩)
    wAffine wFold0 wFold1
    (468015132 : M) (1959692897 : M) (686846660 : M) (1202223911 : M)
    (1187294063 : M) (1560231505 : M) (533432224 : M) (1135113535 : M) (1218383522 : M) (918603969 : M)
    wCsA_3 wCsB_3 wCsF_3 wOpenS1_3 wOpenS2_3 wOpenSF_3 wRV_3
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_3, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsB_3, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsF_3, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_3.1 (by decide) (by decide)
    wGeom_3.2.1 wGeom_3.2.2.1 wGeom_3.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def wRV_4 : G10 := (⟨(⟨1128175098, 320713691, 228833917, 917539018, 458801909⟩ : F5), (⟨690636572, 2067225234, 262320700, 526419707, 1796110757⟩ : F5)⟩ : G10)
private def wCsA_4 : List (ℕ × ℕ) := [(128, 0x2848cd021f3fb4f5487a16dd5f547baa2bb3cf966dadf4e5594554f870b9f79900c057514def7c175339ef73634d5cbe0cdfc367564905ee03b2f4726fc193507e397c7370bffb5074d437d33563f2b01ca23e5f16b7d6ab443fe4046866616d7926b9ad728d074e6fb1eb8c19edec603dab5bb3253b2f7848389ff33bcb8540), (128, 0x1317046a436b708563bda18d3317eff3291afef027fa3fe41737e8541d7c4af32264c41a6b5d036f4ebec34b024b633a2bc22bf15010f935608c86c35727aba06234f8307edac785460073e4748c26380b5fe91c29da0ef0086a12c30995928f7e6858eb67fabf946faa80fa4cc7cd246713abe0442af9064501196253c707b2), (128, 0x3291567c624b62f949bd55b1435e9db40aab1f8269e8d5f100b28605670a027100b745e455c18e65252403081c60aec71c16516c16463a892a74b0af6ef8543e2cb9a78b6578047d7d6341cd090a5e284f53711b7c3840a64fe455e03500db581505099824fd34237f5855c515e9f62f0b3e0fb3715e497338e553a76295e765), (128, 0x5a34980429a450a22dc1026f188eb04e7b8e8f6b1a1d54d753ddec9015b511ee296d34414ed7350f30687dec6c1ed34e041851280d0051434eea2ca06a0492b63c61661b1018a9db73f83c8606ed283a12b07cff1ca3635c12536c623303d0c975dc7f196afdb0a22e1cb9f6659473615510240853bedaf7256de75e1a6eeea3)]
private def wCsB_4 : List (ℕ × ℕ) := [(128, 0x628e56416a88e3f34c6f29ae559d850a2e252c6962f20c7d70e4ecc53625f315442db2ea2e277b595ba9cf684514c85554e2d50067a681f478d548116ca774640b88eb6e0d80f74434666a7028d38dd8517029826887ca4f6c11cb010b343b94366059d2448214797cc751414df482e549bf7c7b5a264adb0e2bf8e86e571314), (32, 0x591525173897cb0e5aab64594c232acc2d5367d16984a0ac5551a75d62b6e3cc)]
private def wCsF_4 : List (ℕ × ℕ) := [(128, 0x3f52ad5532d190de0965254e7a80a5d24564ff8277d0d8953f0828a42505a6d6026382b90bbd590740cd39df0255b1c27508292f71f5d69a084503f245e86c0c132a477b6e6ea99f13a281ce434e6ddf71d936d61d06003006dfcd1e0a4a3cbd68ed514376d464f0262f98b57fcfaff4748782024e6a8e216767562b2a79030b), (32, 0x12458ff8159642340379673634a5d4177ba86f5312ec41c126c0388d68553184)]
theorem wOpen_4 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨4, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨4, by decide⟩) = (wRV_4).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨4, by decide⟩
  rw [wOpeningsAt_4] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨4, by decide⟩)
    wAffine wFold0 wFold1
    (1275573526 : M) (457364714 : M) (1028833968 : M) (138391419 : M)
    (1223330505 : M) (440524416 : M) (2020980589 : M) (901251216 : M) (1148271419 : M) (455209235 : M)
    wCsA_4 wCsB_4 wCsF_4 wOpenS1_4 wOpenS2_4 wOpenSF_4 wRV_4
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_4, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsB_4, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsF_4, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_4.1 (by decide) (by decide)
    wGeom_4.2.1 wGeom_4.2.2.1 wGeom_4.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def wRV_5 : G10 := (⟨(⟨2052876732, 436819679, 1229775658, 1625977459, 2076741067⟩ : F5), (⟨883053251, 2006196770, 1440864343, 774718767, 372308284⟩ : F5)⟩ : G10)
private def wCsA_5 : List (ℕ × ℕ) := [(128, 0x6c0b689a7e2557e84da24b9f4b5c527e654cdbf92fc23fbf5c55f26e354c34ee2ddd54432cd53c2e3b58765d19145100354cff250b4cd56e41f19d392024814424572b3e03886b90363e44456198b08315465be8492425de44f7eb4d21c375354d7cd07c685f53be67bfe6c0618347994370020019e4cd663917198d73c514d2), (128, 0x1f7874d859ebdf5e5930f0ea5d2aa4bd2955bb557e07c3760869c51a3a7c53fe467198aa6ac8b243761bbaef559f241e2bdfc2bf1a46c8211955e8781cb48871707754225936fea141d8f75328184cb55a90af892ed1d84c5792d059153c069c2d18230f6df0eded6e6b74c00ef50b902f4ce28e52c78b0f56612ead78aff764), (128, 0x2bfc9ba14a14aa522b506274678f9a3f06969f3939935a7c18ba51af4460c58958b1f3ae498e6a481b3aa7db572858245441a20067a4c37e29b120285381f987301bdd5e030529e613d0e24432deddd367f4e8fc3c4b5d165b583801276edf6e185c1c3c1038d96b7b08b8c136364343136260431746fa456973aa766c91aa85), (128, 0x3eecabcc1e697dda0104c74063e661b73b55825f6ef76bf90ad86ad9707afdd5468ab5e35309d99313f002162b0483180fc09e4e5790fdc03ee4ae2c76c142e073ba536c5080d6be2704f1ad3fbdc065172073420c487959113093136a04dc0b3a299c9f019ea0333276923c5e11e21420ba12693d240b513ecfb39115c28d97)]
private def wCsB_5 : List (ℕ × ℕ) := [(128, 0x1dbd0a580d04bf2921fb50d518a90c79403d869f18b607775d1e642e32bad06f164dbe95649de861685c86af02defe9a6f9d64606adf0a494d0329bf258dead54e698a7377f67a7d3becd9736d7b43d21434174d32430d69439064b066c678365708087e3bb934036e8f5e8853008b6a2eeac7c53dc5e2b90c08e5983f0fa54b), (32, 0x28509c62614538060ae66ee9131d8da31cb103f269a135855c19d5f561be0b51)]
private def wCsF_5 : List (ℕ × ℕ) := [(128, 0x4a43a1aa3948be260fe3f6d42e5852d9623f12265b48876b3b5311f614f5110b257a8b594f227c4d116b63d87ae4173271a5d34b2b93a4b63bca07372144dcd46b11e6ec2f6c1231778a5a39168641251598b5ab08762b1606fc0ab07b75cdf83f15c14778852dc6017237580637caa564d2a73a41f09dfc16064a755e4f6d6b), (32, 0x4b1e8a937e49e2ab5e2bb49b0dba0d92706d64e53ef846bd11c62ed41fdf9995)]
theorem wOpen_5 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨5, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨5, by decide⟩) = (wRV_5).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨5, by decide⟩
  rw [wOpeningsAt_5] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨5, by decide⟩)
    wAffine wFold0 wFold1
    (219696835 : M) (737865027 : M) (663421329 : M) (2073718258 : M)
    (1480899147 : M) (1133906819 : M) (412053006 : M) (391728305 : M) (1447182235 : M) (963467516 : M)
    wCsA_5 wCsB_5 wCsF_5 wOpenS1_5 wOpenS2_5 wOpenSF_5 wRV_5
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_5, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsB_5, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsF_5, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_5.1 (by decide) (by decide)
    wGeom_5.2.1 wGeom_5.2.2.1 wGeom_5.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def wRV_6 : G10 := (⟨(⟨7218597, 809287977, 1582552167, 225152496, 1659497986⟩ : F5), (⟨65040897, 75087389, 57065008, 454402786, 1342583772⟩ : F5)⟩ : G10)
private def wCsA_6 : List (ℕ × ℕ) := [(128, 0x19cdfa9425f6a7f738a1b5682d044a682293c8af35df7fe278a3d907672b823f35b4dbd33b01fe0820c70dc124c378a01a6c36d20305bf210c8ecca8143e539605ea49de5b31398f60ac78be13050ff75bd5c4e636305efd2b2219d25dec2572453e432410385b4b24665e13378d2bbf1af482a960f8bd6d62dbc55d42487634), (128, 0x72048dbb2e82e4935de7d20158cf1a2a75cb60fc16ee408a2078b4c94345cc65605c8f707ef434b34919e71272ebf74d43e4de133e8ae9017c81a1cd23a63bf91918df563ef2737308872a9d1dacdebe2c35caae4ad1f1900c5af1780a42c5aa07093bac7390cba661fe59ce14cddd7469ba8ea9765d4b9c5510e5b1259f3cc1), (128, 0x1d1231e537f3fcd32d11ddf36a2ea92e708fe59201d515686f7a92a65f582a953ad85e61511ed46c6195eae37a494cde7935e9db7487a6a91c65be716edab1a33c0a42a2536bcd8d46dd3b28699865c147990ed0109129e55af15b024fefbb367f494ad87ca6a25d783672151d2b91ca2ee1afc9267e78682cf330ed28688dc6), (128, 0x5bd14a95ebc5fe414d910835fb5496840345fb74354644c3d1142e05ba5a0b5726126773aa7d8040024c99d0391bfaf17446aa16c29a47c1e8cfa3460ab43d52212fbc77e5ab0ee63dc743737450e7571e001824053cbb05ccbb835065d897046f20a28415d1f7c01177a0f5b41571258aea7946e1414740d67cccd16555c90)]
private def wCsB_6 : List (ℕ × ℕ) := [(128, 0x7fb2873245e266c52e139b0032d944a478f6c10858529b40252f77d84105af707b47d4285c91f7e31ab84ff60aaead35106807085dcb25215c2bb34b5dd1798c5d5186d522b4ab063031b23a769fcfc222fbddab72ac94d2353680db6d398d5c5c0933762e4f72d52573733f0bb50e617c848de16a56e4b2465e8ed62975c047), (32, 0x18c051ab672f291c2c5c627d3f5cd1cc4edab7a03429e5746c819af903891777)]
private def wCsF_6 : List (ℕ × ℕ) := [(128, 0x64ee90e4508adfdb7da65afd2ae70e6a077dd71c44505ed706c711f9424c60695f88f0735ec9ebb154a6daf2799542eb2391feef02ac773e27564fb955aebbfc4317f12a3309e3f04ca884ad57c90b52569eae18204346a4119a271b3fef6e3c38427d1709b7316c73ac270365aec6ce436340a04615217c4b1b480f101c1429), (32, 0x4975c9bf3cc09b0f0c97e1e77826e3ec68d2026b2ca84d182b0fc4655054a6a0)]
theorem wOpen_6 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨6, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨6, by decide⟩) = (wRV_6).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨6, by decide⟩
  rw [wOpeningsAt_6] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨6, by decide⟩)
    wAffine wFold0 wFold1
    (58261306 : M) (1967486540 : M) (955374043 : M) (1635120818 : M)
    (1161692699 : M) (1042714890 : M) (1365018359 : M) (612739304 : M) (1108404462 : M) (1914028198 : M)
    wCsA_6 wCsB_6 wCsF_6 wOpenS1_6 wOpenS2_6 wOpenSF_6 wRV_6
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_6, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsB_6, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsF_6, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_6.1 (by decide) (by decide)
    wGeom_6.2.1 wGeom_6.2.2.1 wGeom_6.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

#print axioms wOpen_0
#print axioms wOpen_6
end V2Model.D1Replay
