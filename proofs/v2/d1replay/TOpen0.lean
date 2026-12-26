import d1replay.TGeom
import d1replay.DecodeCore

/-!
# T per-query opening proofs `left = 0` and `rightValue = rv` (queries 0..6)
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

def tRV_0 : G10 := (⟨(⟨1403411593, 967139798, 1983397056, 1219363217, 852885313⟩ : F5), (⟨1051359376, 1164415727, 1748035240, 68669810, 444463179⟩ : F5)⟩ : G10)
private def tCsA_0 : List (ℕ × ℕ) := [(128, 0xcd4f1fb69f52c3e41baf3245474b388557b40b05f37a2602639443f420bf07f5eb4913776fe6f5479221a1579020bc26dea87ca5bd1ba380e79415e0f6e5ff034c1f8572c06f8236d738ce0051d64344cc0d2607aa1cd4f650987d50c97e49420e568951299dfbb5e4a0ec6119ad31b2f06a4fd577ecc441fbbe60d636d45c1), (128, 0x2783d179390174315481c8d279b82b8f5f5dbd3d7cd76205384e4b796eaf619d11b746611a3f470c22783d7e3ca9fcfe27841e3a02fc183673f977a558b16973714eddc95f38afde529a130a4dcb8e751c66f9c1207fdf9f774cfd9122a56efe0117684d2a4c6dc35b2cfbc55d02b7b5127ae7d4441d96ef08d880dd0c04fc09), (128, 0x532a0adb397ba55f31b38f6e5c1abe015a48becb2787f9683d1416ed72ecb5fb22b27518304409f864bd016b65c7e6201933459a21adc33a5a0c01a4256e383a4779661d01eba3cb7efc7dc745d305be49c40f966810fcb7603e9668270de947229478ed622720166b89e5ed3f5efee152eef56d27f5b2583ad94631514fb048), (128, 0xe825b1f71a4592d5cb98e8d0f23a7e26d7ebcf97d0ce82c7963370774192dac0cbc663734be991b3fa7f80b1e00e3e778157e5a5e907f0023ea2950380a2ebc2e35c4f948224c5a47474c5b6f6fc2510f0daa5d16f269493b3864294a8064e865e366152a54156648acbe5351c73ad41ebd5ca6174292873c34b52d3b8e2bfe)]
private def tCsB_0 : List (ℕ × ℕ) := [(128, 0x293b05a34893485341c543a950f83c7b00e4637f53f5b9b33ddde81e10c221511f3b430365c0b85635798e330d397f9821bdfbfe4d594fd10e6ce604409fe1e95c50d38f7762b48049b152975de12deb56fe27bc3974f7ba6ac2b8b6734776884b2504a65bc50dfd07d442cb0db085a82bd726cd027ad2a135500d053474c805), (32, 0x27bdda151edfeb731e495486105266657726e49503f22799318dd6c37bb23bf0)]
private def tCsF_0 : List (ℕ × ℕ) := [(128, 0x6ebf9cd126729fff63c536b34cdd633605a782997180a9e92b7d33d836dd1e9a7034b58533412849566eaf9512cd19465fab2ec16776fd426955615414b597c43f25e513086f47f45a5a3275733ab74033f2e8815e2ed7596cd9aba72fc9c72c77012c2c6bc3559f5f5ac9ae636b29136cfba9f528daeb5c0def4b9e7cbdc406), (32, 0x5f714e2e5e42b95c6f25470a182a518770a8208e6d94d6fa578ed45f5869a867)]
theorem tOpen_0 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨0, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨0, by decide⟩) = (tRV_0).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨0, by decide⟩
  rw [tOpeningsAt_0] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨0, by decide⟩)
    tAffine tFold0 tFold1
    (410561756 : M) (132473275 : M) (1754459881 : M) (775603739 : M)
    (1890836657 : M) (2145921400 : M) (2146435261 : M) (1339185864 : M) (678108526 : M) (1715066350 : M)
    tCsA_0 tCsB_0 tCsF_0 tOpenS1_0 tOpenS2_0 tOpenSF_0 tRV_0
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_0, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsB_0, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsF_0, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_0.1 (by decide) (by decide)
    tGeom_0.2.1 tGeom_0.2.2.1 tGeom_0.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def tRV_1 : G10 := (⟨(⟨1417093518, 1916748933, 1393640949, 172056678, 2051496842⟩ : F5), (⟨1290183991, 1371509818, 539201699, 1999897864, 337482434⟩ : F5)⟩ : G10)
private def tCsA_1 : List (ℕ × ℕ) := [(128, 0x1e67abc437c95d3c13350a001358174b059613c804f4c8e13ef69bd127aa9971214da51940e61b093ddcffb514211a2b0580081d6d203a515c5a06f324492263440251b5176b6b5a3a2f24f5088ca07d52bc21e93120ccce4487a0712ece6bed7227c35e1a9b87fa7a718e793d99d9b52f92333d72f125c429744c831c9a1886), (128, 0x7016e4f7883714317fad10d2261a25a217210110e30541a4c718e05351b9dcf6deed84f5c5405676ba291fa2198c4eb4bd9a5861efa4add2ce709ed323d6d9a501e55de5d8bb86c07d8fa817583467c6d9e11d451644809087ff360241db86d5346f65611e69a2445f4c7537350c03a6ed16a38021fd2bd24fb39b8076ace5b), (128, 0x406cc5225080a2d83d4069f70c44968410e192ff50c2577d3d4ca1c71ea37222615a17981943e673005b6d20603669294a18f4c56546faf336a5e73b4b60907c7d191b3b776b95bc5bf18a7f4c3291290365e7231f80609b5e0dd92b1b6114c93069a16c5dc57d8330e561b33175e2d439a446c934f34dbf4cdab4914d42f4c9), (128, 0x39b95ec5071fb8a5500112560c25375b27b9e8762a18df0276c529f93d5f64287d9d7e27010885597ccf640669473a20355224bd4044437809ef174b77575d5850fa88683864c45320d4d5142bff10a45c05aff530832fff513421af6e54e5747ade317441f7df507752650b659c242c7a4774474cd10dcb75cec42e1f56187b)]
private def tCsB_1 : List (ℕ × ℕ) := [(128, 0x612b6b8d70e48d31762812313078441e62e008380d24b810195373fa5c1094445ad483df2c7a642d1fcdfa4e0d8fdb2750f92cb9041a45944973037117bb438906e06c423629370333081c2d1f77a3b109936e5d6fc553ec2e8e97ab44645770139f4ada0ef1c8774829f1b4302fe67a485fda8d61289a6243f817366add8f31), (32, 0x1ac345202df11c8872fa58284b13a64f63cd3170067909fd3c87603f186bfbc9)]
private def tCsF_1 : List (ℕ × ℕ) := [(128, 0x12e2705e32d2a4e64b256a34369dfbc735c3d70a7fe1325e21fbfea74928c3645390f38b7a2dc5b83732523f273ac05e6f4ca70b75ea39526da5e46e0fbba9f11bd537dd3294c2361f6398394bd23e3d4ad7070b68815d836a99cf1b4ae762c4351dc2b16a2c172f00750bdf7063fc150c5f822809f71f19370c8cb80ecdf48f), (32, 0xb1056326e767ac737a513e85ebbde8d1f46157b69bd1c6a4538fa4507f616d4)]
theorem tOpen_1 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨1, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨1, by decide⟩) = (tRV_1).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨1, by decide⟩
  rw [tOpeningsAt_1] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨1, by decide⟩)
    tAffine tFold0 tFold1
    (1555015187 : M) (306883428 : M) (537188749 : M) (984464820 : M)
    (911725989 : M) (1519430363 : M) (923314627 : M) (1846516335 : M) (243162205 : M) (448229076 : M)
    tCsA_1 tCsB_1 tCsF_1 tOpenS1_1 tOpenS2_1 tOpenSF_1 tRV_1
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_1, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsB_1, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsF_1, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_1.1 (by decide) (by decide)
    tGeom_1.2.1 tGeom_1.2.2.1 tGeom_1.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def tRV_2 : G10 := (⟨(⟨662121823, 770077057, 541282596, 1624898970, 1775933807⟩ : F5), (⟨241201016, 286529804, 1415726416, 690153471, 1926176192⟩ : F5)⟩ : G10)
private def tCsA_2 : List (ℕ × ℕ) := [(128, 0x1ecb67916f978a1818fac177210bb13706b344f10a2baddd2a92c4af2bc6466343e33b501ce4e33b5d79fbd101074f8f7412b6b20631ee38206f0a4b51d98eb9200a9624608c97da35d545163910571923362e04015d79b70e78c12d7ea424d3497291673793f5167accad0b02cebb44149c253d01b920e50992444522500fb3), (128, 0x579127c80fa21bc6518b82e204d7f6fc721dbc9d36a95f9b645d2470787b870827adc10e04f8b5844897f6490e7bcf4c47d1af694bb28a82546e2a81552f53626b65a6704f2c11746db65eea6e909e0c067d501768618537188f434c5ef11ffd3d5eafe641d3fc846317a7d459896fcb48080fb2196990bb47e99b2e0b72505c), (128, 0x4788e44903b5022b336557e227c9747e35969e5a5c45ecbe479914262a49b26d218454a24a457af84c53dfc32b830cc66143bbf7133845c96f7379ab06a62c3b07e827092735deac0e3e4eee3290b75641bfb5497012fc2c2d0080b77a5015ad60fcdbdb18b947bc6caf65c868193f396f3083c54b534bb378c7c65f3cb29312), (128, 0x3fa269300af08b836ba6eeec5e741e2a62446f2c21d10a07081135924d4dc812006c473439e602c205953daf68213b1248f7026a3158a0bf7df9de111382a28f5c2538582187454d11541eba3e7252190482f01a14c7db5325f192f306ab5b8b3d2091c265297fe9530e3c1177635cd76a7a483830eef6e644797db04d00a6e9)]
private def tCsB_2 : List (ℕ × ℕ) := [(128, 0x58ef505f7ea7701610a210fd649549bb2d7df1fd6bd0dc163a296b5255adaa0b0e5b8f0506ba031d518b49ac416f16a940b0739b7158538d02fc254634ceb68901381b3a6f41fc3b2479ec4c3602e46571fe3f3775030d4802793f021a8dd4b6697eaf8158ee453e1253c7832c9650fe0ef767f93267986b4b4dcc4749ad71f5), (32, 0x39c33e37140ffdff5f2ed33253c16ac560112e1d371ae7185827cd47158b04b1)]
private def tCsF_2 : List (ℕ × ℕ) := [(128, 0x552efbd923aa09e7049fb3d41ae93eef734d99af6a1a78563f66d6a93b6867ce12e2fbdb5ba294354b79575e6aa629c855adebd66cc49cc0799e137e789503ec6c56db4177bb39605bea97f545fddb7006fd453448e202e87f58094100d1821c60b7c3b0625474a550b036793cf58e0908ea0c056f0ee7732df8977243ac727a), (32, 0x312190154fee28091a1cab9a4cf13ec824e092404a18c3935bffd7293b8fb3b0)]
theorem tOpen_2 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨2, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨2, by decide⟩) = (tRV_2).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨2, by decide⟩
  rw [tOpeningsAt_2] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨2, by decide⟩)
    tAffine tFold0 tFold1
    (465890409 : M) (935461953 : M) (311272653 : M) (2118774716 : M)
    (1908405370 : M) (1186512705 : M) (557165394 : M) (1037480028 : M) (1775355814 : M) (1868220876 : M)
    tCsA_2 tCsB_2 tCsF_2 tOpenS1_2 tOpenS2_2 tOpenSF_2 tRV_2
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_2, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsB_2, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsF_2, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_2.1 (by decide) (by decide)
    tGeom_2.2.1 tGeom_2.2.2.1 tGeom_2.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def tRV_3 : G10 := (⟨(⟨1843788568, 2000371412, 2108196862, 813493911, 1307547917⟩ : F5), (⟨271176120, 406398488, 1554128474, 1820288261, 2124069656⟩ : F5)⟩ : G10)
private def tCsA_3 : List (ℕ × ℕ) := [(128, 0x6089f58b4d35f0f567c228463dff48f84c91fb251c7f79e54e8bb5d9245a9c1b71dd4116284f58631f229fe1011bc1f714a6f64c397dab815eb271236f09c7f44d017de014e69a2a5202db7f0e5bf5065c9a97b9744869d531924b55248e575c7fd5619a29ce4661295f796274d8aee3318456144a6a2b1d6d848cea304484de), (128, 0x29b118655cf0f5e97b8ce9514c4bffbd5d513354453dccd40cf1eb5a3b1c01845b0cc7c471a69d9b1a52af6e0c5f7bf32629f9f934f0289c17b22cba5d391e895a4ababe26118a8f546c7f286a16a7df13ca293a61fb62b21648e9b27b52e4a80d818ec02ca0506317088ea038a110612cdf95eb2539a74c4e3a6f7f5c1db450), (128, 0x12f57a176d93942d7adb51751a25d83b4c0c352c0550565e77ee3f3f5f6fd91c196da30b460d4c82664d85d95c2418000a5fe1a8263ae6390e20ad3e1c2fb4a256a1d02916dac8e30555d44a0a11f34e0f075fef6e7f4fcc7ba968ee7d8a0f64328d7a966d81b1454da70a456f34480b0eeee4635859707f51aebd1d10643248), (128, 0x5016a21103e3b303180d4e0f1996351e6e23a99f27fa0c777040c3c2301cb92f010566375b1065f27a79719955b78c9b791c4fea7c7bef4e60c8fa8f66219f163781d4da04f4563504abc0393979443c03e4d0915769daa663c8d2e35e0a23ac180297f00bb12cce2d544b4625af0637635e13ea2d64f37a1331952b479fe39c)]
private def tCsB_3 : List (ℕ × ℕ) := [(128, 0x53aba9e1337b120362fde39b6d8c64451889142d762b7301218aca1d43c27a0847899dbf3ecd05901249135374602f2e1936aa014c11184b5aa89c671a6df7c55b5f619a23a357387993310e6573ac1f13f41bfe3f9bc84c7a105a0571d602502f0e8066413b0eae276b0f9e11549de0785bd0c756abc88105728cee14b09ebe), (32, 0x65ed52b05cb9d4a8458ce2dd78b201ca2c76bfe80978aa2a7e7418ca1f7e421d)]
private def tCsF_3 : List (ℕ × ℕ) := [(128, 0x61dfa61c4c31822e3b231acb317ddc0c3e1a362d6896c777410bed61352cddc670e97e147a433b2c70d6d8c7552286e628af0af96dde8fda5525b4131eb4482d5891cfd103177cd36c1caa570001cf0f1947c36e75c215e91c9c3add7fc2e793070e6d9109a8022b53b8aa256f4c1262327c882e1a9e03cb0953b8663de9160e), (32, 0x40a16c461185c0fd4037175345492d174e40332b7f2fd9eb6d38ef1076425d3a)]
theorem tOpen_3 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨3, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨3, by decide⟩) = (tRV_3).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨3, by decide⟩
  rw [tOpeningsAt_3] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨3, by decide⟩)
    tAffine tFold0 tFold1
    (342064703 : M) (1171863686 : M) (419665980 : M) (1982359132 : M)
    (1920086377 : M) (2088169619 : M) (1791120872 : M) (2050288003 : M) (61156695 : M) (1401278410 : M)
    tCsA_3 tCsB_3 tCsF_3 tOpenS1_3 tOpenS2_3 tOpenSF_3 tRV_3
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_3, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsB_3, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsF_3, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_3.1 (by decide) (by decide)
    tGeom_3.2.1 tGeom_3.2.2.1 tGeom_3.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def tRV_4 : G10 := (⟨(⟨1508833004, 595414077, 920398866, 985997683, 480726203⟩ : F5), (⟨1198961125, 409213715, 1388984772, 430080349, 100888044⟩ : F5)⟩ : G10)
private def tCsA_4 : List (ℕ × ℕ) := [(128, 0x26d644253e589c914387f5e97500e8786f7a1e8444b90e83120fe6d44b932704759e52bb3e0aaeae0450227672adafe62ad7617d0bad1fc76551086603c1d30e1f39e4f47167ed5b49ccbbff7e91348d131d44862f5f71136dbdd19a71bf99364eb9f31541680be42d71f38738652c265b7a852901e434dd738967bc082b984d), (128, 0x22dabd67263b01030f588138120986e96a6809a2193794ef145b05a60310aee5377ae9221ed392132caf5c274a9c72343639e01a7a2adbf85adac75006e129d80506fa6f33fa465155edd27f0980df2566bf34084ebf5c250ca22a5b337f98c26bb39828553839934b7d721200fa90a71ba71a463da45e053e23123c73b218cd), (128, 0x588e87e11c26f1bb33a935097a947a4a6eea01a3070906000fda529310172b3c1fa2481d29aabc89480e7feb3b06215849d722fd678dee3d7f34716228976c4911b7b5433d7b78ad3b4670c7698b74ef275dc2037f44ff1b53931f7e4a0f9bb628e5d7eb4fc57d8f1d6ede285627dc856153777c48c54773095a90c4015af5ca), (128, 0x3cdaa6011c26dc4570e9feee76be640531cf79494370fedd2e105a6f431c20d62958424802a60dec21ffa52e01b867092c6cda896a6ab2a335dd8aa141de76bc06fc65bd2864130d57c1fc00039fe90814ca1eb5088f950f3c7b3a1f5c1d64954b248bce7560527364d246fe75bf31d047ba30cf3bfd4ce6512bbae75dfcc393)]
private def tCsB_4 : List (ℕ × ℕ) := [(128, 0x40dd824e7d29361a431aba091d9bdfd958964f827098641a6e78369a7ebbcd80215898723d2651670cd431ac2ad59f607669d3870094f6963915a66233078c831b674eb710cebdcf61f78ba87f3fb0c60ad5f9e1251ef3894144e67343e9620045dc064b56f91e6831dda6762db746946d17cc166b59629d258942be1d4a5fae), (32, 0x6a2fb9097b35d40c13415a93453308a3732b68b303786c185de6fea751bfe6ac)]
private def tCsF_4 : List (ℕ × ℕ) := [(128, 0x1b013cdd4472915a558517f93d744a6f0fd9ad457518df1e310191c344d2a2d675dfc196794e3d1a3b772fdd6facb33b0f4de04738081e343471dcfe60793707057ae1185d30443d7d8494a04b8cecc423f46a8c320bdf9d390e141a53a4d3db41ba502075e83d3848a140624598345633e98c7b4169d1d300ae77705e5acc9a), (32, 0x448e3ca203447b4c02755f6b33f415aa0b80d0d769943f217787cb1978e9d59b)]
theorem tOpen_4 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨4, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨4, by decide⟩) = (tRV_4).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨4, by decide⟩
  rw [tOpeningsAt_4] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨4, by decide⟩)
    tAffine tFold0 tFold1
    (1375873979 : M) (1282688662 : M) (1299295286 : M) (1556187365 : M)
    (1441076596 : M) (1843283283 : M) (1240477209 : M) (260064295 : M) (2024183296 : M) (1589675805 : M)
    tCsA_4 tCsB_4 tCsF_4 tOpenS1_4 tOpenS2_4 tOpenSF_4 tRV_4
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_4, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsB_4, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsF_4, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_4.1 (by decide) (by decide)
    tGeom_4.2.1 tGeom_4.2.2.1 tGeom_4.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def tRV_5 : G10 := (⟨(⟨1860992501, 2073081834, 161754022, 735371512, 1602874745⟩ : F5), (⟨1876857043, 1010511861, 544496698, 355840602, 427186287⟩ : F5)⟩ : G10)
private def tCsA_5 : List (ℕ × ℕ) := [(128, 0x7be06dad0c4af14d434c35b73efc092975b163e008a9410d449675c04538025e62d3506524ebe610504368167380752e7390726b44bce59455234cb23dca413774359545130a27ef2529d2c15e4354190e2b36035c4ba955253eab455f8ebb5566016d883f39a7f970985b554500b5cc676040243fce2fcf76936a2d3a1c643e), (128, 0x1af3e9d338ac76c8323cd6374be024060e09db835d6c1dcf2e237e6a370421c21c202ecf1f7084893ccd5c82520f0bf96e4ee4a15a705dc72569a04a719ae1f4573893041269704b70ab77a16b26351715cdd32826424e7e2f7f96902be45edf463cfca114238f1a0a3397102d43e4437de29b23344d81b416bac9f206ce8e09), (128, 0x6861766847e33d355d0a413a46ab95ff6111b7e2319e67af13520c150b75403e58ff18ed59d10a9d3187cf251ed252e946281696343141f9487a162c26ef18c01ebfe3df1e2f7ca06cb760b80dfb309a2351e61364fbe77970529cac0d30609d0207bbb45a3f1fba2867dd3f60327da10106bb93392fa11148ae1ae01383cca4), (128, 0x4da7461b6163bc1b04fa9d7f3d77f0b06aa7d5771a8a020a50200d906275ffaa53bf7f01609421e70c92971622d616bf0a53f1ce0d6eaab104d4f8934e66256d6c9e10861810ecc17dd4c323125ea80c429432d67fee3acd496d015a5ce078b80625a78a5b33368638524b5f2eeee6c35f0a73a30b657c1230a7ba8e0825218d)]
private def tCsB_5 : List (ℕ × ℕ) := [(128, 0x72d93460355174382add1625456d4a7958f2954b3c403c955b449e1b0d081a044b990e804053651019a18a3e25d8f9331870188071d3f4426990b35867ede1ca4bfd95b24fdb39ba5b09d68b27dbd9e645973a970b4047765e66b07f4a2f4874363d63c54705e4935a9cc52b3e62b2e47432d441494dc6976bd47408102e75e5), (32, 0x38a484af03b7d6b77ef7ceb42ef6cbe96c1354c5770e963c2b3a55025643d5be)]
private def tCsF_5 : List (ℕ × ℕ) := [(128, 0x4951394f2b34e5ed63f360b054abffd33e212e545ec46a027d0140982a6a533101bb68e651a9b9d16840aa8a1f5a4492187274a344ad808c113c72802c2a22101fbf6623192d666664e4aa89421963533606c7982186615908ea9dd77782805404348f2f5c7913473489da3a1a136a750eb73724211e50b978c6e03340b7a8a9), (32, 0x960c4ff00a9f03e554bf8284eb88e5271a1e7b103d9dd8a7d7f1d0556ffb056)]
theorem tOpen_5 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨5, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨5, by decide⟩) = (tRV_5).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨5, by decide⟩
  rw [tOpeningsAt_5] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨5, by decide⟩)
    tAffine tFold0 tFold1
    (1043085911 : M) (901323962 : M) (2034826982 : M) (1382057058 : M)
    (284574333 : M) (986505914 : M) (2004891358 : M) (1356280259 : M) (1888958975 : M) (388995094 : M)
    tCsA_5 tCsB_5 tCsF_5 tOpenS1_5 tOpenS2_5 tOpenSF_5 tRV_5
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_5, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsB_5, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsF_5, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_5.1 (by decide) (by decide)
    tGeom_5.2.1 tGeom_5.2.2.1 tGeom_5.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def tRV_6 : G10 := (⟨(⟨1717915285, 1667872514, 1152285048, 205797284, 468653242⟩ : F5), (⟨2040792738, 1909689426, 210564709, 110988296, 1031953396⟩ : F5)⟩ : G10)
private def tCsA_6 : List (ℕ × ℕ) := [(128, 0x10b0cb4c2e888ca923206a21210121da3728833075558437674f4dec6238569428f96eaf6c66aa703a9e90c91179ee7c5de5fb3d065077a0221c3c46520447474f133c712de6fbaf6c85101c5d3073d132468b9478af5db22550b4014896a57e32644e8c5aa6a28a76f4174b7045069f610c488b13c32cc472687ba7688b5f6a), (128, 0x1eb2f71a4b4b209c15826665001a7e0d11feb41c05785d8c627e3c112d68a184318d89f16902e7796228feee64845eb57f90c35047eec3fb36a13141589965b2531802864d26e68764f2065c3bdf7a544781709a0c225bab0511148c436e91477cc4f8340512faed7bf8c0bc2a42033d0f6d7874085ebacd68f8c8837b4bb577), (128, 0x2f096f3125710e1921864594009dfdf12b740dc52246fa68256055541e4ac02360cbbc98712a8ec36cbc21af1c644b5a41ef255c211f465322b3437c611df6d80a63fbd50c0b0f5310ae7b9e1df034342c0318dc6635e0c63324ffb167d3e68774a035ba3d2d8f5175e56b2d4497a7d844dd3473134c8def659f53bb3c13547a), (128, 0x4a21c2a11c1ec2d0382602f5666cf43158b9f9a913e0e626499c647135997247572590331b94b9fa1ce39dea1732aff93e2ef7337ed5d9764d71009e4ee0ecd24e9a91a2163e53857aeb03f47f2d082f1fb2902c5cf12f02600bb8ee78ebecdc54254fe7357ebcaf0d1faf5541184bea1602d8d2631342be3adc170879afd3f3)]
private def tCsB_6 : List (ℕ × ℕ) := [(128, 0x4aed94a3e5ec5da20805dd75a8408c12f0bea176f806a5529b397b82fac179b5a754479603374590409c58d4493397f1c1edb990db25ea57d2e4ea022da64934d6ec7bf0c25c84f5313ae7a27dec43921948e91756ef58c623bf7067b2693e20d56d1110ab0ca2a1f5bb88f5e01584e6d6f19dc12e17fa35a092082553004e8), (32, 0x29af244933f94e807ed1726221ae88fb475e381c6b076dc865d85ead229587f0)]
private def tCsF_6 : List (ℕ × ℕ) := [(128, 0x728e90c9112c707611cf2890525f335957b1fd7a074d0ed40a3a67ea142a0ca67bd76ac825dcddb968e77c83475a78d1788d96a60e270fbd0978ebc3497f5642160793541590d1d32f50a9de26cb3e213af999112f5470b132a25de23e3dbf853d24d0ec5de6a3d952cd7f1b5407ba71029fa531611f912208849efe7550b8b6), (32, 0x3bbf99f6212dd507fcd5d1761111dae45dd8fa00f995a74686e1c991fd5e365)]
theorem tOpen_6 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨6, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨6, by decide⟩) = (tRV_6).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨6, by decide⟩
  rw [tOpeningsAt_6] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨6, by decide⟩)
    tAffine tFold0 tFold1
    (1596077551 : M) (1956206011 : M) (1099030376 : M) (2140276094 : M)
    (253447337 : M) (255102939 : M) (616982197 : M) (49129621 : M) (2064561689 : M) (122957014 : M)
    tCsA_6 tCsB_6 tCsF_6 tOpenS1_6 tOpenS2_6 tOpenSF_6 tRV_6
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_6, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsB_6, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsF_6, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_6.1 (by decide) (by decide)
    tGeom_6.2.1 tGeom_6.2.2.1 tGeom_6.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

#print axioms tOpen_0
#print axioms tOpen_6
end V2Model.D1Replay
