import b3replay.WGeom
import b3replay.DecodeCore

/-!
# W per-query opening proofs `left = 0` and `rightValue = rv` (queries 7..13)
-/

namespace V2Model.B3Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom V2.Sound.GeomDec
open V2.Sound.Concrete V2.Cost V2.Cost2
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option exponentiation.threshold 2048

def wRV_7 : G10 := (⟨(⟨1349015308, 713766758, 1979847946, 1523482666, 1102432662⟩ : F5), (⟨1457269911, 491264549, 954749624, 890881604, 802387702⟩ : F5)⟩ : G10)
private def wCsA_7 : List (ℕ × ℕ) := [(128, 0x4b8b8ce0561c48f953079bf248726b8a0b318f660ebd5a747249a61f6c9c06b55db379c555f165df53c73a5b3927fc753ba9e946145dad08103a5cc811eeeedb18f25acf17a6c77253ca92e1234dbc6129022be17c5b82c8214b72387aaf96bf41d500031991ddf24db53bde7937fbda38299faa13c827197f4cc22e306056a9), (128, 0x4b880a3a7b84ffd41ad39680491d7bca29c3d59c299011f6128a9fd153ff263e4701c5a8236c115655d25e6d363ecd146b179177271ac4b35486d7430baf94752c735e6145fbc83a1e2c69513689389e6746515c6927fedb325390027d85f1fc22b7cb8d7ad45c1a399fe94f443d6520707bc4290fd280075a91def1238ce30a), (128, 0x6ef0312e42b3525b346553e24e85e1a608dcf74e7ccbbc9230611d665ce2c543480aa15838f22e536b3ea6634aa07b1f22b30852237275324444a1596fb30ff6519a525a295e783b6d8c50db634e438f225a8c2e116b57654039dde137df56ea1e14d4ff1636234b7e78b0da495df6f510e9a8301b9869f026a6b9bd41e298a8), (128, 0x14ffac3f715591a679d3cbe855591a9459b1af7f65b733963e6236c432f29f534b53dfb00dd2412473a1d5ab6100ea4a100ca82d28c66a887c076f8b3886849448d14ee72c9883ba26bc7c035fcfc412425c30e138e3931e454c57aa38cacf685d33fec82647fd5028ef819171fd851a1c59711871b4a6ab41315e9979728938)]
private def wCsB_7 : List (ℕ × ℕ) := [(128, 0x5e4280bc75a578cb3e4b32b470eb9af3416586836c892a6d2a495ded797216447173292f3ba820477239813960fe3772039acf6a023519e4274afbb42dbd9aec7c6212c27b55e1520b6247ce4bdc4d4c7929a4c003da84db330058f301060d703d25c617198761da5e72258d4aa6f443357b3c4a76b9c5667f075db201ab9bd7), (32, 0x1f42d7a80ea9fefc3c29d014733bf493272f1f13165115f277663dba0f591b0b)]
private def wCsF_7 : List (ℕ × ℕ) := [(128, 0x5693b33d66490d70073960737e905ee84abf91e2486609ae2ffd464b05b53ef14495d7383b3a38444893ed3803ad14c45cc53f626bdd6d075dbc0dd473284e211c644e5947d820960d92911c183df86d29a14e9e37bbcdd40a159b6a5339570f34e864543b18565968fcefe809f11abe4e418b1d5b7455f67ea7dd0a34ae8cb9), (32, 0x51d5f3b91736d0ee1c430ab761cc5c525fff391333e511230cdc9848072a9202)]
theorem wOpen_7 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨7, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨7, by decide⟩) = (wRV_7).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨7, by decide⟩
  rw [wOpeningsAt_7] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨7, by decide⟩)
    wAffine wFold0 wFold1
    (1089122177 : M) (656183511 : M) (1319255312 : M) (314787336 : M)
    (500958823 : M) (1770514231 : M) (1011897626 : M) (483006027 : M) (1077774242 : M) (800241735 : M)
    wCsA_7 wCsB_7 wCsF_7 wOpenS1_7 wOpenS2_7 wOpenSF_7 wRV_7
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_7, chunksBytes, Blob.Sized_size])
    (by simp [wCsB_7, chunksBytes, Blob.Sized_size])
    (by simp [wCsF_7, chunksBytes, Blob.Sized_size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_7.1 (by decide) (by decide)
    wGeom_7.2.1 wGeom_7.2.2.1 wGeom_7.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def wRV_8 : G10 := (⟨(⟨723623605, 731828560, 1614167608, 191625563, 882727237⟩ : F5), (⟨530706313, 33562524, 508381502, 333134215, 431480527⟩ : F5)⟩ : G10)
private def wCsA_8 : List (ℕ × ℕ) := [(128, 0x6d5131f3da0cfeb5dab680e46e9c5b75d47393c26e92dbe352dff3f1a1b1fb22568293d6869740a185e599f615a6a7b465bd8de37b7531b67a4baf246872917664e64062429ed056f2ac0443724e21d5e5f09700af9567b70d985ca10cd275271b7e93e06c6b78277602cc12a2809f5603802703f84a4220ef6e11d74e36224), (128, 0x180bb36e480706446852ce9f3c74b5813ac4d62b7b7ea2740820c4e96e40b44c74bf286359677ad555ebebe77064cb444876e8f165798c0f5381d603517733b424cd31d715c86d9b5edff6d1186fc8bd640fc207506c91d974a287ab5ba362ce17b6317a682872d12330019c231c87a91ef399845db026c4601f29fc2322efad), (128, 0x13df2f4e083a6cb200191b9f28e1fe896b2d64ca2a42c4746f48078e4cd9e315267c8637635a7de35bc840a51ab98d753eea4489275895ee354d216f5c33ec8354efb13d20cf84aa18714490396dd8a24165376910175619558b47834289c50a7fc738391e4703c3034491bd66aa21d22dbf73936459d3e96cfbe0ae7d0a84ce), (128, 0x20c3dbc642a4f92e0baf9b773fbcda082eed85c94a199ef4074268e20014cf3d4a3e8141791d13e603a5bca54247a09b6b962774167b9bd22ec04d995caa2abf5f9e87054b9cc76b6f78dd394c9682cb6c3d146e3a4c78287659e5bd0e919f2f075c8813385659a537f7b7f9193ade7101f3be976bd27f344d2ba699429301ec)]
private def wCsB_8 : List (ℕ × ℕ) := [(128, 0x3b6b7f9d52c1b9a351b0165356937bb42b1303e6728f67d50b8b787a66441a5028aa0f246ebb0cb417ef79b816c87ddd308e16c663708aa438d37b4a398301882b0f0f0049fe1c4e27eca1c662043cd7456a81f8651b465d1d157c6d04d2c24719b292552ad09b747ff7533f683e6eae56ac6be640f62e3311db04be76ad9678), (32, 0x28eeedd369bb71c7071d7fff639f994d2c6a219d371b1d3917c5d6c53fcc15cd)]
private def wCsF_8 : List (ℕ × ℕ) := [(128, 0x11324b944fffd506083e63bd430e3fc832099beb1e54b7cc381ad2de7f4c73565517126f6c8f9c15698d981a259c4d083925832556f5922c1e02f8c07ec1f48c05725e225478b9a7280f26466e9316e4261568511e5195a129fdbc0b52c60460474372546828911529bd936b651fb824484a45072493606208c34de95e4c452f), (32, 0x2ecf7b8114b2c4fc35278d101ded7b9f5b5002f34468749c52c7558a51152ed0)]
theorem wOpen_8 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨8, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨8, by decide⟩) = (wRV_8).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨8, by decide⟩
  rw [wOpeningsAt_8] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨8, by decide⟩)
    wAffine wFold0 wFold1
    (1550182241 : M) (184095834 : M) (606365762 : M) (639234016 : M)
    (1571332554 : M) (1128660741 : M) (265238862 : M) (785220410 : M) (1344448314 : M) (1380369961 : M)
    wCsA_8 wCsB_8 wCsF_8 wOpenS1_8 wOpenS2_8 wOpenSF_8 wRV_8
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_8, chunksBytes, Blob.Sized_size])
    (by simp [wCsB_8, chunksBytes, Blob.Sized_size])
    (by simp [wCsF_8, chunksBytes, Blob.Sized_size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_8.1 (by decide) (by decide)
    wGeom_8.2.1 wGeom_8.2.2.1 wGeom_8.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def wRV_9 : G10 := (⟨(⟨1756526268, 1577450524, 279693067, 345502458, 128404954⟩ : F5), (⟨1128822326, 1991872061, 147180924, 1337590775, 300458882⟩ : F5)⟩ : G10)
private def wCsA_9 : List (ℕ × ℕ) := [(128, 0x3c3959720646fc8d636d49580e86f3a351c9628e748cef2246eb960f560250a676c06eef536bbe1476e800d657aa46e47fd881fb059f00456c6e1c7f6a4a386a46b6ffbc24707c4a7e62fff00cf16d7b2c2fd31173decf6339d995c136a25fce1212936a5e4b9e702e18f5f30214c0a66fb55ab63ed170d4790e272766778b68), (128, 0x7c0d131b1d056ea00da88a190cffc2a9413498f27452da437e0c4c0c70e3531270b2e6181fd98d284b62e69026cc69cc3a2a1fc0745eb93a2b705e8b24d27f204086e158709dd3c33fe4d5964ee541b82033228f6410717e20b14533369eab8a4ceef77556f6b4b2400d90614521094e77e99be672c2936f3a0da5c87a2390a9), (128, 0x2aa65145e1cc32d228a0fa90381ba831aa552131a4893db117fcf4f76a779e4234b47981735c16219bb46b774f12fd009837d9b6250d4ec05adf6817595b31113c996cb731df0883074582a615afb4c6e17f90216cb75475e549b2e328f3b70737d8ed25ae636d601aec1d86bc686870f02042b10d106424999999d3321dfe1), (128, 0x344b2997044c60190b55c47f4b0c96081b275f73401851072d00855b019e942e0854501124bdca47637618ac0c3c4007034bc9725ffb17294696e855352c1b5673ccf5262980a49c495b4b885f22abc12fd1a207292c49d516f2da5247a7ab3d262466e3517b61630c76c5a0362bbdcd5c6c472c3e8926ec66309d3d71c4fe7d)]
private def wCsB_9 : List (ℕ × ℕ) := [(128, 0x1050acb25bb39ebd6bda329033ed1dea6891334e3d578b264e5329ec3475fd7b5bd495cb04ec0bea66a6492e571ce0a75bcbe1b5196f9c4b0b21fc2c76c4481d39da647f3d445a4e6fb5be3e19425fe751d3c139658f457a5fd84dbd2994a2b74066eeed7880a384513330f316a73c356304ae0548133b0123a2914d5d3667f8), (32, 0x4faf1d11056c0a71534229235957d3d24d4f609f690ae9b4751be1f4364f3075)]
private def wCsF_9 : List (ℕ × ℕ) := [(128, 0x6ceeee0c235798d056cd1a3f68bd6c282b47f7d715b20aa4185007b121133f1c2e7aef3e31443db03559454f414a25442d6be8107e2f25da0a872b7344c940c47a41f3f060bcf7d4322b4d9547ef8ddc06e9cbf34b3755b258ed09253d981f8f5aed8423013324a042abb15d4409d7b6080695f91e51535b29a51c3b0b68084b), (32, 0x48f1ffa26993f708063239364a9789c628627b2e1d9e37241944fd244d96e1d0)]
theorem wOpen_9 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨9, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨9, by decide⟩) = (wRV_9).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨9, by decide⟩
  rw [wOpeningsAt_9] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨9, by decide⟩)
    wAffine wFold0 wFold1
    (1993944805 : M) (1012553629 : M) (439491018 : M) (1451186732 : M)
    (626690806 : M) (643166113 : M) (1318680971 : M) (1800115738 : M) (663125906 : M) (321569037 : M)
    wCsA_9 wCsB_9 wCsF_9 wOpenS1_9 wOpenS2_9 wOpenSF_9 wRV_9
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_9, chunksBytes, Blob.Sized_size])
    (by simp [wCsB_9, chunksBytes, Blob.Sized_size])
    (by simp [wCsF_9, chunksBytes, Blob.Sized_size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_9.1 (by decide) (by decide)
    wGeom_9.2.1 wGeom_9.2.2.1 wGeom_9.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def wRV_10 : G10 := (⟨(⟨1886287489, 1312293086, 1449638822, 1918480589, 1613736534⟩ : F5), (⟨543380590, 1082105937, 632336991, 2017882320, 81860770⟩ : F5)⟩ : G10)
private def wCsA_10 : List (ℕ × ℕ) := [(128, 0x5467a7ca2ba141a63b8afd885b5dd6061e9e1010707f889207a63c7e0385f30e449dcb724073779740ace5823ea15b8747edba5a357dc04f2d7820012c84b4445f993b8e481889600635faaa66b35cb4190f5d6b49a7389f06daaeb66d16cb575aefb38856c0250c7a96ba1336d2370d445ad81148719d2e47b6ce5850ee56e6), (128, 0x74f485ee399134d71996b2381273708f553f1d3f0aba40292c4373c53d3c4bc5042883be098361690d10a04e20755e937e6c9313561b3a845937b32b1a6820ad015e379d663a58107f1d2e0338940fee15e14e6108d2f233450e530809a2cccb474aff771870e17c32c2c9264a5c6c9f20f97a3a3249e41d6027317c198b43f7), (128, 0x723f74b500fd34bc5a83e76211ae4e621da845bc5d9657497f0344452eaf939107a3c9f47158f7e500710f8c56c8ffe849bbf4277d4320da344a1592451e014e7a5b7f0c0af8561d55bdc4973f1103131a25a022386bdf5648a25ad35aad813f0fbb3c132ca2efe66d48161060bb5d356f3872af5389ad2a71b139c609a1253c), (128, 0x5b8c94de1cc2532b5d832b3d3c3e567b6215de391c75e7035e5c2d3c4f00e8b9560a3abe3f8ac9c745f398ee21f03eed05af579f6dbfce5c0cc55876296382810d3b33fc6d2a1fde26f7ecdb368a2a356fa6ac471dc3d6e034703fe84710442b7214f8b85f993e8d1851a09d1a5cd90c1b724c377145131c45422091519c0cda)]
private def wCsB_10 : List (ℕ × ℕ) := [(128, 0x427766d16ff6b56a5fc9799013a40b0f5bdb213e6b2bfce770924e5f7782c0dd3a36a845314f51724cb63bde6cb8706870bdb4323985cb19394f2bf30212c8681b20014c4083d1ff395c80024240501d3fb8339a503a4b555b680d0d7a701cef15fdac6e6041ae4c014bf10a67daf19228f82eec59025b2e185ab9dd2a6d54a4), (32, 0x55e7c7246ae2c9064f512eee40aab4e86c3cc7823f85355578096d9b47d5a7de)]
private def wCsF_10 : List (ℕ × ℕ) := [(128, 0x820a68f7940943f642c989a17e549952800000434095d65472cd995016f7ae8695aa4dd45f4d65b213b0cd16230bdca41fcab4c0ea782375141457b126d2d5d3729fe506b142767366417f50d6d27512f5cce6c37fa2afc7d5501a478546acb776671ed3097ac1922a7156412649fa406fe3097671ee2f669989d684f36feac), (32, 0x414241631398885c12ac6a2058ebc7cf5a8da3780974d22a52d8530c177c4504)]
theorem wOpen_10 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨10, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨10, by decide⟩) = (wRV_10).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨10, by decide⟩
  rw [wOpeningsAt_10] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨10, by decide⟩)
    wAffine wFold0 wFold1
    (1942473286 : M) (546203080 : M) (734726606 : M) (1669691820 : M)
    (1370174994 : M) (893287195 : M) (1059478890 : M) (1542466484 : M) (826323723 : M) (1993846985 : M)
    wCsA_10 wCsB_10 wCsF_10 wOpenS1_10 wOpenS2_10 wOpenSF_10 wRV_10
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_10, chunksBytes, Blob.Sized_size])
    (by simp [wCsB_10, chunksBytes, Blob.Sized_size])
    (by simp [wCsF_10, chunksBytes, Blob.Sized_size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_10.1 (by decide) (by decide)
    wGeom_10.2.1 wGeom_10.2.2.1 wGeom_10.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def wRV_11 : G10 := (⟨(⟨1193392133, 1750109673, 1618671799, 1139864410, 626763984⟩ : F5), (⟨106487650, 1369402699, 1569379691, 47218323, 1736210422⟩ : F5)⟩ : G10)
private def wCsA_11 : List (ℕ × ℕ) := [(128, 0x671458a05828581146e763a115737c1850234d5e789943e14b0092290c4e48e04f40cd6d30fd4c6c5077da742505acd06e54a4744219c962545a55f6786562e3574d35f368d3b39a6b8e087e7db5a6dd7cfb8ee71495f1986f86de3c5037278b3ef2b77d12f550493d306b4708dc8fa47d71442775814168218870826a6b156f), (128, 0x585662e32dddb0543e820b6b008148ed6590d167575d1bd35de73fb8498bd5287c3e6ddf70da3ec83fde93841830fb222416d6132af296df23d9b0c34a92e5815d431f99321d66b137d653bf7028128c5b6cd1b86a60dc3670fa4356492dec6b1a3bdc1c7685f4c7677d92d5423682790f3f72ee5f9c85e71785dffa0c25dc84), (128, 0xa36b81063e8eeba7e46aa4c156ed11f6fdb7c0b699812d1411d92710e4a654b7dd85154390c6ff42500a54a3b74c2747589ed72664e3bb46fcf3db928a29d9729a0809b1e9d2df20563d5e83b966c203792495356585ac0400c11817e0e0e8c4a975d2859e4b6d76676ad82792b174378c77827087e7d081ea5d409040ec62f), (128, 0x3c7c797542da20b75442909e4e6af8c940e0f51f4a65fc7e0f665472367f7a471043615b048355d33643340d18b01b03727a0a6566ebc16e15df5c6240c3c8200dd6375b4901a1aa16d121526a57969868e996a8613ceb700b5124d93f77896255c6066d326d77563c2c056342b4a32077d65e527f65049e460e1b8752ca2253)]
private def wCsB_11 : List (ℕ × ℕ) := [(128, 0x585760814fadae77638b32a52192e1b63cd295f87cdf738c6b6a5304311144c825ef091e63f0d15367d9b8f10e27d9c51eda519642e9ffc07392c5e13bfdf95434bd35404d66b7354d18728105f47d345d5e8a673907a55c43ef964c7ff12e0248757fb3463f45db1383c8fc542b97697c798e332b9462c63ab7b6d0546fd1ea), (32, 0x6901e6f1dbc4d6878e1de042476dbd22293ad83280709fa1c374e7e1b6729ec)]
private def wCsF_11 : List (ℕ × ℕ) := [(128, 0x19351123022399bf0acc43a4122732543f3f327e42743c6d256ca7497cfd93f34315ef2803e9e8916ff2cd462d3604e04735caa3208cc0c0481116f52122a00e06ae93af53fcd84b5f5f72e5708054314cb09664344960bb026da96e6730acf56fdf33a33955d1ce1a50a2ea407887a36411b4f8762998e6399ee3954bc952e6), (32, 0x4937696f78fb46b949f3d5d47d6407d55a4bd20b06dfce4b2af0e7a923a4c744)]
theorem wOpen_11 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨11, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨11, by decide⟩) = (wRV_11).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨11, by decide⟩
  rw [wOpeningsAt_11] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨11, by decide⟩)
    wAffine wFold0 wFold1
    (1770750964 : M) (124530833 : M) (1290553778 : M) (1666650772 : M)
    (463775837 : M) (470170171 : M) (330627392 : M) (427629014 : M) (2011849402 : M) (804149557 : M)
    wCsA_11 wCsB_11 wCsF_11 wOpenS1_11 wOpenS2_11 wOpenSF_11 wRV_11
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_11, chunksBytes, Blob.Sized_size])
    (by simp [wCsB_11, chunksBytes, Blob.Sized_size])
    (by simp [wCsF_11, chunksBytes, Blob.Sized_size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_11.1 (by decide) (by decide)
    wGeom_11.2.1 wGeom_11.2.2.1 wGeom_11.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def wRV_12 : G10 := (⟨(⟨1675674961, 1791134342, 1840185358, 760532079, 2032484092⟩ : F5), (⟨1582024731, 2018570293, 1861764890, 1714528911, 1665817528⟩ : F5)⟩ : G10)
private def wCsA_12 : List (ℕ × ℕ) := [(128, 0x306999370663f3a738060b9b3cf185522040794f189876527a99cf975ed471fd20bdf5c70cf73add763d3f5a06fb447b7c38b96e778eb0c05531ee4233ccb7995ca845c63a470ceb7b1752483002720529d14e5071eb9e157b9fbdc10cb1a404621be4927a9b7c84265ce4570799aacf1cd0ef711514500233d5c74c629440d9), (128, 0x131336df080020f97f3d887908b892f34a772ec049858c7c633cdaf6645534f63ccff08b0a07936b75cedc60044285203598d0202d0856794f4eeb5a3f17139e295fa70b6c41881b78b049d40ed2be1424ea444c183c3cf604f96cce59dd351d4642652357b0ed75377a44353f9c47f63990b87c7cbcbb9367feabc62b387acf), (128, 0x219edd2376c0d4903b49918c17a60604761646f1000628d5420b425811a170de21df168035b8d6e30e188188010d825d030b33707c1eecce63614da42b2561f3199efa7327b214537fb662500996805163b067f22267b0887ce769681a30888e1a1f87526e22a01f08a74ded24983b2a77b13fa33dfffa0f1d91df5e2271c31e), (128, 0x2d4adb2e6d616350534e641e27f5326777890ff52b8608084e4ebba822a403164f04c0c47dbff5aa6005aca722de48826779699a39a8bdb34f8820b17a6b09395a5530bc38ce077210962b170166490e77dc117352613eb2018d50d9512108ba763e041c5ac3c787510e8ef53d9705aa6d3da18a56dc2f310629a3fb3a6e84b7)]
private def wCsB_12 : List (ℕ × ℕ) := [(128, 0x65abcf9122eb0832ff3701b3e5bfe8f07d32c49182eee2f0043eb4443dc7b536a6883f15ae93bce5b73537965573a73622bb4d43a25981b4100336a0b0a97b76f6a95194a5bcac022b7066116a9043458aefa1962a8f0a8514e82b21e7025d93895b2e57777b8e63d0130fe735043c94a08ef06520f359b3a2d38f26ac40ed9), (32, 0x15db34c155be754f3922d5d647713c0417ff5e7d25611cb87697c2241481d02b)]
private def wCsF_12 : List (ℕ × ℕ) := [(128, 0x6f58b22b08cf545b345b24166b8e99a43edef5377eb21d134601509028744e1d7670cc182448a8001d50599827d763592db212864a67af100845075c439481450132c5e978368ab6046055032dc8f86a04494c0f4781b71c749ce69636bcc5e54a86b99c06db6e80174f2db97e72362f56e52bba5fec2e8624d616b46e4c8ce7), (32, 0x612155397641bd1d52470243158f648e5ebe8ae35243a58a3a5e4cfc4557bfc7)]
theorem wOpen_12 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨12, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨12, by decide⟩) = (wRV_12).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨12, by decide⟩
  rw [wOpeningsAt_12] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨12, by decide⟩)
    wAffine wFold0 wFold1
    (270237143 : M) (1447673437 : M) (1695218595 : M) (1274440753 : M)
    (1360663187 : M) (1450778587 : M) (19925621 : M) (577630740 : M) (2122270834 : M) (1599533493 : M)
    wCsA_12 wCsB_12 wCsF_12 wOpenS1_12 wOpenS2_12 wOpenSF_12 wRV_12
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_12, chunksBytes, Blob.Sized_size])
    (by simp [wCsB_12, chunksBytes, Blob.Sized_size])
    (by simp [wCsF_12, chunksBytes, Blob.Sized_size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_12.1 (by decide) (by decide)
    wGeom_12.2.1 wGeom_12.2.2.1 wGeom_12.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def wRV_13 : G10 := (⟨(⟨42091317, 2112756020, 627631435, 1033481993, 1609731708⟩ : F5), (⟨323478677, 459341009, 1558306841, 967976016, 171206995⟩ : F5)⟩ : G10)
private def wCsA_13 : List (ℕ × ℕ) := [(128, 0x7e2f1f4a4885ed494f9a645e2106e8e70c80bcae22a3a80645eaa7c12cec253d35381afb7d0c41421dbe7071711fc53a35fbf919437f8d735f9dff825d9dea446ecf4aee78677f053503010e435e24e47d7d0df502b28a6d68dffcd30fc1e0ff6720eb702f48f9f91f77e8bf7b0068f273401e486e5cc8b72633b0693f8bbc70), (128, 0xb7095757f0fdd3272a7b07d3114a6246076cf99385a2cfe31ec39763ba552934538f5883a736ec53ea8f7e7443606ef3e569c075cac2e8f2a3805461daf5ca364f167e52efc5d081f40d52a4eb4025c6ef6e5af2732ea957114a9923f3bd4e74249baa57811bab032a8f330435c9b537b78b93f7bb58c5527651c962fb0f66c), (128, 0x6d57df0d4cc4d90f0b4830d5756b9c6b25cd18122df31ad47d46d838480a181534e2aa1b234d3966107aa4e43e4be7c5672c2a94445754de399042b92f87fa5a4625f7ba4c784fff161496972e2006e201c319db72a588713ecea2393788cefa1a87689d7b34f09f27a0cde836d0ded95171d5c628db24503064551c77c8f8d2), (128, 0x1353d8dc3bbdffdc0d6e86a56e443f7754bb16836db6e1d009203ed41465ee01781940a01de4511e5002920209c17ed139e8c87d266f438f7146fb75610d8afa02f6d0c60a9420d338eeec3212ed123f2cde80c9534846ec09ba60df29946027244a08f46d43cda33c65aeb274fcd83d2b5db78c1f4bb3d2648234625bb12ea5)]
private def wCsB_13 : List (ℕ × ℕ) := [(128, 0x3c7147474cf707015d09b830222dd0c41d2817154031a039373c34fe5ce6aa1a2588dc4b114aa497310db18531be4d940bcc05ea63a9b6ec1a2170564383cd0465448a851d192683004522632a71bf4c64e0168f22124ee32273e8006d2acfbc67f2054a4029786a6fe9fc047f1c176808872e2e466246b14fe35f02241d57a1), (32, 0x447eca49381dc5956c1d54bb097e71834c6f94402cf0018165deaedc6683b147)]
private def wCsF_13 : List (ℕ × ℕ) := [(128, 0x785210d923b2704b1f04329a606ac95666a414eb4eeefd196154f749078d63c33a00198d1edff298702f1b8a40f156cf3fe16f01014b59206e2ff3fa1769eb4d315a50db622a69e53f51ab8b19ff303459e00768077274275d29080e2d502b15625015911d0d3bcd1e9bf12b2b27f78229ea613c1d0edfb219ea04da06c71615), (32, 0x648eb3997227225b2e026e190393238d047968e2588ca4612efb536515b1cc0c)]
theorem wOpen_13 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨13, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨13, by decide⟩) = (wRV_13).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨13, by decide⟩
  rw [wOpeningsAt_13] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨13, by decide⟩)
    wAffine wFold0 wFold1
    (472786388 : M) (673527984 : M) (857627450 : M) (413601420 : M)
    (133591423 : M) (1326055735 : M) (164124622 : M) (1216135038 : M) (853361633 : M) (710909766 : M)
    wCsA_13 wCsB_13 wCsF_13 wOpenS1_13 wOpenS2_13 wOpenSF_13 wRV_13
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_13, chunksBytes, Blob.Sized_size])
    (by simp [wCsB_13, chunksBytes, Blob.Sized_size])
    (by simp [wCsF_13, chunksBytes, Blob.Sized_size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_13.1 (by decide) (by decide)
    wGeom_13.2.1 wGeom_13.2.2.1 wGeom_13.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

#print axioms wOpen_7
#print axioms wOpen_13
end V2Model.B3Replay
