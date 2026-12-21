import d1replay.TGeom
import d1replay.DecodeCore

/-!
# T per-query opening proofs `left = 0` and `rightValue = rv` (queries 14..20)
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

def tRV_14 : G10 := (⟨(⟨2049156280, 1349518844, 961559609, 1280810788, 1156821683⟩ : F5), (⟨807114259, 426018007, 581176817, 1143328432, 426945394⟩ : F5)⟩ : G10)
private def tCsA_14 : List (ℕ × ℕ) := [(128, 0x620c96850166dcca3caa1b122f4d76cf2767c08828b3eed95b8bc5b666593654403c0e0772b9c5ed4c69799e60eb3b6e64c583770852a4014440739529295bc17d724bd3720566ec031bb35b107eb4804c73f69e5ea171c7680d6ffb5e0c02df1ef166f85f3dd88f6601d0d105ddf27415669cab159b97cf22e6f50454e75230), (128, 0x154ade4178e4fb32685e9e46d0ca4282de217247cb5099179ca831a6d7f9aae675bfa703b5f1ed91369fe8b4861c769183fb8d766d780bb6eb3b98146a7aaca4c9bcb504f981b5070a4e8e1570f7dae444607ee436562b20649f9fc35bba8c01d6af97d16c2a5e54f4d72ce75855905600a749971b8e67e4c8197bb780ed5ee), (128, 0x340a45bd3b1c5fa84f5f11980b9da3ce41872b54638158864102090c1565f45152191678565a80970e361b7f737548d06555c2b8580cbf4800ce5a825e6db4a130dd83a735e7891d03fc1c1e603131184508153f35ff19093bdb3f0d62a9c0a1111fa76d18291e130aacccdb1db9173c400f5111047deeab2b683f681d2e26ff), (128, 0x4866ab79779829555c669d4724479d813169f34c07f749633e3adc0e0237466f1f6c4b113ffe8d525aa85a276e9839e545ba471b7eb3304a772e72f514cd396173a2cfd676e081c1119ce68469d3e833187736a564aa9f4f2769498f5d45381764f319b242b1926303ec62f311b92cc52f0604c90692f9d23960c016272f66c4)]
private def tCsB_14 : List (ℕ × ℕ) := [(128, 0x6e0fe6037a3132dc1a05a8ef2c548b6b7b45ded25c00c65e1f5628b0368cd6130b49e5ef57d35fb864331f377feb4f6c0b95a6147199775c7f15b0382d6a98070de656db0ce4971c1dd75c382b1159d0178c0f2e2bb03de94b3f5f2e504d5ed1286922457254f7bc561fe758297712930bfa227974825565482467ad3c3d8771), (32, 0x44efd62b6713b26c0ca7d4283816848b78ff8aeb466a5ff01b11f5ef4e30f275)]
private def tCsF_14 : List (ℕ × ℕ) := [(128, 0x22cb0331f4012ec7fd9e35f6c92d1391c30467d490bc3db1a3bf9257f7f6b825ce347e460c72e3206053d924e3f9e070d0952680e05853c564435f6435311155df17dfc547616727f31be7c5408699026b93fe12436f66e06567c3a59a70aee5a3fd29540ff5b1368d4935918ef32cb6c9b728507d26bab1ba3e24d708ea4c9), (32, 0x1721e5e369df1253171ec7560f7a666269a96cf7160a4b604c9aecb300748eca)]
theorem tOpen_14 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨14, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨14, by decide⟩) = (tRV_14).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨14, by decide⟩
  rw [tOpeningsAt_14] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨14, by decide⟩)
    tAffine tFold0 tFold1
    (407530983 : M) (1006490684 : M) (1611261309 : M) (452290121 : M)
    (1950683232 : M) (447559133 : M) (2094198243 : M) (495890553 : M) (2088186483 : M) (509596444 : M)
    tCsA_14 tCsB_14 tCsF_14 tOpenS1_14 tOpenS2_14 tOpenSF_14 tRV_14
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_14, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsB_14, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsF_14, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_14.1 (by decide) (by decide)
    tGeom_14.2.1 tGeom_14.2.2.1 tGeom_14.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def tRV_15 : G10 := (⟨(⟨1414806527, 993359868, 1850323472, 71965307, 1508870118⟩ : F5), (⟨1280056143, 1602596701, 1590531036, 617958465, 409402180⟩ : F5)⟩ : G10)
private def tCsA_15 : List (ℕ × ℕ) := [(128, 0x37de69f620da166504f952f6565551ae7f26f52a120e432b16c7bc491b0921257258620079aa8b2777d48a981270d5492d55b77f035de9a27096806d626c6370483a40b51f9d0c703b9909a175759d0549ada44c365bd33423eea8bb7d09ee44672c517f312b11a831966a257fd3c3d808c1bf433d342e22090d60925b968b32), (128, 0x7c3444c80c436aa04cf61a736c3b3541702726bf684d5d88039a5edd2dd331003b2b0101397e091b7cc6028a2f61906e46728604220abb49637688683b323db801a6f3a10e98b0634c89f9a15f4ea76277b16755069e934b38e68fe615058e1b70b9719a6b3db8cf354da82a48a897e3552dce586495f055025b2acc2fd0a2ca), (128, 0x6f57a97f18409fae3a86a938606c7acf7ba2f2875590919c54e88db61c9d586a5cce04553959d69d39208ed77217ba9124a0d549144ccd0b4e56370422aa35625a38ef2e03ac11bd6b4b99a32b0bbbf578af7dd976b3bee040b800113e86163e360a7b870bdf38de14198e8f4caaae8c68e4fcbe5b65f35f1bd3bf71094cc716), (128, 0x609df3975cc07f06598eac2568599f028c93710144dd0ec71559c0e61ea925538a34eab6c036903726782421e1596f415eedcc02f4a722f61d9697a55efb189176eb88437f59fc119508e3f590fba255f936a1f1cebc8e96aa19d6168ad6c4621bd73737bb1d4b158ba86382e21c5376e7178d270e4dd5b3cb0fd3d0f8d7f8b)]
private def tCsB_15 : List (ℕ × ℕ) := [(128, 0x3aea38d40a80cb63492302ca0ea574b037007fe13a9de1526a1f60c30f4457754e107b9d0499c5cf06e8ecdf7a609e0d447e64f7369ee32a31042f9a5e6e4fa90b2c916242571dc15636a984045574d00de9439e59dc1c6b3fc1e0df4f2067920856843f5a29572b69a539974cf2c17469bedeef53c8018c05d7cc80526fc89e), (32, 0x1211838f675b0dcd00f897c71df5193b7143539912243e287cf6b3d25bc12a64)]
private def tCsF_15 : List (ℕ × ℕ) := [(128, 0x4a7a488746d5d3da39cc24355459ad1b1146e7e8406c5d837d0912d12b8397ea2d9f2bea117441d1675e7d08532e7ff558f0fd65666cdfe032973f217fa72e853a9dede647b5d8de0a6ba51523e57f075dd913374bfee696689d6da3686be7745df09db41375cfef2351626c33694b5a17421a2337f1b0da3c44290972fc9c93), (32, 0x1d6798f946186736586aa5950750eb757b9a3e8e2046d2a45d2945217ecd19ba)]
theorem tOpen_15 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨15, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨15, by decide⟩) = (tRV_15).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨15, by decide⟩
  rw [tOpeningsAt_15] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨15, by decide⟩)
    tAffine tFold0 tFold1
    (1932434949 : M) (998380900 : M) (1025603267 : M) (265555967 : M)
    (1485135045 : M) (569901577 : M) (1729115189 : M) (338359836 : M) (1728236609 : M) (312458236 : M)
    tCsA_15 tCsB_15 tCsF_15 tOpenS1_15 tOpenS2_15 tOpenSF_15 tRV_15
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_15, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsB_15, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsF_15, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_15.1 (by decide) (by decide)
    tGeom_15.2.1 tGeom_15.2.2.1 tGeom_15.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def tRV_16 : G10 := (⟨(⟨464172037, 607725996, 300363892, 822540886, 1090479713⟩ : F5), (⟨911313711, 647550027, 648932061, 1513501148, 1901665380⟩ : F5)⟩ : G10)
private def tCsA_16 : List (ℕ × ℕ) := [(128, 0xf3dfd522eaa38bd6dbc8b316505e73e4ee4c467689333a5143422d9263e1a00285c170573d045b23f11bbea38f32e3c684d43cb48c36c36045ab7644105d85c66cf18744442daf648be64d76e2f90920ad2002b41e7ab0c72f2cb8f6dfdc5db5bb317614ed10ba8070dd7f9787a5aaf5f3ca2442d80436b7d9b1cfe7d26ff4e), (128, 0x75f6fd8a5770f03544689eec2a4aa1102206f559702efec1512c3af5691f00d62973cc1d0cdc562e3435675e41b532a947d14c440c2e1da11492bd39159afbac7ebc689d2c8541553a7df70534e4af4762cb711b470fab7d08552ab230a951a00e3b56d75003fc2a5a3e31a3743bf152039f0b101333532c67b363ea278242f3), (128, 0x3241c6a052e67d0567c9c82478e76bc0706cd1b1342c4fbf07d4d4457e2f73073a2f9cbf1e7c8ea2216b93c70117769d60eb60436663f381584ecde92711bd2211fb60b8145f94cb71a7648d607291ca65d13e5d537aac6649697e1548317d094a3506f800a2db4b3250623d7fa93e031bebf5f36ac79dff5fca05c430360696), (128, 0x13df0d91636f3f339847dbb1b8cc2862a1b21d922a23a343550c75d53ef26310b7d39a30c0304a8557be3a569f7a12c0ff625213ae5313c2e669549216035566def1a563ee7fe207882305a631f4a836ff987ed464c3b027619dc2e2047d8af49579a4e55d9e0b737bc8fc9337431654acc606f5761b21844a21493793ff62c)]
private def tCsB_16 : List (ℕ × ℕ) := [(128, 0x71747cde2b788b7d738fdd1e0b622c7c6fa3453b7c5dda1772bf3b9a74cc83e117c5798036f9ed115741062d3f66e8f6703cf9c80b4d1c7e185e2d532af4b67518f3df10593d98216d10b94802231787398aa9275cac42ec4d21ea3a73f0afd20f6b2f1037d97d3d322103213be96ee47b8175e866704f734b30fdf47bc6b505), (32, 0x745a9d5b31955353339fd06d30a93d8878bfb8ef50d0385d396c71bf50ba29e0)]
private def tCsF_16 : List (ℕ × ℕ) := [(128, 0x63ee496064101527332bb86278f102db6aea30a313c7d74104b37e1c114d47ef1cdec91309d7f1ad4517ef437bf81e817814f5a962df85de16df4dd42a5f62a454e38ccb78d2eb5f3565ee515b510ec8095d20e915aaebdf0b2a0fac3e300b8c211b0065188ad5094e0fe6e90b7248a34a3052202ff2c5304d85c17f2850461e), (32, 0x7c5a07142daffd2544acba20eadd7596e3158362226e10e5836df9b7ffdabb2)]
theorem tOpen_16 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨16, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨16, by decide⟩) = (tRV_16).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨16, by decide⟩
  rw [tOpeningsAt_16] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨16, by decide⟩)
    tAffine tFold0 tFold1
    (960550400 : M) (1572663972 : M) (1607421116 : M) (77932189 : M)
    (327511677 : M) (419413726 : M) (488088027 : M) (2014709736 : M) (2006162573 : M) (1368872252 : M)
    tCsA_16 tCsB_16 tCsF_16 tOpenS1_16 tOpenS2_16 tOpenSF_16 tRV_16
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_16, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsB_16, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsF_16, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_16.1 (by decide) (by decide)
    tGeom_16.2.1 tGeom_16.2.2.1 tGeom_16.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def tRV_17 : G10 := (⟨(⟨1187679685, 1933094516, 1305198378, 238906739, 1756338444⟩ : F5), (⟨219274427, 857425575, 541557700, 1685836908, 1614963587⟩ : F5)⟩ : G10)
private def tCsA_17 : List (ℕ × ℕ) := [(128, 0x4bedfe7477b4c32579e8089078b2c59b486afc187fe7833905e75e0877e475ec190ce6191ae2537e3d0074816e27837f55c4938808f3297a484b5e1171eb5a65206f817530209c5421f23e8b11af6f6c10d264343011f8c568cdd6b457b8681a7065525b6a69020671a36adc3b3dc61c6a7b4a043a29679b37c3ee1b7ea4d22e), (128, 0x3c13dc9d16eaa4cb77a9a7000c587c5c7ef72a004cec9a12762783f7555acee84e560c2f63fdfc2c188f4fd64b01a87f1c4a31cf63730e3d36fc37184004fcc2581219b2010c94e503d069ef3b210cd837a0024b0457227205025b8d3ac35a0e7bcdc97219c0b96c217c4c2326343efd75dc12571f52905d066b423c5107f4a9), (128, 0x28fc84a51e7d5b9e3b530c3929c7038f4c8d045a4eb1325b2bd3136745b6361907cc324a12b544a800a36f37278d76f629bf79a318aab8273676e2150969ae342a7e6b9c35a442875c89f2aa3f1dfdc8538a1bae384f2f7239b9e80e751ab58828293725624e16e65adc51615558b1417f238e2157ed129d6210880b0852ad65), (128, 0x7d94f7717e6c26457e82ca1c7e6b929318e1f4915fa4f0220729c6c8673b32f8437e1462252caac03e2db6c537223eb2500428812ef616683d91433159ad38526371a69f4de743c86072e89c47c2a99a1db7787b3c1934dc271d0030489116dd56525bcd5c16586943f9c2fc4d7b81f314774fa9273254f8408ab4e2380495c4)]
private def tCsB_17 : List (ℕ × ℕ) := [(128, 0x607bca676818545b2e7a5e4829f967e0759ef1d45a60f4ca2574040c181fa18c3396b5480c803bfb65d6280819c126ee24237fd67ee3cfcc3042385b2d681c7e1c9d6783716bbe117c124e977903a9c23c86de9a6830c1464952fee62aed5c75074f434624e4ff64739d0f1e76e9fd770a36804263f86b8c03fbbbbc629a8f90), (32, 0x23f4baff38bf09b10cc1a1287d90f3847282178f3b9279e141ead1b5665afaa1)]
private def tCsF_17 : List (ℕ × ℕ) := [(128, 0x46e24df5562f063d0d73d6814b49ee6c1e6bbecb0135cc3950e330980f18eea30a3de4263d2b4a32273d87ae40db7c6413925c6415d5666b020a095c7b21d24e260542e12f6c11f036da118e6211de012d0f1e8e407054306d3ed37b11294520271080972acc4aad4ce2acc8248ddb9f1bd3c9da4425320523041e8c19c50924), (32, 0x1797eae976c3ac3d310c8a7f26f0bfb716cca8d727eba0bc4be3bbe6055adbf1)]
theorem tOpen_17 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨17, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨17, by decide⟩) = (tRV_17).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨17, by decide⟩
  rw [tOpeningsAt_17] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨17, by decide⟩)
    tAffine tFold0 tFold1
    (1212445621 : M) (1410948956 : M) (1029343865 : M) (1759284909 : M)
    (2137259616 : M) (1250068863 : M) (1939258824 : M) (1151270180 : M) (270079479 : M) (1175930991 : M)
    tCsA_17 tCsB_17 tCsF_17 tOpenS1_17 tOpenS2_17 tOpenSF_17 tRV_17
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_17, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsB_17, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsF_17, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_17.1 (by decide) (by decide)
    tGeom_17.2.1 tGeom_17.2.2.1 tGeom_17.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def tRV_18 : G10 := (⟨(⟨1193257869, 570829474, 827382639, 952600973, 1970176063⟩ : F5), (⟨1120547688, 1844641215, 1865356799, 1907480038, 1879672608⟩ : F5)⟩ : G10)
private def tCsA_18 : List (ℕ × ℕ) := [(128, 0x1b5d2aec05ada2374a475b514888543073833ec665334aeb593062cc280052a4136012956ee2e24a546babbf377a633f3eb4ce4555aaca2c23ae09a536a10ece3e1fb1955ca7cc4b735371433eae8c6b32ba18d04679630040591eb723028c04102eb49c394f278634e071d82c9751c802d5b5446d12b26745eba96859c1d1bb), (128, 0x6e4b978a1371bd3849847177180119a77631fa7f772a7d4977dc1409550873fa4b2f8ca2073c26ba390c117602fee84a737a7b7329e1c425082a32732d9a066c070c6eb21ac0ba8b39a854bd74aa460e7cc2b3aa4788a2843273bdc71b71886868beb19d10891981272b255566539484117afc7b4713da57013511e949d44e87), (128, 0xf8639176237f0df02fb3a187248a0b3348f5e9207d23ed214a914657b0047d8270bb59e141dffc66c38776a3412d6d73fd2740c7e205b1761af142d43b7bde02c4eaf70046cf94420c93a972cd531ae112088c721826de53cfa1b925aac7845666859520446ecd178d695d556833c50609605d8223dd49718fcaaf06b4a3900), (128, 0x726ea1470a48461f5354af293bb890353bd9b753514d631711d5a5c75d64bf942371136636f6fc066197e5d563dff8bc361ab7693eb0c7f512d4f261395a3a2f7a1ef3676a9c8dcf3386646a6843d3ed58fadc7a41ba9e681006ace975c3c23d1516f5c71a6ee4545d7423e258f1b1df046ae0df48a298b9285aca5a2d7f082b)]
private def tCsB_18 : List (ℕ × ℕ) := [(128, 0x71712f9d378df94a564c2610518de28a6ed907af1ecb6b244ac9c3d5049711e41851cca07e2a49c729233b63576819f65ffe15a453fdaf504ce302bc2afb474067e0d6f15af3d6981104d4fd1b93d16a16b5eb1855d47978307a88523f4c3cd75a00671e435e37526722268f7ced39513f4b36dc5e8260aa404201dd40afc007), (32, 0x214d475e44f0eeae6703e14f301e7d226cabe78842719c523c6c57bd21872182)]
private def tCsF_18 : List (ℕ × ℕ) := [(128, 0x796b7d1767945b4e5a3148525ee91dad1d0bfda07b3a97ae0560da06386125eb19ce0a107e7fdc1700535dbf5c9c03d2093052023e5567af2ba84e0242b3a4cc0f6aa0ac2f62f2227a1d2b221251b73831888ec06542e74d7924573e1fff24b04b787bd11e673ed620d61b423e75fdfb510cae9426a084dc2d45bd642199fa86), (32, 0x2bf9d595023617d2697ac9ea6fb33fcc18201a4314a35e337fe62f93679638ae)]
theorem tOpen_18 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨18, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨18, by decide⟩) = (tRV_18).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨18, by decide⟩
  rw [tOpeningsAt_18] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨18, by decide⟩)
    tAffine tFold0 tFold1
    (2051436107 : M) (1461020667 : M) (342664956 : M) (264255037 : M)
    (730547398 : M) (1655563762 : M) (681305536 : M) (1716530335 : M) (1902608957 : M) (1282130610 : M)
    tCsA_18 tCsB_18 tCsF_18 tOpenS1_18 tOpenS2_18 tOpenSF_18 tRV_18
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_18, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsB_18, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsF_18, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_18.1 (by decide) (by decide)
    tGeom_18.2.1 tGeom_18.2.2.1 tGeom_18.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def tRV_19 : G10 := (⟨(⟨1824807363, 802299055, 338089678, 868264435, 1407887208⟩ : F5), (⟨1521055845, 2046274284, 58311574, 2132005301, 2018292648⟩ : F5)⟩ : G10)
private def tCsA_19 : List (ℕ × ℕ) := [(128, 0x10f95ef244a203c6459ea2aa58a68b2d60468cc03e930cc27f19de4d742edd3437321016460ce9042b5fe67d66b1a11a60f81632403645740e0563df1aa4a6606f33ab6176e2c1b45f41d79f50dd005f6ba0ca7e41093bbe3074834b704f37e550deb4fc269ada8602dbbe01643af5331851122b46c59ef57fcbf8182bbe5650), (128, 0x556e94ba4c1de9de05edca385e1445433a29d52f356ba09361f2488a35dbf6ac10f921161554e4342b9aec2d22fcbccb76dd42a04db7f9ac33a106ce6c2993a429d8fbfe3f039e025429e6bc09ec73a056dd26af56924e4b3b2c1cdd303ded0f09621ca334f0066471a866954854e6800c8a5be66496eee1483a9dfa785b04e6), (128, 0x3cb574180c747044774985cf59d753717f5591ae633a1ed5170927477b77fcac118f318b3e39cc817ac97f2601a3d75a0f14e43e22f4b09e37b3c9ee5574b99d71d107653e67661e30bc4d626aedf34b1e3ebc0312b04bd55fbea7123169104e02b5eeab3df58c06607bdd1f400213bb4dcc34b81203e4cc238d122757338981), (128, 0x6df7c66e0c80f403259e418024f0c85e08bdacb87c2b7d034b204ba13eee8d1248afa5125eec2293584f611f6736ac4479f0330b01ba6e597092a4f03f4628002f8ae66e6b190af1590a69ae7baa6f0d31d0fffa737d4d9a212fd77a63d1b5621cd4395866e947bb019637943c80e6882ce579f2714297986b3945f10772c9ef)]
private def tCsB_19 : List (ℕ × ℕ) := [(128, 0x13df7f022eea5b2328872f435d1a533c1d280aba5543b83f4882e1712491735e246b31ba03b5f232332c16cd6c3444cb497d9e376211882a0b0e6d204ec2086f1a36e3244ddc41fb47a24ef81170da8a3176250c2d2bd0e0373140d252f75fba7527b2bc7a6b404428339481334da18b6be58e8b56aca91b69710ff925344edd), (32, 0x968ca9b5ddb829b3484af7965ad3ffc6acbf5b5385573143f6e68ee5b280ae3)]
private def tCsF_19 : List (ℕ × ℕ) := [(128, 0x1c65dbe40079ac9b272ce07f06f976884dfaebbb6f0b8b0d73b736325f04770137d2f1235fd3c14231331a1c4a0158412f49a8b44144f4814c1da1383c6a94de12addbfc589792dd7468c6e223d927ed43d852d5746e757054dc7772265a97ae4908a45735eaa46e67600fdb1093b8eb2af081c22f7ee3107aedb8de2312b8dd), (32, 0x2590c65b090c2e4c346f265738a686e42223ca411a080f2d6612cc9b1e2f5078)]
theorem tOpen_19 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨19, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨19, by decide⟩) = (tRV_19).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨19, by decide⟩
  rw [tOpeningsAt_19] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨19, by decide⟩)
    tAffine tFold0 tFold1
    (999208822 : M) (1236635857 : M) (1313674279 : M) (859977687 : M)
    (1256197713 : M) (338703689 : M) (481500353 : M) (1950139095 : M) (2142169263 : M) (2028176291 : M)
    tCsA_19 tCsB_19 tCsF_19 tOpenS1_19 tOpenS2_19 tOpenSF_19 tRV_19
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_19, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsB_19, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsF_19, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_19.1 (by decide) (by decide)
    tGeom_19.2.1 tGeom_19.2.2.1 tGeom_19.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def tRV_20 : G10 := (⟨(⟨1091385897, 50269743, 2127694053, 1055440143, 587513256⟩ : F5), (⟨1542378575, 2058249955, 1045786151, 991237749, 257417197⟩ : F5)⟩ : G10)
private def tCsA_20 : List (ℕ × ℕ) := [(128, 0xe87bbe018a4aa201459afaf2d02e1637b623bb96e400a6a48e7457f6331a7dd61ae22d01a27b96428bb8065067c226b73dc762c10ddb9f86c69a4e36313b0d2434412160864c0ba0a48966f760f230d7aaa52e813b1dead47960ced3dd778a705a3f93037f4ab2f7270601f555101b96bffc2b52261274b287bfff8208f222d), (128, 0x34fb2da93686d8bc163b064749cdfe5f50f7b5e93d3658696ea9c82544fe67ee20f7bc5862e416bb662856d569fe5c452adea5ce00ac3d7a71d199f04ab20e0715c78b07722d9b6f55007e6e34d05b3c2ce612301e7799d93f7b0240292c9da5443315c9523de25f016530a05d43737c659feeaf7a2d8f260ce9e78741ecd437), (128, 0x5d3ed3481994ef451f3aed5e2b28636a35346b246714a117180757532977cbf15d9e83f06070b8bd2c1d533636776a4a6ebfbc5b137766087900adc31022be6d4570117b4c30a9cb61a3679921da48f65fa4b19b56d5ed5a3de9a1b34249d89468b49227413688063121ac3a75fffa10654c11160775f1711228f7c508831c5a), (128, 0x607d05956d195ced71fbe876146839352477e8e26ab4d39835297fdd2e26dbdf02d4855c3866273c5d6a360a4bc18a233e279d364820834807ffc5c81559ea8131a51efa652672cf42ff63ae7ed23bab015a5f007fc2e4566e8170c734a7bf846732714258c06db510e3d82b4931d10c46a5ce08522e79343d4f563e09464067)]
private def tCsB_20 : List (ℕ × ℕ) := [(128, 0xd6b0dc874ad59882077134d659df8141b5bb6ce2504b5824ec864bb22f7932b1d8600a7370f8cb63918ffd0302267a93fb23a0a372c801b558c150b3d483cff7fe7a1b04effdef7716e967e04dfd035487604f9375c6a5c19dbbb2e54f9f98931d83f472a153d422377b5766ba969240271ae83165d29844322212378797e13), (32, 0x24ade5dd7e5d676c7cf47ed21d348a1b1fd58b283940e2e63f7021bc7975f3b5)]
private def tCsF_20 : List (ℕ × ℕ) := [(128, 0x286b2509563d3bb20926eff142a673fa1765255041833dff0545fc8b319f27c8615e47c03ebe10394a16d2de171e08393d3905d566f8a45707e4d37b0d2bea922cfb042b434c20c26a089cd0553b85f2760de416070b91ef6913da4214627aaf60bf63a431a53fd04da8b3d763fb66ff2c95c26d347992bc575f18631a1254d5), (32, 0x42347fac5f71d15a6cf0f217542929064bdd0076665da3c53f7c182b23e306f6)]
theorem tOpen_20 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨20, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨20, by decide⟩) = (tRV_20).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨20, by decide⟩
  rw [tOpeningsAt_20] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨20, by decide⟩)
    tAffine tFold0 tFold1
    (559293093 : M) (112539646 : M) (393345822 : M) (1923069507 : M)
    (1014350936 : M) (425714320 : M) (1462461784 : M) (567933248 : M) (906073923 : M) (773326389 : M)
    tCsA_20 tCsB_20 tCsF_20 tOpenS1_20 tOpenS2_20 tOpenSF_20 tRV_20
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_20, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsB_20, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsF_20, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_20.1 (by decide) (by decide)
    tGeom_20.2.1 tGeom_20.2.2.1 tGeom_20.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

#print axioms tOpen_14
#print axioms tOpen_20
end V2Model.D1Replay
