import b3replay.TGeom
import b3replay.DecodeCore

/-!
# T per-query opening proofs `left = 0` and `rightValue = rv` (queries 14..20)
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

def tRV_14 : G10 := (⟨(⟨1240640995, 102557561, 1997004026, 1950272345, 673843092⟩ : F5), (⟨49978479, 980969863, 913868478, 2000611838, 1514737593⟩ : F5)⟩ : G10)
private def tCsA_14 : List (ℕ × ℕ) := [(128, 0x545a9cd0581a14c4b06df0c18e5e7e45de84acc74965e71451ca04a2872e60846d985032ad18dff1b6818752f2d1849695710c541d427fd1c7f24493be9fd0d08b0d5231ac866f5605065ad184e7dea56f948656b8393985e858bf014dc22b84ccda3312452bf837d7aa605543f0bab01cc892025aac32d168d014b4e7eb0d9), (128, 0x1f3d414a2f6abfd45682268a0b8f131276cba0545dbee18f5ab95f4e338a5eac3a22a72d0e53ea1215f57539266d0dd67aef780f05eaa71d58e3f4a81c7c59fd3905ce1758916e4f043331b67ce1ec0f42ebcb8f56af62517bce02676e443bf63794f6570e350a7a739b5b7732f161686ec7399a33f1d89f2265b38017130d66), (128, 0x295422243d8cce5f2c9601f2193c3d0516d5cbde18a7323655125d62165e9a2c36d43a3d311735ef46ba2fb34b685bec7e71eae1048854550153c701538bb11870c6fb6c376844932291459809ebe30474b2bba174423acc66631c640780cabc13be9699181c66cc14da4e647c2ee0691bd8b69b00d137161560704120c0ea29), (128, 0x306fe79525f4ba9b523b76933f319eeb18f52c0a5f82411c2ffba7d24d4a451b7ad3f5843bc3bf3f2db9361b4ccbfdee12db50e668cf232a450780650ed30dd456a8c0553cb5637e6b7902ac744d8fe11194c1b25b5d91ac7472bde31ce5ca7151321fd66e122f8422bf1be216cfdcc93679ddcc2e93d1990ebb8b8836717ac5)]
private def tCsB_14 : List (ℕ × ℕ) := [(128, 0x24e2af2631d7153e0e2b855d1dee39985d7a17d713291be67897c1c17328b9fb0300f475379a467478ad5618417dc5af11c9193e447ec8b238195f6c655a194207046f215fb09dda5f2b4391386043b45283c17e7d8a7580597732c447960ac904560f9f621ba98443da52f61427b44e2262fd10139700c10d26c59d4971285e), (32, 0x3cdfb8876a57411a27c3adbd76f5a5085fa25ff4582c0279068badec1b5782c9)]
private def tCsF_14 : List (ℕ × ℕ) := [(128, 0x53f721277a1f7b13749b790f6e1af8ec0e275e6f0100645602cb659768e223ca007ec20715163fe65a010924365635825cfbe3230608da9757a6aa2a143b71533add16b20a17d30e0bb5108b1ba133f935c0af220c1c5b2d7089cac636cbe9c64a640e1a0eb59c753432a69e2afb50b87cd4ad521e47d98744c7bc1173a5a8c6), (32, 0x3a716860743249e266939cf21f5a09986970e19079284e1a10a6b7181a889de5)]
theorem tOpen_14 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨14, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨14, by decide⟩) = (tRV_14).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨14, by decide⟩
  rw [tOpeningsAt_14] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨14, by decide⟩)
    tAffine tFold0 tFold1
    (981638903 : M) (1386081848 : M) (317320192 : M) (1150447946 : M)
    (1197379751 : M) (2067172851 : M) (743896718 : M) (1371417691 : M) (762712183 : M) (779109318 : M)
    tCsA_14 tCsB_14 tCsF_14 tOpenS1_14 tOpenS2_14 tOpenSF_14 tRV_14
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_14, chunksBytes, Blob.Sized_size])
    (by simp [tCsB_14, chunksBytes, Blob.Sized_size])
    (by simp [tCsF_14, chunksBytes, Blob.Sized_size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_14.1 (by decide) (by decide)
    tGeom_14.2.1 tGeom_14.2.2.1 tGeom_14.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def tRV_15 : G10 := (⟨(⟨568454159, 276051212, 1130523044, 1090984616, 97586975⟩ : F5), (⟨378818435, 197571765, 1740412046, 1604947199, 808603419⟩ : F5)⟩ : G10)
private def tCsA_15 : List (ℕ × ℕ) := [(128, 0x4d1c1386174bb7b53131b8d54befc917000db1b23dad0923f8ea5e31e13beda1df7fc234bfa95215c7111d638de40f43204f68801ce9bc110b64a065030bfc30f63ead01a81aebe04cc5fac260e39f451bced961063dd1f3ce1331d264de7770642311c539255855227954540214a994311df532cb3f7bc4d899df849ccbd9a), (128, 0x77e77aa942b718314560b4585b409f013292ea0e60ceb4fb430b6a893cb3eb8738ec536e606b96f85e2e12167d9fb3a77cf4a5027afaa4c82aad03051d4101d92c6538f7510fb5ff228c356c007e12cc0737bf20352b327304f346300c43e5a471b4cb372df66cbc7c16ad27093b20062035506d1f579635019bbcca435c7ac0), (128, 0x890f5eb6aa294ae7a90144e3f37709b4e44140f7f79a1970b668b882d8f0360367339b5118508bf2190ec582663d45c1bd8c3d52480049349ef1d7454f22a8f249cf9dc25d7b0474324b81611e39e682a51966179e8e8d757bf3aad1b3d8e5d3c8ac8a73ea92c766d9713a63c4c4a583ef740ac64892ea9395c82ba10539f8f), (128, 0xad158a43d16000d4927580a1be44bcb5d9fead04133bef6154f042d0a44a62c17b9ecee260997c94c9e1af5488130837c8c4308638cd8d279c62c9d74f60b5c02614bb8050bcf1a6140d436238d1103118e58487418f93a35334e712dc660e154b4384f59d9ab6a720dde1e1b2ed7286966873f078e59126d29c9f118128d9d)]
private def tCsB_15 : List (ℕ × ℕ) := [(128, 0x623a6ba968366a4f4962b00e06e5ecf93dd13a0a570345e744862a9332bfcb9301f91b092c91d07e2d9d3e8d3ec81a1d522988ff000f70da7fb302512580156916c84b1d4d5bd70176fa95f50b250b18442e6cfd10d19ad31f86b27e732cf9304e352854542372202cbf849e7622925c5a835c0d6dd5998119ee7e1847cb08da), (32, 0x64d8faa16751e8bf2377e25271d9397e625c92b21dfcdf4308dbe7465513ac67)]
private def tCsF_15 : List (ℕ × ℕ) := [(128, 0x681c5f9066fde83e0ee45b3e23c57cc064f5932023b5162229851a3c6bfd0cd9198a82fa596e469f352bd1e46790fc6f67691bff2138285b1428ae404a3a63e1229c85c449f3a8f202c9eef935f574ed2c168e2d27d712814c455dba2d53124f7b7c6dc64a21c69d1d58e76b51c674f416bafdc47281feaf5ef156607d5c4813), (32, 0x50080c374b503fda7b260691644ee13b499b39ac0367f777655b8e6759b6c59d)]
theorem tOpen_15 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨15, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨15, by decide⟩) = (tRV_15).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨15, by decide⟩
  rw [tOpeningsAt_15] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨15, by decide⟩)
    tAffine tFold0 tFold1
    (960068817 : M) (456343314 : M) (1385271414 : M) (1851207733 : M)
    (1055097279 : M) (83566791 : M) (2059668768 : M) (1153421489 : M) (466478008 : M) (532536377 : M)
    tCsA_15 tCsB_15 tCsF_15 tOpenS1_15 tOpenS2_15 tOpenSF_15 tRV_15
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_15, chunksBytes, Blob.Sized_size])
    (by simp [tCsB_15, chunksBytes, Blob.Sized_size])
    (by simp [tCsF_15, chunksBytes, Blob.Sized_size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_15.1 (by decide) (by decide)
    tGeom_15.2.1 tGeom_15.2.2.1 tGeom_15.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def tRV_16 : G10 := (⟨(⟨193306946, 40442066, 1850816725, 763841973, 1659777758⟩ : F5), (⟨216475242, 1871453595, 622990214, 1087024773, 855691302⟩ : F5)⟩ : G10)
private def tCsA_16 : List (ℕ × ℕ) := [(128, 0x572a433b0e2cd92872eca2835bfec4c214fa767d6ff652100bbc3178346d1a895ca58fd719eac0651ee8446b5e327db55d01ef22042e04737e34ef965ef120e8721f7fb94ebc9bf93056c68e265da72b16a90ab44ce37a8d5c98d72f06e56a6c4a2c3e1806727323387029f9647a36ac7cc11a6b6c427e6515c27ea1354d24f6), (128, 0x3b7021a00a9704740431e15c424b01790075bc631d9a75870049807914fb4ff47666e1257c41b4af599489a254387d5d75b247cc280ecaab3f864eba7c82755100ab58035f95ac8a1a2b78f02bd31cb517d2ec186ed4dd6e4b78f14e783dc6e66d1c70d561b167a345f3373065eb6e145ca6efde563f646a496757301c37b236), (128, 0x6565524455204c7330cb64d15912953e3d3a93831cc89ceb12aa2789562a7ae3112ebab251f1d8a842d54edc71f1e4dc678ddb3812557d9e6e0eac7e4ba841b17c197cd7514c508708cc64fe4f26891223d6aa94634f70f778c320131fcac9d01820516c08d7e28c7df239c02375ebbf12ea0f0d21f8311a4cd4d0473eaddd3f), (128, 0x4f76f48e2e801bc346d155b8611c12bf689bd0df2156e9f4476d9aa146632b7109143ef408e6235421d6e644181edd1b391390096b839fdb0ab6386e578fc8027ebd50f704cc404e3278d615331700f25c6ee525324af70a6bd96bb1699c209d135331a557fc820d1256e2a861baffe174c6c3c155e8060720be78df60e6a691)]
private def tCsB_16 : List (ℕ × ℕ) := [(128, 0x2fd20be62b522e27cd31cd0000f700c1b25f1b820b4d9fe1d9dc0382fd428ce3bbee0d267be36ec4bb9944b5ec57af87757afe55af2b0ac63f927ee3a89dc665f75ca62763dadd61dfa2ab3055e3afd27a6cd7344ce1d216455843d67913e677e2aef9f5ceb548761244a404c76272b08540f025171856114e6271311c2fbac), (32, 0x6d6dcad53053b9a20028c02c3932b5207dd761fb6eff955b4efb3c89150c8459)]
private def tCsF_16 : List (ℕ × ℕ) := [(128, 0x72b3465a59d3c0f60e834e7b680b33ef41a486220cac03cd7ddad7aa780d27041482fd4753b025c2188c67a11c9ba0875c0223a941a758f1701f77ed37e92b75658d0d3f586564a53721d09e676db22a643e7a8074db782744a2b3246ec476cc779d1a084abbfa0c6dacf0a9222811ce2fc6774c0f6d070c75ef8b45559676c4), (32, 0x729d56231057b4362f18e9de3a7c8d06198f23c55c7ad97f770305a57407cd4b)]
theorem tOpen_16 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨16, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨16, by decide⟩) = (tRV_16).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨16, by decide⟩
  rw [tOpeningsAt_16] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨16, by decide⟩)
    tAffine tFold0 tFold1
    (2106207773 : M) (135831213 : M) (1011069094 : M) (22430498 : M)
    (1023430648 : M) (1721381620 : M) (1276811504 : M) (615578046 : M) (1798807120 : M) (639736882 : M)
    tCsA_16 tCsB_16 tCsF_16 tOpenS1_16 tOpenS2_16 tOpenSF_16 tRV_16
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_16, chunksBytes, Blob.Sized_size])
    (by simp [tCsB_16, chunksBytes, Blob.Sized_size])
    (by simp [tCsF_16, chunksBytes, Blob.Sized_size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_16.1 (by decide) (by decide)
    tGeom_16.2.1 tGeom_16.2.2.1 tGeom_16.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def tRV_17 : G10 := (⟨(⟨247526153, 403070638, 1292829983, 1110944371, 1104780492⟩ : F5), (⟨1719793449, 819880584, 1468428463, 1328098569, 1891691266⟩ : F5)⟩ : G10)
private def tCsA_17 : List (ℕ × ℕ) := [(128, 0x463b1877138495e30b5bef6a30d6924d2336ff1120bd37252a71c29c2553b3d322a3ec8e48b67e134887f23308aadb364f158fc658ec483154b2cf5b4a24b852521a34ab31bc1e2913855e4a1982046d35c020934675182604085e00652772090290c13a63f1ded20453cae2456ad41449ae5e4d5b547e2a7bd5fbbc616f077c), (128, 0x251f36e609ab300702dceac52e4f17476ec9124944a8f4e818fbd4505cb8e2ba2a44e95c4b8afd1d3cca022277a1bf8008a8cb865ae042642573ebe609055cd22c5b6479419bfc1e76b416e25a77562355c304672118851d3adc0aef3e47420b0386c956125fc4ad34d7b19147c786bb6e5f912e16dde1f620535c270b2ad182), (128, 0x252c90624acad7444d82f46477378b6037d7c321615743c962b12fb87072ed7b104013eb3f003c697d1123de21fd3d947ba2f93102b42ece509910a70a99dcc10de0c88c0fd4cdd14bc259be2e4e464532fa6a12623ee21c1e9123d1349140376dba0c23100777357ed2b2a9542779e611b2b03d64d49c83300717650760371f), (128, 0x6c0c6d39348923083b6020173c9aebfc4a8c10e848fa955c09369a02281349bb584869ca279b8c0c475e23b13b350ba0314ececa45524b1652597e6a701333120719b9bb751e851f61d208eb60535fc1666dae9e55bd96716328e9405c6d388e065190156d037bc430764d9707e696f061db095e1482e4547d5c3e3a5e08add4)]
private def tCsB_17 : List (ℕ × ℕ) := [(128, 0xbffce5a69ed40300ceac67c68227b2a2520d20c2ba6edd215fd333d7c387ab764ece72170e501336ba092066d3e4d0c7106c66478f75b6d275ab7c9080ddf18006dfdaf657e07f474185f4438a5e73b0418866647d588ac334454a91ba101895d745e1245398bd75fb5605b6b5839fa3a99ab5051b259321c4ce9fc65023be7), (32, 0x161fdd226bec89d91114390940f5417971405508100a3cd32b78e89d7aebec6f)]
private def tCsF_17 : List (ℕ × ℕ) := [(128, 0x3879794c47353d1e6094071f0dccd4ad3876382c37e85d9e3b205e3a56a2649f5df3be1442d9680065bcf23766800a11046717ec3a3365a23f7f71812b13959c0a2ee1ab7847a6396400181e37be63ea6601d52466441e705cdd155d16a393205db6de742fe25f1729e6f57f198fe7d978a908975896c47c451438b82aa0d223), (32, 0x3dc635686fd080210165fe576f270d32118f28eb1881c89e4c08d7e260b48eb9)]
theorem tOpen_17 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨17, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨17, by decide⟩) = (tRV_17).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨17, by decide⟩
  rw [tOpeningsAt_17] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨17, by decide⟩)
    tAffine tFold0 tFold1
    (1165069770 : M) (787211320 : M) (535603999 : M) (414623854 : M)
    (1995314690 : M) (1107520223 : M) (1748637411 : M) (1436220136 : M) (1327032054 : M) (525928888 : M)
    tCsA_17 tCsB_17 tCsF_17 tOpenS1_17 tOpenS2_17 tOpenSF_17 tRV_17
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_17, chunksBytes, Blob.Sized_size])
    (by simp [tCsB_17, chunksBytes, Blob.Sized_size])
    (by simp [tCsF_17, chunksBytes, Blob.Sized_size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_17.1 (by decide) (by decide)
    tGeom_17.2.1 tGeom_17.2.2.1 tGeom_17.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def tRV_18 : G10 := (⟨(⟨1634425061, 1956177187, 514879912, 1561848170, 972549241⟩ : F5), (⟨1788512866, 644405942, 274703885, 419643615, 1148180938⟩ : F5)⟩ : G10)
private def tCsA_18 : List (ℕ × ℕ) := [(128, 0xeacb2d0613643d463c9fa729a8a3d751d2e8fc02672e5d22d7af5d428211c9482b04526e78c04c257f4aa81e84f93966d139414e6f96e86b14bee3765b88f82fe573a62b2959d10262871458935c6529bd82b44b872e0d3eea18da2859967e070ef1e81795b06532c084e770ad8392582016a73885ba5460feecbc2b2fbd20), (128, 0x6622cd136c01e9aa0a473b9356874b854d84c0287cf44790632681402e3e8e24725cfe9b313f0ff5504d07a366c8809221c7d0da12963b3a0187c03145b05804660579dd6e08d8f34493166c23edc4ba119000cc5a38760d7ec94ecc6ad936b05fbea9ce791370ef5357660d20ee6d9266b0bcc61a40aeae0e88f0983db2ac59), (128, 0x43e9fa370b3651b434561a496c01ac5e0934b8d33356b2eb7985532a304a44bd4655711338fbaeea1e31a1e631fc0166617191633563d7eb134608bf43f7945866e161617268524b2c06e737594130c30e0ac1392febbae070335f8a03438cd14c7226ee2a2b819600829f72382b6b4814fa9e9f4dbfaa3011f3de1f0d12efe7), (128, 0x4e8031a76c8966912ab507f7694b89222accb64b32dbaa50432125777a4972b257fad671325a9f926f3c859a38458f8c1938c96a05716d722bac147c149d592241d4064b05d153ac09890cbc4d7bc7eb477f112d7ec1d6766f5c89fe1216e199569cb3834e34d6e57bd1c358105de3dd00f583b05b79c1b55e769a87518a5189)]
private def tCsB_18 : List (ℕ × ℕ) := [(128, 0xeb1ba7162cb4a25217f626a045917e37d2baa92198fad724018365025de6a942d3fdd955449eed821a8c21b05a94aeb7fdb12363e3901d33ce96b1b6c037f000db0a6a97fa9792f40a96c1b36276dad5bf402ec6903f3da2fb02d3506933a785567fd2c32d2fd3677d0882c014f6bed6595db3a79569a6a3df1be4863efddf3), (32, 0x4c062ab3021d797055665c86197657bd23db5d102a838a6040c5869f70b4d759)]
private def tCsF_18 : List (ℕ × ℕ) := [(128, 0x25b381ea4313ba08607effea452c092b7fb4c09541ea3191728297a2560ad2d3192ee5a11aefc18e22c4da764afa41b67d516bef209f2b02054aa89824a1c4446f04385134f22f9d1ae801db27bdc2ab195484e22396d3ed497f5d6577cb90bc3ec1011e3fba2f8264bfb1ac23fd7974755df39a6a5ab74a50ebd82a29a3b1c4), (32, 0x435944ad01bb32950bc8efd974e8485e040b4d09287acbb479160b3e78a8dd57)]
theorem tOpen_18 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨18, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨18, by decide⟩) = (tRV_18).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨18, by decide⟩
  rw [tOpeningsAt_18] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨18, by decide⟩)
    tAffine tFold0 tFold1
    (388420024 : M) (1345918673 : M) (1181523121 : M) (1436279003 : M)
    (2059671864 : M) (2053323625 : M) (1811280256 : M) (2003479854 : M) (1302652762 : M) (175098059 : M)
    tCsA_18 tCsB_18 tCsF_18 tOpenS1_18 tOpenS2_18 tOpenSF_18 tRV_18
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_18, chunksBytes, Blob.Sized_size])
    (by simp [tCsB_18, chunksBytes, Blob.Sized_size])
    (by simp [tCsF_18, chunksBytes, Blob.Sized_size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_18.1 (by decide) (by decide)
    tGeom_18.2.1 tGeom_18.2.2.1 tGeom_18.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def tRV_19 : G10 := (⟨(⟨769526940, 1105068441, 132704797, 645478255, 1833526909⟩ : F5), (⟨149553649, 1451137316, 312772746, 1030786337, 1963128362⟩ : F5)⟩ : G10)
private def tCsA_19 : List (ℕ × ℕ) := [(128, 0x7ab2aa134adb877a259f4cea62c548ae2886b99a0595fd6e26df0b9a67bf7f6029781aaa724a502926eb706e2dcf7ea14cc50864694c6b1407f7248e74f5932508f5c92729ddad797a6cb9270e151dc2252a401f562ba3fe477f701628dbc5b153155b604091181367f0d4bd543ed01c0d55dc496cc367ff4d92aae62191b87b), (128, 0x640ca3aa5930470e528d8a1014227e9c453429b46e3fb43f7e26b9cf7558c6221d97313e0659a70164784a4019aa241f0e873ac87270a25757ec2a6565d4568d30bf24100474033f7d05bbf31a8669403c8810591e3742733bbe937357d4abf21b7d9be911906c3232ebc63605b86a03015cec24146eaec6435b4e31313bc2d7), (128, 0x40eb5c964c05e291149273f84e4acaa554e221fe53b8c7124523fd2d58ada734044d7e1765aa69e970fd4ff657aa8bf248c446260ac2e608509a438c64b361e10358edd12e0759f91009ae627463affa3c0213172615794e44851af46c123feb39aecd2b343a803152829c7255b8e1c01eefa4ff08e81727523efc9e1cf18cf7), (128, 0x28645691355a89a10d9a7cbc2273ca2010e376d4298a1c0e5ea7dd1d0e87e4c349af400159d44ec94fd4befa0988f7d80983a6e820236a305ddcbc04257d1f56586b184f447a3ad66d44583b5b22556667a6f69e0692b0e260977715390a3aa17a62c44f209058df7bd030083aafd7b7140ed14f0b85c31d1cdf52024d24c736)]
private def tCsB_19 : List (ℕ × ℕ) := [(128, 0x663dd0b4613a072024b72f984df2bc1961d6af812c0de710526912a715ddf4c134f6bad1556ac660545aaebb00d035c53817018207a408ba545706cf3f63978e77239f1515394d9059f42ae23b84bfc3010eb7d850691a51186886c975b31517220a0fe31bbe06aa3e921e646902c3fb4cc39e02147b1be50bb61799270de157), (32, 0x48966da22e88b01b7a8053c4033e63af019e302f5cfccaf84e53f5a62d9e10fa)]
private def tCsF_19 : List (ℕ × ℕ) := [(128, 0x3c50458f0a27e620592210570c79ec6869e749871bc716081bfca8f772d9ad3f542ac85f10057c2c6f21151844e2ead16dbdff131ce7f6d06ef0446346a272571fc4df1c1a1360790d3900607ec5ccaf2987ae8b0517000702f0766575f0fa897e130362096c517e267ec018068cda54563ca6e57f42d825620aeeac29a5541e), (32, 0x7f57afdd648435ae72d61a271780b1ab3eabe2ff1794df1716ee2b9e0d83f41b)]
theorem tOpen_19 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨19, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨19, by decide⟩) = (tRV_19).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨19, by decide⟩
  rw [tOpeningsAt_19] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨19, by decide⟩)
    tAffine tFold0 tFold1
    (1976688110 : M) (664250233 : M) (1109831751 : M) (1955413485 : M)
    (1360554456 : M) (1268212143 : M) (1330094522 : M) (1885822957 : M) (982816141 : M) (164598005 : M)
    tCsA_19 tCsB_19 tCsF_19 tOpenS1_19 tOpenS2_19 tOpenSF_19 tRV_19
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_19, chunksBytes, Blob.Sized_size])
    (by simp [tCsB_19, chunksBytes, Blob.Sized_size])
    (by simp [tCsF_19, chunksBytes, Blob.Sized_size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_19.1 (by decide) (by decide)
    tGeom_19.2.1 tGeom_19.2.2.1 tGeom_19.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def tRV_20 : G10 := (⟨(⟨216184879, 530294543, 1984435184, 1928659328, 1921015397⟩ : F5), (⟨1790750054, 1017892911, 1435649980, 1219648701, 1581333778⟩ : F5)⟩ : G10)
private def tCsA_20 : List (ℕ × ℕ) := [(128, 0x469acb4718ec997449277b027e777a0b77d5b6e8455c212f02d6c389397965b33f0662d85875aedb12315c4b647737d24773fbb96d16f74e09f7ed4c387bef5a7a5e3f536c158aca3fc99704457aaac0664f0b6b48b428b154af6c801e3bd62f0d136fa546e59c742fa26143423899200c9bb0c5069b7b4309e4989a7a1c4eee), (128, 0x342d713007f2cf6b30810ea509ed80cd52e31aa01120d2125f0f71417af2191a0b8ecbab3369ab8e183319fb4cbf138c3f54870111bf58b61a5af75270351854731206be1dbeeb4814c572762c6f7d773e13260b397db19109815c416005a0e638e1d38162b826df6f5fc5381198aa7243a8b6f6542142a733546f1a4925c3f6), (128, 0xf41c5fd799e653644d485980a8b80597654ea0b3db54d130bae4f2f72048eda1bae1d0f7ce6cf5a7f67204a25cdcd77008595ba5bbf6af41297640926d3cd0e4bf6a5d26854aada695439b553401d8b4f11461556a1b1d167ac56592ba523cd0ef895eb08019a6923be02333fb86e82197a762d77e5a814301892101467af18), (128, 0x1e88cd890e0dbfdb19b19a4f7921353705f52fb9565f6506740a74af3ad96c91278fdc0769ffd1fc3ed875763894513e2e77582418b9d73e736316325967a811461e4f362dd4ce9c02a7020d052bc8cd6cef042e1ebeceea7cf49f3f66e81b1b6be8755b535ccd7604a3fd2d60afaacf4bb646ad4308a3fd01b09eba0119ee25)]
private def tCsB_20 : List (ℕ × ℕ) := [(128, 0x69d4509730ebe921279a60c96223111a5ee4a7ed480d098a3659d95e0f8f8f523f823f364b1a86e15b5a963413e7f2635b228c6b1603852929aadf8214e35dfe6418e230457c88684ff135a0181a1150358e5e0126f0b0b50c1cb9df3bf9aa467f80d09633ee20125e32a94e355451ef05d1f9b847ad36ef500c024e5945ceaf), (32, 0x531577ee097661093a87f95a578e60574a7fcb3b63599d160087d0d255cccebc)]
private def tCsF_20 : List (ℕ × ℕ) := [(128, 0x1fd83d403a27c5b042345c092a03aa56145f1d057a833e3878f22db7785ac17440cac0aa4a7317b456d6b1da669c0dca023f96b70a51be3f7101a0fd796d74d104448f3879d0c3dd2a3c3e3d0123f5b4414210b377132ff25b5802eb41d826564eaf0aad7f428dad44635af365740f7a14762e3b5fe8a4235b5be97419e99cca), (32, 0x22d02bac5d9cf632783419ca3b15ca1b18fba0094b898c2049ddbf9206d9ae48)]
theorem tOpen_20 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨20, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨20, by decide⟩) = (tRV_20).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨20, by decide⟩
  rw [tOpeningsAt_20] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨20, by decide⟩)
    tAffine tFold0 tFold1
    (1564599590 : M) (1761028830 : M) (1061274161 : M) (1845921537 : M)
    (2050940145 : M) (1800025832 : M) (1482038744 : M) (1625838863 : M) (2108090449 : M) (1792533704 : M)
    tCsA_20 tCsB_20 tCsF_20 tOpenS1_20 tOpenS2_20 tOpenSF_20 tRV_20
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_20, chunksBytes, Blob.Sized_size])
    (by simp [tCsB_20, chunksBytes, Blob.Sized_size])
    (by simp [tCsF_20, chunksBytes, Blob.Sized_size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_20.1 (by decide) (by decide)
    tGeom_20.2.1 tGeom_20.2.2.1 tGeom_20.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

#print axioms tOpen_14
#print axioms tOpen_20
end V2Model.B3Replay
