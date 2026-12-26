import b3replay.TGeom
import b3replay.DecodeCore

/-!
# T per-query opening proofs `left = 0` and `rightValue = rv` (queries 7..13)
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

def tRV_7 : G10 := (⟨(⟨983127358, 1414432101, 164686891, 486860289, 1200385336⟩ : F5), (⟨1364187567, 1175847337, 1015800095, 710802071, 1184393617⟩ : F5)⟩ : G10)
private def tCsA_7 : List (ℕ × ℕ) := [(128, 0x51661bd7ce2cf574cbba0f705e604f73949b0a03690a06f4d3453db0ec21dc2540b6a5e1caf3fa97cbbded45bd239530b5e837c275018c037336a177741cf7b27abff8b1f7af26c48fbdb4a6a6ed3d62699ab5b58383fb20e43c1ed2f9609f902c8331276389be37b701b5e3166e35d718e33fc6810fe864539206b68e6f073), (128, 0x6e40345c7f75738675487a2006517d4e21e791fa27e9f48d4100cfae036aa0681fd0c3045b49097f6db762374f51bc131b0f8fdb14db4e5b3b7e946807b2f8d95022046429f3d7007b367962252fe9292fb56a9647125081798d055c01a3534e10c4b7454ab243db647133d2798c9a096d6b0daa58540a86428c35ff5396a91f), (128, 0x571ccf4f7060e5985212eca443cf12b356d045b3385376630d6f98965fd36df609e2d53c2309c9ad239e45670c5d273e2855907a3ccdc1005567536320fb3f3015c2f3ef6dfc975a7e949451659e76f85626a0ef1c297721392ad0e32fb380303a1412027388887333f891f26c5434865c04027b2d93e0ba733aeca943513922), (128, 0x78f505501ce1099148219d36159da16962db3c241a432f2209aef3ba79508a3240f49dc452df0ccb1a0d195f06e545ee407b26227fe6dc3e6271503153cac09114215c4840ebe9dd1c13223f028774654cb45abb587415e45a266372761cb6b6047cb4c07906f89e619585e139cf4f6c1f791c7b6438e40a25a0d77f5712354a)]
private def tCsB_7 : List (ℕ × ℕ) := [(128, 0x1f5438fa3976d307502b0c2702cc13884b67f9342717b5a046cbbf8c50c9101a1ee951004ac39aff3c292505689fedd412a4e64065bc6d945fd7ea357580d6e11d7539f947ab5d593e8ab8ec38291a46741bec156ad574ad2481c9ef4d8e30ab4b1690562278484b141f20ea79f88554274ba6734404e9507ec31f37367f2e12), (32, 0x4d9a662b0d90589d2e2853cd17e1594c7d15e5e965c7a82d091007db407a0752)]
private def tCsF_7 : List (ℕ × ℕ) := [(128, 0x942a964137e299831a8d9865d4dc8ee1710248406e770a65e98671b5b3a17ab75a82f3d07c186045f15210e26061ab45897229938bc6e8e6f94701a38f7e6190781bc3725482f4844aa27d86b6fe3fa7e85b6710ae06bb411da364b321a877429de804c06f004243bf4e5950db076bf7e9032ce172b78ff23240657048308c9), (32, 0x3a5077bb034141dd4d45945625c5bf9c051afdea08b6d64b2295e40a54ca98e1)]
theorem tOpen_7 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨7, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨7, by decide⟩) = (tRV_7).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨7, by decide⟩
  rw [tOpeningsAt_7] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨7, by decide⟩)
    tAffine tFold0 tFold1
    (620853171 : M) (968876156 : M) (1397014808 : M) (350697841 : M)
    (534675263 : M) (1600353841 : M) (1961210825 : M) (244815867 : M) (491544219 : M) (650303823 : M)
    tCsA_7 tCsB_7 tCsF_7 tOpenS1_7 tOpenS2_7 tOpenSF_7 tRV_7
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_7, chunksBytes, Blob.Sized_size])
    (by simp [tCsB_7, chunksBytes, Blob.Sized_size])
    (by simp [tCsF_7, chunksBytes, Blob.Sized_size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_7.1 (by decide) (by decide)
    tGeom_7.2.1 tGeom_7.2.2.1 tGeom_7.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def tRV_8 : G10 := (⟨(⟨1287513854, 1077151438, 1985102209, 1658310187, 563419390⟩ : F5), (⟨1641049979, 401243959, 1487269509, 373205000, 1045079751⟩ : F5)⟩ : G10)
private def tCsA_8 : List (ℕ × ℕ) := [(128, 0x4798e0ab0134baba23ec9c3242e759ee7fec261f2f3728742a1d99e77304c4b667866a67712f02777f694da75765ae3e34c5369c6098b40a46d29eb607a545a419290bed416991340d0933ec06d579413890b0ab377ba671480b34361165d08679854d180e3a68ef3270785108c711381a070b94694723114e1058716eca8177), (128, 0x1acbc36f76569eb4034cba1006407b762c76f29e364d7cde62dcd6227f8628350c1f483147e237e86cf835e938cea61456dc5a600329e69516e5ff52512d3c044ea04d652a2e71de4b359204508a92be0a52232520552a836c5903042c434cb24fa7ec987be9686215cabc16631abea36ca9267310ae218813c41c3e5f4ba0d1), (128, 0x449c3260652f1c591b31c0186384b48c50f86e380abafc2f2fc900be0242a1d92fe122d2253103c6660f8c0340658d87178eb725241273cb247a95f56d8e7a845de41c3126df8db26381ea105d6bf5ba0af97d915ab0a0f777d603bf5c90afc0713a597826eafc55319f9027343c84f35a8c55a84b45f73c7ea6093f7e0d8d65), (128, 0x730716dc42bcfb7d502ee60d7abb22826d07045f09bc33f0388543354e4aa626323b88b221eb0e0351f2fac375eac1e40b79fe9079c5c34d2b123fdc5b963962248bb06c23489e511a2d8e69030dc294171def460a4edb1667054aea54a9313d621786591c3d23f5723101a7562184465920a8bf1297945375dac72e0a558e34)]
private def tCsB_8 : List (ℕ × ℕ) := [(128, 0x6848d3164f04dc9e1d6a5ca07fc6f6597f6f2f2d66b792f42b21fc2a4684885c0ee0151352984ca730878cb66a6f7f8425f20ae6762f502308d1a77f455b47e42de41c3d7d356c3a499e57ca12cc73ec42c4cb036d4021a953474a9151c1c73853c9b7d40a91c7551b45c83a51f5b69976ad9c96765f6477173111a1141b42c8), (32, 0x3eefd1d3217a562f37c160995b843b0277c0d8e842edb8543c4674155bdc88ff)]
private def tCsF_8 : List (ℕ × ℕ) := [(128, 0xcb36fd55b3fa72f0740162c749271be0ecd192d71d0c01f7ce1d86f75e7730e248bf1f02c1adfd60d87bbba07166f2443a9d6bc16467f265af947fb7f69d6ae7365a31f42fc8e174178908227a58b2f7d2713ed184520ab56fc84235cb522c374ba5b7c366cc90d4137d90a2831ddef279228a254cc3dbe2b8f86ed530a18ca), (32, 0x20f5b0551c7f66ca5360e59c4bb56f0c2c8e2c67343fe16b0b279c0a124ddc52)]
theorem tOpen_8 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨8, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨8, by decide⟩) = (tRV_8).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨8, by decide⟩
  rw [tOpeningsAt_8] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨8, by decide⟩)
    tAffine tFold0 tFold1
    (169640363 : M) (507387906 : M) (2011740729 : M) (1358139396 : M)
    (1334315999 : M) (138115671 : M) (1640945410 : M) (735458302 : M) (1842175072 : M) (1990574029 : M)
    tCsA_8 tCsB_8 tCsF_8 tOpenS1_8 tOpenS2_8 tOpenSF_8 tRV_8
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_8, chunksBytes, Blob.Sized_size])
    (by simp [tCsB_8, chunksBytes, Blob.Sized_size])
    (by simp [tCsF_8, chunksBytes, Blob.Sized_size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_8.1 (by decide) (by decide)
    tGeom_8.2.1 tGeom_8.2.2.1 tGeom_8.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def tRV_9 : G10 := (⟨(⟨68688008, 1956472982, 1015033663, 1862903409, 1625077095⟩ : F5), (⟨229529117, 323747898, 998977485, 1459436895, 704764805⟩ : F5)⟩ : G10)
private def tCsA_9 : List (ℕ × ℕ) := [(128, 0x566c458d09c4aae532eb37e57c48d7291cb9e9192c2ef11c334ad5ca3bc58fd145b771c40d2d3472456f53786564aaa8335d437c4e12b5022baaaa86696943451476dd324c75de7718a07f38081d9dfe2c8d950d11f88fad7e29ed4553f7354b370239fe79f7a5f60e6c93b23cca241f5adc75c210e35a331aaabe5d3079427f), (128, 0x5e8a2e51570e45e608c968886d63c48c406b2be9744e13ea5c5c20543c1fbfcf58f01fa86324055b6c6950060ead5e911f7ae1124178c9830c26dc6826d909bc646b6e883f273c2f55d638cd4349bb5d646b8988151454406f3f5d094e3c19e5347a0db5035abf142da60db368d5c1df2d761c1359f4590123bffa155b457787), (128, 0x2b6422c72bd5d7e7666ca5bf5b2b127c36dfda8a7e1c210d2eb4012750d4dcbf0da724d33fc344a4398ab1bb7d01ba3503618a5347fec32701d3df723c65bc1c01f8c8f526395a367bdf35250f58478116498da13fa58639473f88173b59d0740fe41846763b326e73ccabdb1ad6749801093723223e74b264a94a2e6636b741), (128, 0x1d7199342c9db12404afe25629008d6477dfbe815ab539d80dc3603f1b55e31125b8b83a39b76f925e258e280a84ffa8244eac6d5da1697850d0f07d07d0c6711143d9ae7703271b5b668ff0313c896c04198721585ab5817cc525471f71c6ff03b78ca85dbe8b1b5aed01450bd834b51fc714f74359897573576fe359db73ab)]
private def tCsB_9 : List (ℕ × ℕ) := [(128, 0x6466323c085569230ed8298264497644141913cf6a5531550129cc5941a7a28931d421ba4220e3890d58ad412c9f9a226f95fe9b4235781f28fdfb735d881b464ee271d825b4640a15f594a770c3cae853ab618d54c75cac4081dab137731c6a76d21a5d513be9ea7164488774942df553d0cb66529d0bbc70b178233a5b8366), (32, 0x6de38b3b35944bb220e034d419e8af335884e15f771e8e4f212980f313912703)]
private def tCsF_9 : List (ℕ × ℕ) := [(128, 0x5883cbb51e91c537075190f7027992c12aaa05656032ddea25f403be6b0d7d364a2c8c2330094d04575f1a236010e8555176077e738fbbf9289cafba1914b3fd6e61aea9457fb3923581d3c20710961751a55498012c710913f428921afba03c339048aa6f62ed495f8ce1616c2538da3c3e4134593ff97655dbdd9a278905bb), (32, 0x5102713139bfdd547c29cbd800893c8b4fcba0813858b4580c09a94b550801e1)]
theorem tOpen_9 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨9, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨9, by decide⟩) = (tRV_9).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨9, by decide⟩
  rw [tOpeningsAt_9] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨9, by decide⟩)
    tAffine tFold0 tFold1
    (1243642353 : M) (627429636 : M) (47360683 : M) (1929080025 : M)
    (1787204665 : M) (442890913 : M) (474664797 : M) (91652838 : M) (1587380933 : M) (1915164214 : M)
    tCsA_9 tCsB_9 tCsF_9 tOpenS1_9 tOpenS2_9 tOpenSF_9 tRV_9
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_9, chunksBytes, Blob.Sized_size])
    (by simp [tCsB_9, chunksBytes, Blob.Sized_size])
    (by simp [tCsF_9, chunksBytes, Blob.Sized_size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_9.1 (by decide) (by decide)
    tGeom_9.2.1 tGeom_9.2.2.1 tGeom_9.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def tRV_10 : G10 := (⟨(⟨393892323, 1719123440, 1542678529, 1587405160, 560991490⟩ : F5), (⟨1091120408, 1031649640, 770425902, 758208715, 320062386⟩ : F5)⟩ : G10)
private def tCsA_10 : List (ℕ × ℕ) := [(128, 0x23cf9381f07c6144b4b55bd436a42cc72b7a79436bd4d576930eaa6418d75f0255ac7e17ada0fba33657c3a2930b24279b006660db9374b42aff18d728960114c0242e7461ffd054e66c49455c182463887b4a85a99981a5bdfa2a81778ecb90770deea49daa26240dac2db59e87368123bb95c2c0fa3611569e36a73c870f8), (128, 0x3bc083960cb4b13b2c4f958265a69bcd5fb6459220695ebd324390a9064949e71476c5db6496620129ea238e0d3222ee6b58bf7a6056065e226d087438f5c3865b1eb2941d361cba4731837a66848bde327eb867000a19723a5510c70e3c19b62a06bbc532a2a43175a3554712978c8d2cc76a7e45fbd487388239da0a80d980), (128, 0x6695603c31783d1f03e21556015523d85c93d24e6ed176c10c9358a117a4c3765b42e5f24854bb75367747942d34140f59c0a7104b2645b169a7966c7797467e16a9f251444a1d1059fdb6866d7ceb566c2f46046a9c3b0a1f55412d13ae8287259bac29290f0cd90aaf9e715efab1af036954cd684f4c20463209ba55a52d84), (128, 0x492a6f2e33f1e40a2af4f8ca0aeaff0507eac415328be584524c16491f0eb0e91548186b602c501713a7c09d22611ce66c95d594602b32b302e54480270b76891c8099fb0ccd084966452d134cd0b56f019d72b1551e32b2636469b3458a6b436501d8793bc046e26ac09a624b1c24061a56a0205d3624593d9914262e5cc699)]
private def tCsB_10 : List (ℕ × ℕ) := [(128, 0x4a1481e718776be1019ff751436e8d283b55ad2013495a804acc343676317adb03b6d16d0e9659b90ea6fa082c94ecd95f396ccf366f89fa14478b73494cdd29695bb6565cc38e5015db4819416db8d45d0765e61bc294a44af6d6d95e9ba54759dde84513c6053c6cd9bf5d397c431555bf15816b4128e53093aae87f82855c), (32, 0x729ec07b73276d7171b154ca44b3123a1760ba220a7f299239d79f9f2208a3c9)]
private def tCsF_10 : List (ℕ × ℕ) := [(128, 0x75ef483d4fd0a649585ae65e3f7bde8d6f111d7a29d3c358612f4638763bbf7f2f62bd1b6986996978a250372cd13ae657d285b965f40ecb5e32491748d39ff03e365cd54279bf5d2d6f8f1561b54a1448f4036b4d8b865807dd63e65ec96452143d5ee839594e8e6d123604161c308a7a6187ea68b585bd105c44e47d445ea2), (32, 0x5e3bd1e00abe4a7349e14993222a5445015438235e349ab620b5bbc422894c3d)]
theorem tOpen_10 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨10, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨10, by decide⟩) = (tRV_10).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨10, by decide⟩
  rw [tOpeningsAt_10] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨10, by decide⟩)
    tAffine tFold0 tFold1
    (1116990429 : M) (1471139056 : M) (1064814322 : M) (1899891065 : M)
    (1619171859 : M) (513830059 : M) (1100387214 : M) (1212753281 : M) (925828445 : M) (1267582265 : M)
    tCsA_10 tCsB_10 tCsF_10 tOpenS1_10 tOpenS2_10 tOpenSF_10 tRV_10
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_10, chunksBytes, Blob.Sized_size])
    (by simp [tCsB_10, chunksBytes, Blob.Sized_size])
    (by simp [tCsF_10, chunksBytes, Blob.Sized_size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_10.1 (by decide) (by decide)
    tGeom_10.2.1 tGeom_10.2.2.1 tGeom_10.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def tRV_11 : G10 := (⟨(⟨811066278, 1375622496, 1443655765, 1367895642, 1737619597⟩ : F5), (⟨1261683376, 311240144, 78504515, 1289133495, 1141548882⟩ : F5)⟩ : G10)
private def tCsA_11 : List (ℕ × ℕ) := [(128, 0x19bd40e55c60c1fb3e6eb7235f0fc674498fc0976821386274ca1c9c740b19853b71575f38e303810a2529da7bd5dbfb59f533ef6ff5fb98466cb9b429d411f2423fbbb337b76776132b10b972d2fc2e104e18486c0575f054b2a2c61962fa4d5b4a9caf414e13d9653f11c82b371f272e040869673f4ca7157f89b645e6c2b9), (128, 0x1f9867b52ef9f1205f9c2b4e63c46ad827063c066f43e507748599c21685cdac3696c548753c32d13aff2ced42200ca10b05b1062cc9a4de2255ec4246dc92ad481d177b609d91383098e23b221622680aacb3f0231b2c8e3ece17c1338863b76f380b5c7e768f836516effc307660f316b5fe5f5583ffdd39f50f132320e33d), (128, 0xd8a2fa9208cccb97d0b501871b18b7b407fe80f67f976362ff623e537ecf95e608cade16d4a74db799d983d58b4f646052486b2464b52dc6d505f561e2a86c354fe12cd70dc5d4e173c40a0394e2dd91eae38d523080be61cbe059d25f6abf51fecf6c776582d197db9cfb6313b118d5fcce27a2395189643323f3704859523), (128, 0x13c10fa72219941168175afa1c8e1ce1740791fc42ead13f00297dd761fc24312b42d0de1f083a5041adae2376e7f05c4b73049e4641d232332e698c5d1382df656d80335adbe0053767150e4799a83f3868361c6a33e1af4e27c51863cd95d57122ca9218230b276e44e1c21d1777094dff8e5e23d3fc8e2c7f037b235a9687)]
private def tCsB_11 : List (ℕ × ℕ) := [(128, 0x6d2f46f00da8d0b25a7ac521496299204fcc2d66109d78567b515d904651ce2d60f45f836824b555291113152fa042ef4839d7ed039468ee720ee95f1f66760131ee7fb311da92af39d87af37a79b46b6f1683f2207bd8f34a3f45b567c7dfab583939e86741d44c6c26dca374f91f7b64807445093ec84e67ebdb7530480725), (32, 0x55bb4a455d46848331d04541633cadb947ca5ec107f9ed1e5cf8cce02aeebb50)]
private def tCsF_11 : List (ℕ × ℕ) := [(128, 0x447efed5095419c87a662dec1008856d2cf6765e5910a2ee3913bc613a6548ce63c452900c36c7e600443e0960fe93045388200b01a8227e3b73dbcb44accc584d9138f60e05206b6de2b6927595be4d7e19a075420ca7b8532aa49f5e72018d50108f015911911744d7df082287101467c91cd85e277a693dfb9f4e7c81aba7), (32, 0x3bf0f90a795197f232cd29f45bf0f5ed1fbc415908c5aa5142a4096335569003)]
theorem tOpen_11 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨11, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨11, by decide⟩) = (tRV_11).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨11, by decide⟩
  rw [tOpeningsAt_11] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨11, by decide⟩)
    tAffine tFold0 tFold1
    (1839518548 : M) (594200890 : M) (828528177 : M) (905426890 : M)
    (1194934434 : M) (1342292107 : M) (942540710 : M) (752408061 : M) (2072711500 : M) (833679999 : M)
    tCsA_11 tCsB_11 tCsF_11 tOpenS1_11 tOpenS2_11 tOpenSF_11 tRV_11
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_11, chunksBytes, Blob.Sized_size])
    (by simp [tCsB_11, chunksBytes, Blob.Sized_size])
    (by simp [tCsF_11, chunksBytes, Blob.Sized_size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_11.1 (by decide) (by decide)
    tGeom_11.2.1 tGeom_11.2.2.1 tGeom_11.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def tRV_12 : G10 := (⟨(⟨925815849, 2112558469, 1850746720, 1739633529, 1606784253⟩ : F5), (⟨1916188564, 862046649, 1670489039, 103593235, 596298954⟩ : F5)⟩ : G10)
private def tCsA_12 : List (ℕ × ℕ) := [(128, 0x22a04bed36f14d390cc0d02a3d2ee65f14555332202991ba512792466af06cfb3cf9d1021e11014d0afb91aa0c2c9eeb2208fa3d2c322274208144e61e7cd36958e441246118507224c7b31f428fd23b4585f5a87e70dd121ae6ce57559cf76c1526ccbe08fd6f087841c152461660c663f7a1ec20e6e3872b3ca5cf4effa46c), (128, 0x28d09caf368198635c70cb3e334779e532fafdd12ef03cf2340766db60d937af3e558d765db0b2775c484f9e62f17b4578972b724aee203b219553124b3b3cb62dcd9ed56261ecaa1901f4527c50765058dbd2f53f4f164c637e5d534873e3880594bb14661d064134a51eb774831f96353e51da06bc495977482ad469e35b5d), (128, 0x1c1bb5dd2694017d07befa056b52c7df1ebe30c766ce3bfe31b0457f0751e161277f34b2392354c2196ef28118ccd48070c06d2f6cbae7ca790fedf92a74e3a76551228b3e7213d84c61e9b4335d351c30b0b57242c1cb92695e478044cf03ff0a3f5c946f7d3911286a9336666ee0f07b8972e67d58397f4bdc10eb0ae729b1), (128, 0x772bc36b24ffa00619d35e005ba89ddc2160c29946053c856037b64e799d1aa94cc7eaae59b666f5101a2ece3100d52273495831686e70a63ff0ddf669699ee65bf4f35e7afc15ac26389f532236e042230ebaba3021467041758ad77549bcc63fc062e3244116db1eb1b14852b8e7a35a706fb0716f5dc95a68b93f683919db)]
private def tCsB_12 : List (ℕ × ℕ) := [(128, 0x3719a5c738d691555f71b1472c9043f66f46571b554f22ab235c17c85e213b1b4259f02a54886071077401a6045b00412de0fd2435a63f00125b883d23ad6792602d8ba81e66206003f508a21aaff56b4b70949f08348b4018f464da71af9dbb46cad50d37c203cb0e4f907607ce505a203d797a4f37825202a905f97f5cc1d9), (32, 0x29b79fc84b427e8d01b8d895057b48ce0c8cbd244bc6958f2469ed283516217e)]
private def tCsF_12 : List (ℕ × ℕ) := [(128, 0x39437fda4070d549416fc58d31f2ca52529135bd199e19337e7de9395e59d8be57d30bf00957b38b3b83c29452139af142cf04a00e9c5e0d084b56d0613a6019325f04987d487888335db460332007151f1556d16572a06411f27be50d7511b7046d507402206aa90925f8280e122e785e0f07b813ba49222dbf5c0572aac1bb), (32, 0x7aba8220138dfb9a59aa74b67c8fa4bc69716a8b695450170e6dd51a1a604fd6)]
theorem tOpen_12 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨12, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨12, by decide⟩) = (tRV_12).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨12, by decide⟩
  rw [tOpeningsAt_12] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨12, by decide⟩)
    tAffine tFold0 tFold1
    (368000944 : M) (713171164 : M) (496405917 : M) (439584048 : M)
    (7541128 : M) (1014280746 : M) (46628706 : M) (2031177212 : M) (344214624 : M) (741726388 : M)
    tCsA_12 tCsB_12 tCsF_12 tOpenS1_12 tOpenS2_12 tOpenSF_12 tRV_12
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_12, chunksBytes, Blob.Sized_size])
    (by simp [tCsB_12, chunksBytes, Blob.Sized_size])
    (by simp [tCsF_12, chunksBytes, Blob.Sized_size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_12.1 (by decide) (by decide)
    tGeom_12.2.1 tGeom_12.2.2.1 tGeom_12.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def tRV_13 : G10 := (⟨(⟨932899862, 545595082, 1003520262, 1131541408, 1819320803⟩ : F5), (⟨139079919, 1793932000, 36569300, 30174309, 219556260⟩ : F5)⟩ : G10)
private def tCsA_13 : List (ℕ × ℕ) := [(128, 0x63163ab75f5059e4d934260526981e0022a79dc565d44554b7c69d119b414bd496b15f3637a8858427382263c30795d39f7d4f148eba52f1a74366118380db56d33c3ab1bb4877f621694a860f387a8603bf1941890f0623564f04553e67b101ec8554e2b972a056a40fd3c6f28bec21d6ead66040042303af3d4641d8955ae), (128, 0x253073d16fd65d0c6c5197225c8f841519469e7b691849d05f09185135a0a47140d7666d16128ff738bad41030d5391010baeb197bca66c76e2bdd5f4434bd1811cf2edd4e0a43977568d8eb475aa93f5970d9413a448dc960344975724a0c1f4a1b79f036c4b34a195c76c579e31a5c06c4cf193c69db933c80ae991bfa70ce), (128, 0x5d776fb13de24a722aa09e9d2609868c05202fcf02dba3ae75ed56d01a02b97a6d1f3e705274f36311109b172908cdba308c9241744ee927504710c85132cdf71e341f031d24cd2e77e3db81514ef33a3c7dd9924b1c2b1a7dae933672160d066e8080a610530b063cfea25108b1cd6e3e1772bd4c407b215d4f76f060a6a331), (128, 0x5adf9764418f63147b2f66893dcff9fb7a0069ad7e9ec795585b3cd625368c774ea762634b7c2dd03a0692d241a05ab456a0cb355693a21b03c078db25288a0265b436086e9e6f50444b189f731fca6560dc825c77854e7c3f98675c1bc59d8647128b4e13c51a2e28470da66ae26b4559f09fc6221ce7693ae964bb47a5ccb8)]
private def tCsB_13 : List (ℕ × ℕ) := [(128, 0x1fdce1e63801fc010ff808651f11473d0b1815f249bed66d3126c5e75a7d41d76ca2b5122e221c90534d4d7a3a5cba5b6713bad02f68ee9b180a1219314070815c0a84e730a1678a757df85b1e8c21bd3d35a37a2ec542653c018d8103ffb29f4a1d6b6015ab6b86287491ce2a2c492523b15d2100a5499f26256c314b91263e), (32, 0x14aa35573123929e4f1b57ce500a1bec23b7aba547458e4575fe50d23149778e)]
private def tCsF_13 : List (ℕ × ℕ) := [(128, 0x5cdaa09a1a6973c45ef4fa64037967d33d6dceee308b2b4c619acc8f50e9b900041f7b1605b6d0b3417e57575f0aa19d31a3cf81007d1b517a2e08a007c825757c8b9e315ece374e10b4935e371d465b6ac71aa5369ad47b18e8c7053ce047eb09bdf2cf30d1f0f66d050f041dc661014e2dd2844be096b27253858c0269c4cd), (32, 0x5029eda62a90fa5b74bc814679ee8bef74c9facb5b7db7d93aec4c2b7562ed3b)]
theorem tOpen_13 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨13, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨13, by decide⟩) = (tRV_13).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨13, by decide⟩
  rw [tOpeningsAt_13] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨13, by decide⟩)
    tAffine tFold0 tFold1
    (1334675886 : M) (695329163 : M) (1526605423 : M) (329051471 : M)
    (1428711062 : M) (1840117390 : M) (424094151 : M) (900992076 : M) (594448172 : M) (894416245 : M)
    tCsA_13 tCsB_13 tCsF_13 tOpenS1_13 tOpenS2_13 tOpenSF_13 tRV_13
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_13, chunksBytes, Blob.Sized_size])
    (by simp [tCsB_13, chunksBytes, Blob.Sized_size])
    (by simp [tCsF_13, chunksBytes, Blob.Sized_size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_13.1 (by decide) (by decide)
    tGeom_13.2.1 tGeom_13.2.2.1 tGeom_13.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

#print axioms tOpen_7
#print axioms tOpen_13
end V2Model.B3Replay
