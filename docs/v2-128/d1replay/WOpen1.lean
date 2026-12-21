import d1replay.WGeom
import d1replay.DecodeCore

/-!
# W per-query opening proofs `left = 0` and `rightValue = rv` (queries 7..13)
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

def wRV_7 : G10 := (⟨(⟨1574735490, 794605541, 719507182, 2000492384, 1170334360⟩ : F5), (⟨262192459, 1545298589, 891316305, 1476650804, 1699816472⟩ : F5)⟩ : G10)
private def wCsA_7 : List (ℕ × ℕ) := [(128, 0x17c5842136140e2173a2f4c80ff248a364788a7d394b5d2a077c0d922ec732a26a621037754a6cbf6fd5e0f60a30e85936601a595ec995735c23a4c6587ea81412c35e5c00e976a93d1c74737f4f3e5e0f1dcd861b68d1d60a5f0ccb6a573d8f69a73d6940a84f336732851739bc4a8e680869d423f356ae3126e1dd3e0219e7), (128, 0x2cf334b16d536ec761782f271233631d64dbcc0e54f53fc9172278682ff604cc430f982c6640090d4e1b06294ba3bf00444f068712101dbd300e11030805366265fe5c717809a7732de89a46366ae4a67e0bebdf790b87d63ab1242e7ae880874193d27c7c278a633a7cffcb6ae1e3877e902de1487b6e1a07b660db04d40f56), (128, 0x361424a139c51ba4610ee39c0e756ab8605a53ac079e812b47ef367b325956161f8d178f222d60bb0d405ec77797cd3f551218a118a102966301ecfd3998e0037bc2e3d2352a9dba4915990d1769e781310a3e260c14d42e616351923e17023844c37aec56393fcb04452aaf04f400230a71675f4e6466fe2c0088655d086ef2), (128, 0x1a985c571670310b3c5bd0452648974e4300e9a00c38a0f33533b2ad5dc08b3971ae0ac22a7e5d3601462117384b85a51dbe0bad28db48f930c5d3d81bcb11ea48f928cd33f59f201c76e3a279960d46210eca073edf72b20658a3444895a9cf01a0caf27ca5f5be5c9e53e545de34f51f0081b45052d52328c17cc75f73935b)]
private def wCsB_7 : List (ℕ × ℕ) := [(128, 0x3b59d4934127c1c710b6de8a6fa239dd447c87242e2961155df33c8749c0e51b430658d354de295066e57c7d7853993430af67ff332cf3071e9c022839c17865687a28ec718ebfa8112bb76307d2cd3258cbe2477e916d0b05adcd0f31c01c0a73a8d1290e79d41b38d743665f6169fe53a40d991dece76b2923f5853d880ae5), (32, 0xf49d80b67ca68bb12e5cd6e552d7ad840d21dbe11a5f0471f056c7b60f84967)]
private def wCsF_7 : List (ℕ × ℕ) := [(128, 0x8d4e7fe6c96cb2420f6beea5739df3157857f29320fca5a45b290ea4f595a6a458adc31024e7c9c003c1fbb4afd2d9418b9668a714c3a1e07bacaf7605b1ea90e52d8f63beaeec9584edb2f428032c8705c6efc225815597c4997701acd899a170f35ed2b1bd7b05edd7ad82a03e01f40e0dadf23645de935ad5b584c53bc15), (32, 0xe991ea20f80eea17f5e320f1ae7d2b0373e3ba11ac949bf5edcbe9e1e0150fc)]
theorem wOpen_7 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨7, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨7, by decide⟩) = (wRV_7).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨7, by decide⟩
  rw [wOpeningsAt_7] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨7, by decide⟩)
    wAffine wFold0 wFold1
    (1750443170 : M) (687689853 : M) (488140582 : M) (476069896 : M)
    (1248951584 : M) (453069134 : M) (1030210200 : M) (257943247 : M) (260479647 : M) (1219776180 : M)
    wCsA_7 wCsB_7 wCsF_7 wOpenS1_7 wOpenS2_7 wOpenSF_7 wRV_7
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_7, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsB_7, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsF_7, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_7.1 (by decide) (by decide)
    wGeom_7.2.1 wGeom_7.2.2.1 wGeom_7.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def wRV_8 : G10 := (⟨(⟨1453753610, 2107926072, 1793700028, 43174022, 1321308050⟩ : F5), (⟨1016260411, 1036579542, 1075433748, 1868516393, 539539290⟩ : F5)⟩ : G10)
private def wCsA_8 : List (ℕ × ℕ) := [(128, 0x58c7929140e134042a6340ae525822a71ec189e778fb67d3187924e277f5f95536bbbe0c0bf99aa901f142c74d3b87bf6968be6e62861ef6061518310f1c47b26f2fdca446855020356e4c335c62975a2866c16c62d979f532efed5333d315db5ed837f12a54cd620c611582454c89993747819f759aa9d425175dbc6a2d6861), (128, 0x38964d826fd7a2e902b0fdb332aa7236701c476175611f9030ebc33d0f12f30211275e274ec033de64b7fd5078ff31341503a6db308b162f0e16cb4c7ef4e9123fa9255c51501c8531c951cf1d1cc8d84708e5925382fe63472e73913e0b492f30b0d9b67812d4ae695628222fffc2212565aae965fcf41308f9b6137e3f02e0), (128, 0xd0f5f8031e2e6706d4564a970d665852891bd22144001295dbd6e7f172de199172c3e1a0508a63f2d0b0d2e33e075de0417102703aea4f518100dfd63d2f57b369da7227d9850ca105856685328d62476cb20ed360b728b1eb1136462648b334e7f4ca9742de4b56629be6b22183a944e468e946066d83c79be5f4f6e88103a), (128, 0x1890abf35995c1393a30b16c04c157221d092fcc5bf01bc64b42a10677327d135b9b74d9425c753c5daaedaa0eeaba99503823252e5090705161969a72591234493a30c82c92d0b3659fc95c6b3095594b6944b71a9ec7af6c87ca5c2354c4f34af63c72460ccacd129c56c8613191b87cc71b6575a2643e02dec6e969fc4407)]
private def wCsB_8 : List (ℕ × ℕ) := [(128, 0xc7b23aa1a177b9706ab86c3311d65c32cbcc621257e13e862f57e1066ab5aea108f805d355dc0ea5774e982105fcaf250c4e90c31d0e9bc355da1832637cde67676eafb584920fe12dd718e325b88bf20bf952d37bfd261176b72c757990a154953d33675082709765f53fa6ed69c2e2e35d2fe51a8996f294763275af5544e), (32, 0x6e46a28958d7026f3ecb8aa408a5edb0368f55112b08d3b86c31d67f6ff9a1fd)]
private def wCsF_8 : List (ℕ × ℕ) := [(128, 0x11a75da92e42973206a1779f195e37797babe503594325033d13299e3fd2ef7c19b8473b597d6f0544fe73f42b180ad4008692f10e0964281a8b686f43354baf49e193c203b801ff57346f0354b25dbc7e877c8707c9c0a6441842c0721286484b56a52761bdb74560fd3e726f06234324399828403858a03529d69b556b003c), (32, 0x66131c8258d9ce652f1c49c26110dd210079405c1c5ead6e736c76883fa4934b)]
theorem wOpen_8 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨8, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨8, by decide⟩) = (wRV_8).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨8, by decide⟩
  rw [wOpeningsAt_8] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨8, by decide⟩)
    wAffine wFold0 wFold1
    (1474386395 : M) (1325945007 : M) (981676584 : M) (113516013 : M)
    (846679882 : M) (1370212473 : M) (377539862 : M) (820896250 : M) (1250764142 : M) (2108810731 : M)
    wCsA_8 wCsB_8 wCsF_8 wOpenS1_8 wOpenS2_8 wOpenSF_8 wRV_8
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_8, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsB_8, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsF_8, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_8.1 (by decide) (by decide)
    wGeom_8.2.1 wGeom_8.2.2.1 wGeom_8.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def wRV_9 : G10 := (⟨(⟨612573673, 1682320744, 2067206974, 1040703586, 1308745181⟩ : F5), (⟨1047913448, 1086665416, 523643401, 388259165, 419085926⟩ : F5)⟩ : G10)
private def wCsA_9 : List (ℕ × ℕ) := [(128, 0x23f184987bea20b1294f835506d911842abcd1da796dba0639adb8bf6d5e5b4d2babef80692ab54c33178ecc57fede9f208c35c46869b26455f5c56038b9da2f38a483632399ed3e40098e2346f6d06111bb079a2dc450be2888e3bc1ab7665f1b1522ef389e070f0264d9c457bc0014095ed0a424b8eb343e2b1273551e47dc), (128, 0x3fd4dd370dc799330e2bb4245306437f0319584079bc5bf3569bedde1eb081ea482345705a82318140b7e78b67562c545530b1ec0d2f17bc2d1764f11cc301ae1c5a5589608c65ca60e0ca3b6c5c213764e2ca4e1ef9d978078839713845e44c7de8f0ef0868843e6fa10f89774a49bd0083b18777e30aef5870785c073b9854), (128, 0x44235e6f4c1334fa1c0858435a5465e05a0045b559c0f2826b35666321e5ef6266f4d3ea4448d28507aa926a5b582dfd1cf894a87830303728aad45b21f62a8c059611101a435f602f6be08f4de92aa17b37c2d14d7498742aaed4373a8d0d8b15dd6f6906c5c55f74b4ceb51a5a01256e17183831d32a7c081ad03f236f3043), (128, 0x6e1010e87e03475c4d3e47d8646b8d6700843f5d052caec96566cacb6876cf011dbc0fb4076be0665444ac4551498f44620827cf2f34e328260df9ae60bb30a87171d825392868e416d850d2656d9370504063c27a84dd2c48faed617842ab81106098267c86365375473a66561ac129538f635527b187e71d1b42850c9d8596)]
private def wCsB_9 : List (ℕ × ℕ) := [(128, 0x76e61ec2240c49961e30e1df1f1d9abc122f10575cb2de8d0a15d79777af0d4e699fddf40be3c807093c24a64df6768c32ffee1d3b354273217cba5734a6cce7063754b733b03e496e57f96120a456a82fa399385602ac3f4eda1fbc7b7b4bd9367f5c532ef13f7d1e3a4e6e6f0f676c03ec0365184b372568bd82e5035de41b), (32, 0x1030c423aeb27f56607ced04298372166fe21a2098abdb350bb67936d3d7d20)]
private def wCsF_9 : List (ℕ × ℕ) := [(128, 0x5a9966dc26e701e07ed09a6f4f9e653548314f98643e831e43cc793d0f187d0a45a7d3934798290562094ec861f6f53614af7d6a42db40094523f706698bb1a0606c4ded5970e0777e83362759e2be6d49b0db7172c98787308f98922ce2005f14256fcd4bf39c2e04709fe966630063034116353acc8f1e274c590c7a3256f3), (32, 0x5b53d15a5254dfd70607bac733d1001537805c4115ec52547b71cd0a0d3dd144)]
theorem wOpen_9 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨9, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨9, by decide⟩) = (wRV_9).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨9, by decide⟩
  rw [wOpeningsAt_9] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨9, by decide⟩)
    wAffine wFold0 wFold1
    (1676499121 : M) (310667717 : M) (1730085865 : M) (1628933782 : M)
    (1796337828 : M) (1971139079 : M) (320328652 : M) (323367981 : M) (1220510199 : M) (305043777 : M)
    wCsA_9 wCsB_9 wCsF_9 wOpenS1_9 wOpenS2_9 wOpenSF_9 wRV_9
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_9, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsB_9, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsF_9, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_9.1 (by decide) (by decide)
    wGeom_9.2.1 wGeom_9.2.2.1 wGeom_9.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def wRV_10 : G10 := (⟨(⟨1853582179, 1412558045, 903669869, 477022906, 243304717⟩ : F5), (⟨398792245, 436812431, 1134712753, 201911147, 1059522726⟩ : F5)⟩ : G10)
private def wCsA_10 : List (ℕ × ℕ) := [(128, 0xd1ce5f91331df9d2f3c87e515557d307420a0ee30235ecf4b50bfa83789ae99080f82253ab23bca712d86ee4d25fa9130f6220d1c534a6c322d1c757924cb8a6dd85ddc0e6184340b2af6d35ff509f43916c88c754668091d48c0fa779b50ed1d74188251edbfcd5dc0fa6a608cd9a2144998623d4ca15b0292b49b4c111a71), (128, 0x19bcec06499b395a5f2eea6024e285bd3b34859a38dc25e961ec476b615b05a53dd84f9c3e471d1403b45cb5675f26f47d6d6b7b1819f7504f851d772477d2802ae71a326da843c33a8006074efc50eb537e9c945fef5f8917d9764f2250841c4e9686ca48f477f47f0616222ba6edbc5d6eb3646c1777ed561c3342056f2dac), (128, 0x2a2c9090709f00b134898faf6a528ca84f8250f647e42628137292f844b469df05573c7c5fd83ad6487db06e3cd986b123e1e9c527eea43f721f0dec5341c7ba44a84bd7205600f912b6b7bc590c6e4d21dc154e5cfad6eb7c69d9883ba9fe1438a539825497406d7629c78c5424d3f21eca6abf771b5b650e56d61659dd1469), (128, 0x3bdb9919486554456cd5db406770c55f6ef57fb80df4fce11be373ca08c3b5dc31f9c7532d7402d153ba60d90a116b904a25d28a3c90575b68cc491b5889c30362ee278a14672729753ec5d8143a8dad72d1e0831e31b191221c17f86ffa085507e984e408dfc603229ff62317884f0c316a722f3edc2346634084f04553e462)]
private def wCsB_10 : List (ℕ × ℕ) := [(128, 0x30b5d494b49b866548230a50161ef52700eef3302b279d504b9a19e66344701089c0b847bad3feb7e9b3bdb31d264e578954c6617ab79e32a2048c75a9552a4723d32f55455e3e07c43d2342061749d02bf1f9b27ec3fad75240b9e0883c73e47bbc933270c432d3fa647751d4936a01edd0bd00b8d556d42799daa1b181a06), (32, 0x66a5e6df2153ff0b3baa240f3f8fde242ea30ca8639ea7e4744ba5751325de5f)]
private def wCsF_10 : List (ℕ × ℕ) := [(128, 0x6f51bede3e904cbc00e0b5b86804e1fa61e5d02f50bf47575f6841131301feeb7ab2a1e07cb901bb492b768f223d6e8e3425dbb871aab6ed48116bf2071cd39b1f9cd1212817334c3d8f30a82cb3d90516521f004e0cb1af4b5740ed78e973d37dc883d863acba7a251900b82c3f6c3b75a9ea253e3bd1e463ad11b45045ef5c), (32, 0x7af3d3c41c924e020d9da583799974c67c8b91d02cd58fee65eb44a86fb13aa1)]
theorem wOpen_10 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨10, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨10, by decide⟩) = (wRV_10).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨10, by decide⟩
  rw [wOpeningsAt_10] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨10, by decide⟩)
    wAffine wFold0 wFold1
    (1535603025 : M) (1283220544 : M) (2039561083 : M) (156706390 : M)
    (1709998044 : M) (1612360923 : M) (1296689054 : M) (1570984167 : M) (2082806863 : M) (1915873103 : M)
    wCsA_10 wCsB_10 wCsF_10 wOpenS1_10 wOpenS2_10 wOpenSF_10 wRV_10
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_10, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsB_10, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsF_10, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_10.1 (by decide) (by decide)
    wGeom_10.2.1 wGeom_10.2.2.1 wGeom_10.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def wRV_11 : G10 := (⟨(⟨357686300, 1685205690, 1742074925, 546329552, 874206877⟩ : F5), (⟨1631671901, 125745803, 1636103505, 1388878266, 2029966314⟩ : F5)⟩ : G10)
private def wCsA_11 : List (ℕ × ℕ) := [(128, 0x2e2cd2b178eef1e32153edee536b93cd20d354123f4efaa7094d8e1b1201f1c65c9305544a271a1448b349c20000800075d2d6a9041851594bc9fc7700a96aa16d47706723f3b75c6031e3e77f49a2ea3a6204d6298b3e0568466f274d0d32b13141a69c250caba1390cb79e000220e471fd4a3c798610181738f16555d53b1a), (128, 0x2a615b1363f382a02892a11a46fcfbb673dd5dac4d1a3d952fb819f06bec25de3105b94818a1b96a5dbe2a072e6462453fd4b5fb2b4eded2398c203f78b536816e86f5e80ef038176375d30b58e9a0533d05fd14244f78be540aaddc280c731f252acb215a2ab0ca5e06308d1cf565204ea338b85bbd95f4762ca0921123a9b4), (128, 0x5dc2c5bf3f0ddb14245df59b0a13300c23bc2d535e59f39277c1832f60b31e68641d42b85e6d050e5aadf1c608b566eb5f07e41f24aba4826b71054176c1e7483319377568258a242ee8eba66ce131f276c9dd2866e8eccc5f3b55a06f7f2f6234c56c5e5d498b8e7699f2a217a835f7606b3ef53a3ba09a280b3ae969b66502), (128, 0x576442660e8d347723b41aa071d626462204eef55e1c31324f1f01b65c96ff6777719a472a0a326770cb14bd5a2a8e8a2d78245b66d519706b4b6b246c7cf4242f6139805299e8426b1367713aa672de4fadd1d815db9b093d97bfa8381a57de66a1ca284ac0304d2249012534ef30d258e3c5e8594ba2594884ed5655a5d660)]
private def wCsB_11 : List (ℕ × ℕ) := [(128, 0x3bd7b8ab42a04e841a9f0d5b1f4d79eb305a84c7520ba6a6248d65e8001a5b8f7a38128b7f4fb8816897e80d0c995d994df6d9490bf5a30423de87305a6d6fdd212db4487aa8f1b17db92dda04066cbd15935beb6f31d30c2b9218cf3b6b2fa51b549fc513de35b815d7b33a296424f9358040d604759f84490a4fb647a8ad6c), (32, 0x42c7419622c24de03bb5d0895410021b2432460262c71fb818f810db7e566f40)]
private def wCsF_11 : List (ℕ × ℕ) := [(128, 0x7aef8a602acdc0a828c0bdc6681761ad21113fca63847a2c0eb50ce11725653644369f5c24ac15ed6b2e683c0dbaf23b529c54de708f79f43cd8db282744b46578c72ca365943fa3550f4068433b62ed4c8444b826ca82291561e91f2fe5b9f444e1ad0c6d834d815d167bba7eeea8d713eb35442ba3bc3a211d0ceb3f628038), (32, 0x70b6bf6e220def0b0e38ab6e6d384c3e78ff05ea63e2fe085d5d14133661d9d5)]
theorem wOpen_11 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨11, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨11, by decide⟩) = (wRV_11).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨11, by decide⟩
  rw [wOpeningsAt_11] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨11, by decide⟩)
    wAffine wFold0 wFold1
    (1637973249 : M) (151322127 : M) (824035911 : M) (660254222 : M)
    (159845991 : M) (322636454 : M) (1615721454 : M) (1187013518 : M) (166291296 : M) (1804479807 : M)
    wCsA_11 wCsB_11 wCsF_11 wOpenS1_11 wOpenS2_11 wOpenSF_11 wRV_11
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_11, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsB_11, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsF_11, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_11.1 (by decide) (by decide)
    wGeom_11.2.1 wGeom_11.2.2.1 wGeom_11.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def wRV_12 : G10 := (⟨(⟨175686181, 774790162, 1662761332, 713556717, 1568806544⟩ : F5), (⟨1050433514, 866995558, 2145232311, 731553871, 497127631⟩ : F5)⟩ : G10)
private def wCsA_12 : List (ℕ × ℕ) := [(128, 0x3d19f7055fdc7df94fcc4b9222d7c0f96d0ba03945567e7e480844d80130eaea3ff801b20d9f761561a3c00975f60a21191b9f231b2007145792a403259f92127459fc0b396a9d72507faa7e745b7bc555ba1e4f17452da03aecc575381147c82a3cccb23d4d5e266aaa91ef47224e523bbfd31231fc00c2332b143858dc44b8), (128, 0x5979d2392c4d69ba476f5195096f81a548743432569043dd0c42048f5b6088e3219414da0199f7f6121621db4f2e1fc442244ef8544d1a5e30e864bc3d5a685979d49d18150ee0e05b203c3060c64b027811828a30cb7e7c5eba929c49f3bc634f22f8a72a587126613adaf0730efabf242e621a3ba3af9d4083d03f0baf6189), (128, 0x7f9f81bf092376cb6c69086452b4b98e631a66683e86636c0acc4efa6f3ee11a403776c347357ffb52b6926a36e73d380a2135d52fbe81ed50d305d810ebe8cc43793adf186b718f169c90295ff5786c607875b1114777fb5e6cb9993e7bacb262bf1667491b48242c29ce804646c1d349f2d56927eba24d6b00b7851212e3c2), (128, 0x50564ca747ac60d530153679213f5f6a550f51d449e0c0ee123df1e37bae25d7673bad3063ffb7a322aca847292c515b2a6f37557490737d58f3558b2c8571011707c745259652dd22deec2433ad92645c590bbe09e06bd02f61d0663231e9c66b8e27674dccde1332ef720d61d6f1ec6d81242418f541c148c1a86000ece4de)]
private def wCsB_12 : List (ℕ × ℕ) := [(128, 0x50b704954425f9512483e855fdf974943d472e031e75a35388c20d55558109971ab862973a1bb7c7d415d0630715b53347985c52cb04e57257ff6777ae846df0bee9e6d29ec1614535ce7aa249fe127023e770f722cb597696442da1fdc3b89100e06e0008e3734193e972907d7e37017fce6de23b63d4a4147f7447ec7d2f7), (32, 0x20203d665a22d8096b00ce4e6dac3bd57ac3f078071f68bc739cfc6226590c27)]
private def wCsF_12 : List (ℕ × ℕ) := [(128, 0x14da80a7eb0470a09906c183b7d58e70b4dbfab59588479501152fa459e3eec3824ff2e699607106112eef25628d0537eee4e934e4212385100039040a977546709733a4437c72509e159304ef024ea66740d7156840cee021200410b63521c7c99e658513f559923456e716335bb821ca8f0c67034c94f520d33c71aa660c6), (32, 0x6337a71d1681a3d9266d170c345b78fb4c49c28e72e3039d3c51289742b41948)]
theorem wOpen_12 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨12, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨12, by decide⟩) = (wRV_12).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨12, by decide⟩
  rw [wOpeningsAt_12] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨12, by decide⟩)
    wAffine wFold0 wFold1
    (1034933878 : M) (1336348150 : M) (197485077 : M) (1360695743 : M)
    (663603253 : M) (2056253259 : M) (844872714 : M) (608913890 : M) (885690684 : M) (1663594689 : M)
    wCsA_12 wCsB_12 wCsF_12 wOpenS1_12 wOpenS2_12 wOpenSF_12 wRV_12
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_12, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsB_12, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsF_12, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_12.1 (by decide) (by decide)
    wGeom_12.2.1 wGeom_12.2.2.1 wGeom_12.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def wRV_13 : G10 := (⟨(⟨547244502, 406289193, 611902575, 364258973, 373807349⟩ : F5), (⟨1626021705, 1480925388, 2085216113, 1216079708, 1478021741⟩ : F5)⟩ : G10)
private def wCsA_13 : List (ℕ × ℕ) := [(128, 0x3796d7c039831c1d619ce4352e655fba1b5199f2166e306950e67f6d3670bff66a83391521bf9d3a316627f87d680a13649b9ed514b1f76368638d551beab9ac3e0cfa5b129a72081288e1724e6b129469437f451acc7e62503394c753acb8971d8a071b4771f6a768d97fb11395b1e503994e91617dfb7f153af8d356d7afc4), (128, 0x2096f4815b761539021d034c1096b05937d3ed70239c6e066f5f97a57351ef6921e58d85549182ff2d9160c5250c1e0f3f23771b7cad7c621e144fab2ebc9e612c4a989306d1162a45edd163364d75c46c6d885f606de66857690fe42fd3c4d474ed06b50aa8360438cfda99081eda205c8e5e336414f06b58f213de6081ace2), (128, 0x41b8b1fe00b22ff624c9467761eb19557ccaebbb2034726b70d7c7b02d4af42614f3d9495a3790cb18404294597e304653c491c367f41205182c6c38657b54240c14fa463ad139481b66a34e28d7091e59ff98f02d2e76b75e9817982e8cd87c7c5c6d514dafa2eb2ca8ce8c59792dd67c5f4b473417b7f96f88bb3d7d3f9a45), (128, 0x4a02c7075cf9a492775274e14967ff2f44f2d25f12dbb6df770af1d93b4b1afd35c4a23a5358f01b42707513187d40f27734e4216afe7a7f77f2cc556c32293f1a4767bd3362ede2362adc0d0f3d35d624a11f9145cda28e470397bf6494607b74db5e8a4cf766585d8860601db1149a5361fb187a15c0403a4517590753afbf)]
private def wCsB_13 : List (ℕ × ℕ) := [(128, 0x135864bc2e14bafe614f44b43980c11563a25cb57238327f7efbbda9533eae49460c8e2129f1d6ff7d4814431b87c21d141d7a9423e1517e48c90b3f5035a1c63de399394843f80108eba393443d239e2b1b30536246e32c42c078c224366471533b333f6ddc701824e6da162acd4c054e1988811fa16b674a3f0e8e3aec87a8), (32, 0x6b4df2cf146b17b900cad2570086f8722a481f2559b837d034984e7010bae10a)]
private def wCsF_13 : List (ℕ × ℕ) := [(128, 0x339f44b878d6fc950f6fd31c1d7a9c7a5e87a021375fc8865d8a8bd57a91e4b0070f54005c72f3f017ddecfc04a42d8e46d8477c3d6c73b963191ee434501ad56a090ff92de276c9535949a6208232f87b3da8435d2d35cd521767761d755d9d73307e8b1548ce707111e9117205fcf91f25feb859d39f4054396d1c0ac4887e), (32, 0x2f0f30655c4d0f644c80432d6ca714735d73d61921e62f92585974eb3dd0b057)]
theorem wOpen_13 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨13, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨13, by decide⟩) = (wRV_13).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨13, by decide⟩
  rw [wOpeningsAt_13] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨13, by decide⟩)
    wAffine wFold0 wFold1
    (718630127 : M) (522589320 : M) (813007551 : M) (349615580 : M)
    (590613259 : M) (697692970 : M) (289471319 : M) (1041366480 : M) (2096989808 : M) (1948637041 : M)
    wCsA_13 wCsB_13 wCsF_13 wOpenS1_13 wOpenS2_13 wOpenSF_13 wRV_13
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_13, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsB_13, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsF_13, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_13.1 (by decide) (by decide)
    wGeom_13.2.1 wGeom_13.2.2.1 wGeom_13.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

#print axioms wOpen_7
#print axioms wOpen_13
end V2Model.D1Replay
