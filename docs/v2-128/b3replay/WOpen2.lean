import b3replay.WGeom
import b3replay.DecodeCore

/-!
# W per-query opening proofs `left = 0` and `rightValue = rv` (queries 14..20)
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

def wRV_14 : G10 := (⟨(⟨1986839926, 339471756, 1264361266, 872046003, 1615416079⟩ : F5), (⟨1820364331, 719232438, 571719108, 1926143451, 2090954222⟩ : F5)⟩ : G10)
private def wCsA_14 : List (ℕ × ℕ) := [(128, 0x3e0dcbef5474f5a709f1d41c261fc7b42c0f9d281917ff3234fdea2a7783644227e2b2582d0e7ae36fe10d63785bfdd632fc5f433e0578f20887e36c19bdbb727088813e3df6d6cd3254d07916553bff3ad23a9470eb9da10e2144c92c3b8b5a24a7d8ec08163fc64f1c1815097da0001ff6bf3e21abac116860a6d6515f81ed), (128, 0x55527d7706a2bf5d1b696dad4d1cdcf56ef8531325dccaa252e174fd601d0b675e2b43ae21567e1a4b9f3a0c03141bf534c30fa42b6f4120105fc4e17c3eea585c29cf366ac21d7b3c3b39b72c735b1e5f4c63681d5484ef2a83039c3f51bb6657f1363150d82e595cccc0d217aa95ad79b837de03b1e78166f5156e5e752b69), (128, 0x7cac31bb2006670112f689b83b4284882049e4af79ba092c2fa3ba711dec789940e288a71dd04feb49664c8079ee27e32499f75e211aedeb0fa2d1e273cfb6001f6dfdd410e36f093ef4c4ce7ae489e219fe86c85952b60929bf3c6818d8c8207fcd3b5b3cbe9a757d88526b020fcf1443f2d45c652c87127734c61339c35dbf), (128, 0x363997e33115c08072ab5fef4a24e6ce2e5de5825789bbb3424e0dae69631fbe1782f9d40b6c241417596eea5412e7207defc438512660750f1a82a54e122fca3366201d5acb7c2237f7aa397bcac4c413b1e2f51ec827c143c9f1f86e63d9a9514e991e1174708112f3dbe57a11a773464b993367a1c36917555dd1669a78a4)]
private def wCsB_14 : List (ℕ × ℕ) := [(128, 0x33a1ec3912b2d212f179ab7d7e7aa45d432d1a0b1948eb6fbac80b529f6f5963e5cb3879f40eb222003b3542f209815248e1c56f8680322c76259e3b2e9236117539206d97aa497285ff6a397ae40138d2c3646476f5d061fa24290ca26c9e4ac461a141e8e31e6507b6db7026635307f824ce235535be32de51693c4bab70), (32, 0x484936d311e7691d5f0340e77617d30e143b08b1309d6671088cdb036e7c872c)]
private def wCsF_14 : List (ℕ × ℕ) := [(128, 0x73b097527472df4e7ca4cdc27c83bb2b6ce3e253102d5ae420fb985a47f675a848fdf8c833a81bcb7bd2dc245c295ba1588a37464669d34f11215eab03bfc0241177375e0e73997676ee753863c92dc737cceb7a38bce5ce366f3e5d30b47b1410fa1c2a4e33b5a16f1d469b35bc916b4c1e9544032b0040255ca65463997252), (32, 0x12eb3bbb2c60c52776c25d3523b202c24e61c8314034d85b3506d446074304f4)]
theorem wOpen_14 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨14, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨14, by decide⟩) = (wRV_14).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨14, by decide⟩
  rw [wOpeningsAt_14] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨14, by decide⟩)
    wAffine wFold0 wFold1
    (472167391 : M) (76751795 : M) (1788804109 : M) (1567722705 : M)
    (963417359 : M) (1889501975 : M) (1181421436 : M) (1635467181 : M) (1662713266 : M) (1750896844 : M)
    wCsA_14 wCsB_14 wCsF_14 wOpenS1_14 wOpenS2_14 wOpenSF_14 wRV_14
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_14, chunksBytes, Blob.Sized_size])
    (by simp [wCsB_14, chunksBytes, Blob.Sized_size])
    (by simp [wCsF_14, chunksBytes, Blob.Sized_size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_14.1 (by decide) (by decide)
    wGeom_14.2.1 wGeom_14.2.2.1 wGeom_14.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def wRV_15 : G10 := (⟨(⟨497344047, 364291487, 1093977077, 1161361436, 1556940802⟩ : F5), (⟨890702161, 153113626, 513858144, 429237393, 1180107112⟩ : F5)⟩ : G10)
private def wCsA_15 : List (ℕ × ℕ) := [(128, 0x53637a053791c8b1080ccb912f3834ed1d593f756cb22f185c9a9c33281a477846e477e5103322b82aad173f2c03b71f0ac46c5a13bce43977eafd6224cb223f53210dfc57357eed22fe78e923deb8967a9cb61120db38ae5c87fa5a25a925a53ea323d9365cac86480ff9cd0ec35b923ddf24d51b6a681d7f6b23a6167d67e9), (128, 0xdb87ce0553a35c538921f281767c9545670ffbc6bee23e436a6e6e326b4032043cd894724a1a8160eac08d6667dc64f173772c31512cc2530e3779d237978451722e48d1f85505617b44815206961ac07857e654734e56b14e267840390993b7e6d3f9867a019b3729cdff51709085671b1e3fd7e95d9803b930eb349b73216), (128, 0x7516c91d2c570bea7066739160971da00095f7506c05fdec5625f3204521f10a1cdb401714a508be481c5fdd3d7fe8b37475fdee2510c2ed7759325f75e76538070b9f04435f82546f162a3a4eb1df5f4a88999e7a61e96b5db1900c489648b708915254619b55825e1f5600078d9f5d1c7c3bad446367df4fec9371261b8270), (128, 0x177546ef293bddbc6e575b1a5069a14b4e53e4067f5ef00460284430186cc55348a5018351cf972f12ac74173e1835f118701a083a361d9a61abe6b67867ff5b37c9d9e471ff0665013964e11a3b49ac096a636b4bd6c4c42b2453fc7a2f75b84adb514f52ddc37173ca6786389433fa7836645c51c1b8e3554c1b105bd0857e)]
private def wCsB_15 : List (ℕ × ℕ) := [(128, 0x7f630a1b481f2ab17b316677114698b0044792066779cbbc135d83c7342c6b59196249b64bc9270d1216e4545e0adfb3162aeccd567e032c4b0679bf652086b15eab52423d5200a50df182c90319c979198a963419a5f25d148540bf4e39b0e25255f2ec7bd480263ff44a76790fc6f36d63b8fa4b131af05d724fcb7a1ed259), (32, 0x7f9458a63a80a75c7151070f727f8cb6706b8d9b13ce9c6917388a956e5814db)]
private def wCsF_15 : List (ℕ × ℕ) := [(128, 0x293e411510d49f4d016d9add23872f3c75e680843372ac5524a258ca200b0e652bd87dde6820a8b20778c84b47b33ab64a5bf10771b0b505631703c45d9a9a652f9f8a3c5a77cd34213bb71c315eeb034c8ea80f796d398c1b4c2a44125940276da5b29f541e325a7fd99eba71a5779206dd2dbb0cd86bdc0efd38ee4c3d9693), (32, 0x7709dfe91c18bfb67aac196a3639e3e07e130c91032cf63274529aae21b50213)]
theorem wOpen_15 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨15, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨15, by decide⟩) = (wRV_15).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨15, by decide⟩
  rw [wOpeningsAt_15] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨15, by decide⟩)
    wAffine wFold0 wFold1
    (106844758 : M) (541144526 : M) (2099358740 : M) (65701017 : M)
    (870884409 : M) (1597651782 : M) (929840324 : M) (610664771 : M) (671409514 : M) (95093965 : M)
    wCsA_15 wCsB_15 wCsF_15 wOpenS1_15 wOpenS2_15 wOpenSF_15 wRV_15
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_15, chunksBytes, Blob.Sized_size])
    (by simp [wCsB_15, chunksBytes, Blob.Sized_size])
    (by simp [wCsF_15, chunksBytes, Blob.Sized_size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_15.1 (by decide) (by decide)
    wGeom_15.2.1 wGeom_15.2.2.1 wGeom_15.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def wRV_16 : G10 := (⟨(⟨182893395, 1771931666, 1666979030, 1546676122, 417253932⟩ : F5), (⟨2027960468, 1562970803, 829872933, 1059329437, 863982158⟩ : F5)⟩ : G10)
private def wCsA_16 : List (ℕ × ℕ) := [(128, 0x396d487b68379df0767c6c9e283f6e303022684e40ef38c24d7116b44734a87104ad34c663fa162571130b735a10aae70b09817d5489b5d504d72bf24c0671d15a1d6edd19b0683c27b3f51e5067a2db163ef6f15a1f0c8036a66a1903f651e5678a042009209c6a393bb34a52c6ef387adc2a352f7f82c868a0a53b22660c4b), (128, 0x45bcae624bd08e1a00c1f2f861fc8e6458f8380972bcb911196dd4ee5083540c591cdb41650c4f902952451c327af6de5bbadcd5238f3fbc2c26d70b6bba99863f95969b32dc54a12bca169b1fe44644691fc766386954702ea785796d88040e00e70cf0334913ac3b2d0ffb5547535e79187b43197c30bd003a2797379c08e4), (128, 0x29492e214d5da354009fcb59218ab1d42c10e3fc03c622a755a010794105edd323d66d3d6d5f4fca3d1e063576a984a746b6a7ab47d6e0092413def907db16f13ef99393556be2b95d3ff5d96d1a84011725a5892a3e578d032848152d4d2ec424c7b758540f82314e54564837271e716014f109512d93de25b55c363cf4965f), (128, 0x6015ca6e0fe0a2c8468a438c5dccfb2b3ffe8c805b41288d4f4831c46e1ec37d655a0528776a4e5120c2e6fc07e1e62845682d25596e048832a112b458e03f830a1b1dc4721e09096d3ebb301d8df1e421503bb447eebaf5665dab1c6e148fc371a406cb2ba7701430ae5a804c274855104490c537e2d36b05c60ad42729d1c6)]
private def wCsB_16 : List (ℕ × ℕ) := [(128, 0x3b34d2ce2655063c27894e843d291d69008b54723e1387a304556e1e26d0229e0e2485dc1a264a704a75eadb5aef28be7d9715c65915450d231ee5ba0b9ba9ea22946bc328775efd025a3a695cf2a87151e6c28d1e50add570b002da59f42699069bbaeb4e4c2af04769ee36726804282f8a352c2e053e39533512af73487b63), (32, 0x657a5b5b4d0a90815852091e29f989b2274ab9315edf2d7503401a306ed0a0d8)]
private def wCsF_16 : List (ℕ × ℕ) := [(128, 0x253ebaf01708d5e86374881f049fbfd230c32a1a44b54b6829f2edc176327836577df852088758a74ec0d8d86b2ca5ef7ca321f45dd8b8e8601086d16561749f3be6b3a3059a6cb84075e82106b98a876e8a36677fce055d5658659b6ce24571084dd47d5441eeb230cf90fb69624d3a26f7200f3bae99e01461f73f0f65c1db), (32, 0x43648a4b4f0943dc6a909b415d4cd38538751b4b2e88aa6e36f4d5e83209d886)]
theorem wOpen_16 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨16, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨16, by decide⟩) = (wRV_16).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨16, by decide⟩
  rw [wOpeningsAt_16] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨16, by decide⟩)
    wAffine wFold0 wFold1
    (2145225134 : M) (2083389427 : M) (1067605580 : M) (107844326 : M)
    (2044647879 : M) (932864560 : M) (14655701 : M) (610594048 : M) (1462850664 : M) (362817555 : M)
    wCsA_16 wCsB_16 wCsF_16 wOpenS1_16 wOpenS2_16 wOpenSF_16 wRV_16
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_16, chunksBytes, Blob.Sized_size])
    (by simp [wCsB_16, chunksBytes, Blob.Sized_size])
    (by simp [wCsF_16, chunksBytes, Blob.Sized_size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_16.1 (by decide) (by decide)
    wGeom_16.2.1 wGeom_16.2.2.1 wGeom_16.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def wRV_17 : G10 := (⟨(⟨2036355249, 1921664320, 139396691, 2116465201, 335136320⟩ : F5), (⟨567118598, 1518544851, 1657051706, 292145068, 1154884052⟩ : F5)⟩ : G10)
private def wCsA_17 : List (ℕ × ℕ) := [(128, 0x6e58724f0e4b39151854d13377728e3f778283ed35ee38062d0b542b26a3b5633e8fb2550be3d807741df0ae45edeb091b6834157941e8451695005a7099290b4e5fbfe205c341953577b3834dfd75c117607b717eb5b3b073e8535859a88abc54fb118b0df3d9d072b0bccc10662f3969ef9c896588788974b7c4347fa0d269), (128, 0x24cd7c866814dd9474f0e5fb5f5234833ce078ed12233f59708fbfee5b9c07d52635ee137d5c917c27b146960ca82fe535300b7d02ffe91f2c16a32d178e413302128eeb396171937c0a22df62ba55d2717bdaf304048390189f949b47d925437bb50564392bb7a8684c4dbd35dda1487bfa8dcc5c928630558ca3dd6ac12922), (128, 0x3e1283440763533836ac778b124592ac2c59d49f5508f36c5e1538ca5817941051c4ec5b4ab40f080c97eea6211852ea5d0c38446494cd06491438f44a47db392543687c028b57ec04d6e3de4b41b6af07b6bad5536707052091bb737439471a71a268a75dbd72c21e3961c9023e6aa4451ebd83428c138c40619ac87c2dfdcd), (128, 0x212e74a32783185a7374eb95268cfa415c2112ef6c639a8520a5d248680930ea303ad43259ed4db45f386d160f7e08f20afe2164320c6f983bb924a862382fc6230a765d7d9953ad3bc30fb74e183fec7f79d51c1a2d3bb36d79aac5147a54550fd1d08e0dccee61187f5227416d7c61354a273776d6338352beecc3065ca8c3)]
private def wCsB_17 : List (ℕ × ℕ) := [(128, 0x45b29dbc2f4c8ea31302bed129989e8355601c131de687c5065572ea335085f70acc527f7c58bb561592852a48ae3b1a693dbf0371072ddc5402d51970672532034080342967941809961cde00d77e51081355be706b3b8637fb8d851518fe6978b8531d6e50745a5cf460bd451a5d2d3bca0e2272d7fd4a1726070a3e4ebc75), (32, 0x397a17d4419c4fd259c79330184f4ec4e0e399a61cbe34a1dcd37f1361ad030)]
private def wCsF_17 : List (ℕ × ℕ) := [(128, 0x4b5fad0843f7836a2629194516a310905fa394f83bb683160c34a88c4c14d71e69c31bfa7f906a13308c4fe65467901258701e9658ea896226807cb165956690733657f02e250aec7335d81c35770b7c7ef2a4307ad6f8035e5de15365e6c5794b704aa9409e86672c9fedb45c7c960f0c8aade24d0241b46e00c1282268960b), (32, 0x367257c93f8d01836f55dc564210b0ae1d75818f4aba94056a85703a74f23bf8)]
theorem wOpen_17 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨17, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨17, by decide⟩) = (wRV_17).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨17, by decide⟩
  rw [wOpeningsAt_17] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨17, by decide⟩)
    wAffine wFold0 wFold1
    (213185943 : M) (586289609 : M) (654258972 : M) (1203793132 : M)
    (248256673 : M) (496330269 : M) (1096351780 : M) (438858221 : M) (188202716 : M) (929463294 : M)
    wCsA_17 wCsB_17 wCsF_17 wOpenS1_17 wOpenS2_17 wOpenSF_17 wRV_17
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_17, chunksBytes, Blob.Sized_size])
    (by simp [wCsB_17, chunksBytes, Blob.Sized_size])
    (by simp [wCsF_17, chunksBytes, Blob.Sized_size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_17.1 (by decide) (by decide)
    wGeom_17.2.1 wGeom_17.2.2.1 wGeom_17.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def wRV_18 : G10 := (⟨(⟨1732741148, 2067818169, 1526915056, 1815176490, 13623928⟩ : F5), (⟨1882381345, 1130058346, 368486809, 2101844888, 1200296652⟩ : F5)⟩ : G10)
private def wCsA_18 : List (ℕ × ℕ) := [(128, 0x54a531b37bf51eac04cc50d55075385f3b5894fb5b5b9f125f866a4f262d424479fec5f51d484d5369dd028266d4b44254c2dca34b4f4af17c6717487db407e543b1d57d39c35550251bf14a5906ab393d4806af2249568c56e41b0925dc031e32914b8e03c27b5f3b92f3cd3a72aab91194ac911a2009da11c802325e800f40), (128, 0x1d20802f3d2881b85ca64b7b4caab4145362ec4b27da78bc2672dacd6b686a9016c0311e79494d106a7f0b220f420ea96138529141581edd6fce831d39fc28b618d096b50b35e7d36384fa0244d927972bca23dd29fa41910c8ba0210bb642611ac0fb4a1abe4ba779a0378a7b748ad3617e51061ad57f8c64a51ca632445e61), (128, 0x4beaaf340fefe7fb7045d0004ad8c6c3780a7a7f1d94e951016b29921a7289d872a771c4717847c9351c625d384ce0c9201800e00a96bf9b06ca10d761af49347c08a9f044d75d4b250079200649885d12377e530798d30176623c7600dd61c8158b95e7212af2502886c03906e5116c1c050e762dbd05b918a9062e5d0166b7), (128, 0x365122676ea14b1c629b9fe048aee1ce1acb74867d1b842e2da3688c35c341721cf58e783cc9849128920f434cda56fc458fef804a1d80e96109d80c6435c434666d8eb65718f0ae7893f9cc7fb8bc731b974d392792dcfd3047bd8f6b368d5a6363de5d06562c8b5a1f20f862bf51990181a9591503f56d2e0b86920e0e4bdb)]
private def wCsB_18 : List (ℕ × ℕ) := [(128, 0x4c96fab45c3ff23523a091367fdece06462b3ea024da0453081795eb1c9aeb7b4ffabf8741b3fadc52f8b3195eedfbeb7b8ffdfe12b6f07f3981804f043e691462a5cab1109909200410374237224fbb218d507e7608ecac49c2fbeb2de21db60db6af14548bb24628862439794e743f7979b2e93f8f56f37191410d2f81598c), (32, 0x47db360e16a1801413a5215e6b0a79861608c08b7a520afd09efd1c36b54dadc)]
private def wCsF_18 : List (ℕ × ℕ) := [(128, 0x3390d08360d69b57223b57040bbc05a340f4384874374d6d77bd339814e7da3e4a6e96666f59fd2406a95f984504ca3033602a3752094af250396d8a72a35d5e78031a507c1ed4362a99f1ee150e2d78790bd03e006f32b23acc8e740a31b640544875e327c1bcd12a3e611c79c78c622d039f89537c0ac42c2358d4200bbf03), (32, 0x5e8d2b3f6531d013657c1ec33fc8e4722efd061b75949965726ebff9677e0720)]
theorem wOpen_18 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨18, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨18, by decide⟩) = (wRV_18).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨18, by decide⟩
  rw [wOpeningsAt_18] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨18, by decide⟩)
    wAffine wFold0 wFold1
    (1377060525 : M) (1879666332 : M) (2106161869 : M) (2047772180 : M)
    (1314528601 : M) (582196419 : M) (600750157 : M) (1059222844 : M) (755493171 : M) (1074089823 : M)
    wCsA_18 wCsB_18 wCsF_18 wOpenS1_18 wOpenS2_18 wOpenSF_18 wRV_18
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_18, chunksBytes, Blob.Sized_size])
    (by simp [wCsB_18, chunksBytes, Blob.Sized_size])
    (by simp [wCsF_18, chunksBytes, Blob.Sized_size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_18.1 (by decide) (by decide)
    wGeom_18.2.1 wGeom_18.2.2.1 wGeom_18.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def wRV_19 : G10 := (⟨(⟨88450612, 78609835, 1823433785, 1526019322, 1456006301⟩ : F5), (⟨20404802, 498551795, 1204613846, 286501476, 1720340207⟩ : F5)⟩ : G10)
private def wCsA_19 : List (ℕ × ℕ) := [(128, 0x8dbedb301416c5b1fdd17c66c5df29468113cfe38f9ab802264d0ba779a8aee6dce64f90d9e5ff4211c47ef4857ad7945b17d9a71f9d377076f256457054847672463ca60ce032527fa062c28243ae3074c2e2b4e93d6701aa85f5a1e690cbe0b3677c22d3e09a54f5a33511318ed541aca31a051fa110a3f93692625b27bc2), (128, 0x31ba6d432a5de3716f40633c3b020ea108f6d1f557aa64f9230b78916ef2b0a04d663aec591de3c77c9a8717784d722132a7708457e07d810dd25394478e17a146dedef445daf2240460d9262d9dfc3b0cbc11c9024265ef5f3a9ed640a004072dd95a2a69f0d46d08633653293464c4280687330d3d1fcd3a99d65e18b3c6a4), (128, 0x242abc8b6a430426026a519f48647d7d0aabb03247e17f5927bf2d11579e4e364319d7bf72794f4b013954b16050fc3a1ece1933646a9be47ec9e06649ffa37e0f64e98e187b8c494eb3ec43762081a8613334c8239615f06d1e5ffa37a2e24867c8ac3374285c455e9d1a8021742c413628042f7fa823ee16d0196f6aadcc1d), (128, 0x8d04097399858784f7889075a1f38502e1a0b082e9138d20ce43bdb571e4fba402a2b0025fb00776443e58e747f447c62c6def13f4aa9be3bb866c4463ec1ba32ae6f9378d8dd29611bf7651bb3a7860bef3cd254e08cbc327d5baf4e29b766416adddb4bad38142995c27e245ada6667bd7b5a6374ef736316c5fb44c3b9ef)]
private def wCsB_19 : List (ℕ × ℕ) := [(128, 0x7ae5820e6eb743ea1461f01d0e0da5c52746cd087205618d42ac5ea738dffa1d7bc3c242586648914cb57728748c01e40161258b673168d16b4697f346b173d95f90f5bc5dd9ff546b79c8a1504f4b5557def1076cb6772b401c613c12571da21ef11a515b2922bc5266c7b30ce7f0d8765ff511346d8d2b468ea3724eca3407), (32, 0x2e4b52fa39fe216b5932cc834980c94625db9c137b11609e401343c77fae624b)]
private def wCsF_19 : List (ℕ × ℕ) := [(128, 0x61cc086b2c4465275db307b14ecac043159587c959ad5d5b23437d147121aee93c2f62f06a78d1ca255ec0236fbfa6ff4ed6618a191230da0a62698714c819777d04be877f5a514d37e535fb45e62d4c42c2aa2b0d5ba5d2612694aa616fd4337d2e2c6f4850f4d42c93c6e17663e5c3630463e001bfecde124200bb1af3d5e1), (32, 0x56471b474df640603acd9d648704be45c5ec28d353880ae6ae756f262d13439)]
theorem wOpen_19 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨19, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨19, by decide⟩) = (wRV_19).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨19, by decide⟩
  rw [wOpeningsAt_19] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨19, by decide⟩)
    wAffine wFold0 wFold1
    (1210358871 : M) (843650486 : M) (268346896 : M) (1268259174 : M)
    (201224684 : M) (516505641 : M) (407096801 : M) (934283104 : M) (1999296117 : M) (911273774 : M)
    wCsA_19 wCsB_19 wCsF_19 wOpenS1_19 wOpenS2_19 wOpenSF_19 wRV_19
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_19, chunksBytes, Blob.Sized_size])
    (by simp [wCsB_19, chunksBytes, Blob.Sized_size])
    (by simp [wCsF_19, chunksBytes, Blob.Sized_size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_19.1 (by decide) (by decide)
    wGeom_19.2.1 wGeom_19.2.2.1 wGeom_19.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def wRV_20 : G10 := (⟨(⟨562678614, 871818997, 2105383653, 1161300484, 1752093831⟩ : F5), (⟨1605620754, 434804478, 210953160, 534908860, 1614086118⟩ : F5)⟩ : G10)
private def wCsA_20 : List (ℕ × ℕ) := [(128, 0x55fdd8528fec9e07bb5fe975a57e5170298df7615271cd71fb0441c50c09dd962112d783fd5dc5f4e407acb186988374708292f5e2645ba238da35004eb0ad26d2201c819b30710709b78710d6e959e265385101d2fd2bb052be34e022fb1205da9a9e731a08cb81bef2cfd3b74bd8f551db2dd61310b3619cc63b20513632a), (128, 0xe39fce609113e920f4df7305004104d1ff2e67f08585dce1889c934165ed108326b707f029ca0985ebc45983ac6dcf808785b1e4f7a2d397fbc3c20575cb9c75ee48ac73216e12338623e4e35010ae8422832883a6a2cf01af3d3780e00b7805b553b14751c502410c6d80f614fdd9b73cbbb7e6a35c4065747317125d99237), (128, 0x530f501d7c24cbf0782955724b27a47c55276bd41c32ea29262ff7c327bd73471c712d3177f21cf510c5f5895f0ea40f6312ed6c48deb6fa5719f09e543577e31826f488026f45fb4c3f17500e4857bb47e67e78460174b9770fb5802ff7887c5a357b85623bd9e0596d2f3c6af2987c1bd95b757a6dd57946f297f066385b24), (128, 0x2da44ca858f128ce1f3a1e41008895253a8ffc576d8893f957909a4120fe2d8c123f57dc71dff5ab5383123e592e49cd2cc760180f2ea2ed09b6945623c014c80fa5824f0ac54728784d2cc7529cf0ab4723f703307afe9a29868d0d42b1774f4295d5154e515dcd3b7c2e3c1aa79b4866faaca338f233f714346af82f9e3ff5)]
private def wCsB_20 : List (ℕ × ℕ) := [(128, 0x3fa390c91b47bca35e28e6de120f5f181583cdb8053fe0e81c6e21767cb3cda513b94dc91ce79c6271c37ff1025ea1983d1660800f81af33735009ab28796eee758e0f485d3dfef44d8c74d133fe8b26572c19ab0888d5635104098956617f513a6e13703df44cec1a0ba3cb4c43342524624a1a460b422907c60a317299cf91), (32, 0x6eff02ca4e8d05fb6a5baa5f76809d6d57940cdc2507029c474a77737f9ab3a3)]
private def wCsF_20 : List (ℕ × ℕ) := [(128, 0x5e8b964e3c28edbe597ed395212d2d6065d6da9f169071c45a9e5948007a061b05e61f64130f17f641f4f24d16f5f5e72d8f93613f7f8e8b36a9eee465e9416f5676dd9260d087c61c97dc433473be1d3229516d0b133a7630aa17b87191c5be309f64b528f438403274c46c150b057341f3b946577a903270fa77de1eb58de3), (32, 0x3620e47768d18075652566fc556bb8ca5bea05140c690dc356110b98673fe30d)]
theorem wOpen_20 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨20, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨20, by decide⟩) = (wRV_20).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨20, by decide⟩
  rw [wOpeningsAt_20] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨20, by decide⟩)
    wAffine wFold0 wFold1
    (1451602873 : M) (65234323 : M) (617091852 : M) (1091304182 : M)
    (223080338 : M) (2050694731 : M) (708776435 : M) (712472510 : M) (751403758 : M) (1597157781 : M)
    wCsA_20 wCsB_20 wCsF_20 wOpenS1_20 wOpenS2_20 wOpenSF_20 wRV_20
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_20, chunksBytes, Blob.Sized_size])
    (by simp [wCsB_20, chunksBytes, Blob.Sized_size])
    (by simp [wCsF_20, chunksBytes, Blob.Sized_size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_20.1 (by decide) (by decide)
    wGeom_20.2.1 wGeom_20.2.2.1 wGeom_20.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

#print axioms wOpen_14
#print axioms wOpen_20
end V2Model.B3Replay
