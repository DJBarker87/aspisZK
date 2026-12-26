import d1replay.TGeom
import d1replay.DecodeCore

/-!
# T per-query opening proofs `left = 0` and `rightValue = rv` (queries 7..13)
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

def tRV_7 : G10 := (⟨(⟨2030065883, 932910260, 559196385, 172962296, 377760844⟩ : F5), (⟨148891946, 426446462, 341485637, 580934545, 89628074⟩ : F5)⟩ : G10)
private def tCsA_7 : List (ℕ × ℕ) := [(128, 0x2269c48036e11d422cc3c0d11542e5e9638e0bbf029a17234d8d8d841297442638b12782563daab64cefbfef132d040668efd1bd6da8dbb06e8c1eeb2e4bcc565fb44e9e5d168a9856585a0b369cdff7734fee4829ae77d31cc2f08e6658730e0d1d9d755dcae2070bd4db6e5ff9e9cb7737383656e2ae710cbe50477ebee867), (128, 0x21ad223f206ab243129e52a565c4122457f1762e601df0e754a083c53977e5e128f32bb43b64909614662f0c7046a846390d2f5863bac7d134a2cf3b23c0fee53abfafc12ce5aea6273127fe37136d761a116d9b5d1cbab3393dc9f73bf786196c796f2074ba943f610a7cf22c5e175c6456a4813f5e8a097fc2dfd60f8f1329), (128, 0x744fdbf31ac305e27e6cd69f337a5d391b26188e70bb78887670bddb5739537534ee86612972dee17f1ee42019c9746c02fcc5396ff0f1457fe7346c11e0f7d80eadf786114996e41c5d317f522a9662534fc37c36de79013bc6ec5f6cf1c24f1b6f959f18d010a939e15b7a4d671faa09f6ef7708cfd58a55dab2703f95a791), (128, 0x4b3203bf5a24f033180a658206528c65467645d0407efe247abb141e463d54f97fe4d41c61c2bb2260f97de761143fd06a9af6157df092327e88650c661dcb756a1423567430ce2a57737a4b05562173601389367a34b42f3403124445bff4cd21e2875f5dcca34b2ebdddca0d0645230cd484c020ddca41170b81865f442545)]
private def tCsB_7 : List (ℕ × ℕ) := [(128, 0x5929f6fc7ef2d4723db029a81a3278f454d7d36d30b3c9136f2ccb650ca51dbb72416dbc69d5bd9629af95ed760fa43644b64b3505eb3aa81c8bc18075a1de473c9a9a936c4f8c1b1fc6113c5a96b73e3eac417653e3d5ab3f3629b05b2185c15f86d0bc436758973ede271e234dd3f501a549035d06a7bf2beaf45b75e8c988), (32, 0x58429b1c255393927a734c8010f950275bc56d42422bc3316af4b24e5f09cba9)]
private def tCsF_7 : List (ℕ × ℕ) := [(128, 0x6c547121590632af33bc13ea7d9b92a0407c985132e02b92441fbcb724d9ff382581aadc1add585905ff779736d45168113b67f30e1cb7d56f49490f7718cf0013e0bcf1793ec9d72042679e497388a244853f3f4dde30ee29e8dee84471fe5e1343328431cef23a7b165fc92446c92e1fdec939429afdae608cd28a1bb82f95), (32, 0x2083b5345f1b86a357cdb5833a9ba4e00b25f8d1353a0da2669414831f01785a)]
theorem tOpen_7 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨7, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨7, by decide⟩) = (tRV_7).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨7, by decide⟩
  rw [tOpeningsAt_7] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨7, by decide⟩)
    tAffine tFold0 tFold1
    (864857200 : M) (615251398 : M) (283022051 : M) (78775235 : M)
    (979777916 : M) (2033006073 : M) (1287312279 : M) (774145214 : M) (1727022594 : M) (185512770 : M)
    tCsA_7 tCsB_7 tCsF_7 tOpenS1_7 tOpenS2_7 tOpenSF_7 tRV_7
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_7, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsB_7, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsF_7, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_7.1 (by decide) (by decide)
    tGeom_7.2.1 tGeom_7.2.2.1 tGeom_7.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def tRV_8 : G10 := (⟨(⟨407225850, 187129105, 2134319137, 1200211123, 736548348⟩ : F5), (⟨251712478, 764860096, 719964892, 967300959, 741989866⟩ : F5)⟩ : G10)
private def tCsA_8 : List (ℕ × ℕ) := [(128, 0x397fb70a0a0d21ac0621609205473d6e7617bd66176961694ccb2f24418c36256df5d8c93e2cfdce6747d43d5b1e0c8469d569f322acc1e677bb622d041de3b8252a5363220453694f0513da12739fd72c3a61624a2c17954a7a1b886c46cb27634b099528e6085b708e439c133ef2a248e177b8127245761c52e5bd131759a1), (128, 0x5dcf38ab7e06e94b0229c83b0c87f85c26da7c067eddeba0049e60be684019e2199991f77e4fa0fa489239437d23b885167c65591183419858e164ad589f180853e3001542b709d04e1d22277544868708d31fa92a4b1f4676152f840088da9d262796111755e731119dfb3f7c0526415b3e4ab42f5f2cd35627e90f6cb31d05), (128, 0x1eff1ada66e7addb4c0c53ac0e294b4d5901b76a4552975a6ff0a37723cef86f5af302d2681566546053d7f74d6bdf514d84aee5774190c4504e4e49761e3be970d0ec522567200c1e09fb4e226a2cb05b00fef029c186d96cf26dc76d858bac7ea193ae1d2395914b7df5963ec3b87404c657da0b2c1b2151b6baf508177039), (128, 0x72e6af830b2dcb667c0588417ba5102d32335a427337b7f922296b65075ba151456f8699629ee44e2006a01f7d681e4d5c8b57120147e89854ddb9b75c210ae1779446517d8e2af277ddf2ca59aa648137d133fd6b8eb1aa76345c68569fc170336bfeb97391990243767a205dd245b313f4da35743421ee6f6475353b4db732)]
private def tCsB_8 : List (ℕ × ℕ) := [(128, 0x6205522d1df47424550ad3c678e3f22e4aff72840b5510b42dca1c1a125d90dd0f9e8f3475512a8569d50c37549323436bf16f886f17228b437d12e510761939080031081d62932675b9d2da071574d47ee53ff117c7e12d6a83ceb2744a1f036fed5c0176f443b02c924a8136b778f9493cb7e302088a7c6a1cf71c342e483a), (32, 0x3e92d00b6b24e74e6905a58c2a64d589203b7e1e05ccddc47c5302952cc3464d)]
private def tCsF_8 : List (ℕ × ℕ) := [(128, 0x261fe6d44dca17170ed8d4047600663564fde5336ef536ce41a1c6f51f194ad60149248e3a0d4b44131f1492335643ed531ee748648886c076891b974eab1d5d1872b0c34534073c37b0b10f2950e46f38c90634122c8e304ff5810332da469857aa024c3c05c2304d21448239e7653252ae78790b33e889624fd6384d1d4f2a), (32, 0x62a5a6a1033c73812d073402c1ce1bb76dbdaed005fd87a53845a186aa9a96f)]
theorem tOpen_8 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨8, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨8, by decide⟩) = (tRV_8).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨8, by decide⟩
  rw [tOpeningsAt_8] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨8, by decide⟩)
    tAffine tFold0 tFold1
    (1625181560 : M) (1466664340 : M) (805106485 : M) (1195197220 : M)
    (1411985895 : M) (2042674449 : M) (706525796 : M) (1514646665 : M) (566210207 : M) (708926515 : M)
    tCsA_8 tCsB_8 tCsF_8 tOpenS1_8 tOpenS2_8 tOpenSF_8 tRV_8
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_8, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsB_8, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsF_8, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_8.1 (by decide) (by decide)
    tGeom_8.2.1 tGeom_8.2.2.1 tGeom_8.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def tRV_9 : G10 := (⟨(⟨221608626, 2000920432, 570099239, 1047730843, 1703967405⟩ : F5), (⟨398248320, 1389232726, 1912319149, 248568870, 336628476⟩ : F5)⟩ : G10)
private def tCsA_9 : List (ℕ × ℕ) := [(128, 0x58c91a6842bec41d6fe5d9fe03f1109054687c4c54266b6d2c4971c152bc30954c0e93314e0ca0740ff8b0c47e5b1888720bcf1d3f6bad5554e493217b8fe6a8023c148813638c422905de91749e01276718fa3a397350cb1de3a6225a446c1a588642546b07c2de24661a16269973f80f5e14f048f948f131e0685a3082ac79), (128, 0x589fa0480564a7493b4d10f76547c0ed1b855cfb785c6e0f5413369773496f6d21d463561a7016684f9977496fb9939b0a54677d5bc2bfa5381cd9ff16140fa2526e5f2e63ed98fb30d2a9cc2dfa3083117a01447fa02b485e4ec02a2fc88ea870ab04bf6b0260e72bb56ac64faa25882a0ba9d0693c91bb70cbdc451734a0b2), (128, 0x4aee0e2a089391af1abf327b3e26f68a011484a753533d0274e005d17e8d996b37e342ae1578ff185e883aef4bd7e08b265f4808430caf8350cbd2e33f454c960b2324d5735b615b54c4109b4a0dea071577f7b7237b8fa41d8cf75f5772488f4cb4a4a8577228f967b1f52b4234ce1c250a30ad5ac5509e4ace29102edc608a), (128, 0x5f2215e072bb359d4ea79d007fef287c4a5eb55145118d5c1d73d8cd4576f9aa748e1e6140e9e59e3620da98511d01a41794fceb1402d5ab4b1f512c7d0cac2208b7e2e42b39e5b377b9831d2cdd81362f5a139a66a9437a3253751444b1969a06aac6fc20d7fe6c1e5e5cd10eb5d0fb10046f4f7bf3f61845592bf10ebb2fbe)]
private def tCsB_9 : List (ℕ × ℕ) := [(128, 0x2cec10fe6e6ddce012c052e243e6774471290afc20756510719ada386aba2b181874aa7215a35ac942cf828545e6f4f5358bcae51d6f1e5673da34c34c05a2e74cfbe521616b884c50c456cc2ded970c5f4ac9f072037ae35061ea326082c8fd0eade95b5059627e32b4d30e060080e43084ee2e4436e09f4d9ac521091aa262), (32, 0x2f36d28c254fefe860651e250a5176ec539077e07d6a186f6b9abec53178adaa)]
private def tCsF_9 : List (ℕ × ℕ) := [(128, 0x1749e25d7e3bc5194b70a7a861ce8c6f78b583cb63b69c345efc3bdb1ddcd03217ee433f3cf7dced33bc04ec65295de032a45a0e48967d1476357d33222fc987355bbc0562e7c2a04fc8f0477810b6037936e81952def2d504893772212f056a02f07e3763ec82d20c8f3e4d7f09222a2d3d2f903774b61d254894d212467cc4), (32, 0x3e15033b5a126fba748a405b0336d8fb0468e87d6955edcf42af20b2595d7b6d)]
theorem tOpen_9 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨9, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨9, by decide⟩) = (tRV_9).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨9, by decide⟩
  rw [tOpeningsAt_9] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨9, by decide⟩)
    tAffine tFold0 tFold1
    (1271308660 : M) (1047662276 : M) (1646623664 : M) (595394037 : M)
    (1807864831 : M) (118448468 : M) (898045924 : M) (1916709066 : M) (113849126 : M) (780686032 : M)
    tCsA_9 tCsB_9 tCsF_9 tOpenS1_9 tOpenS2_9 tOpenSF_9 tRV_9
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_9, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsB_9, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsF_9, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_9.1 (by decide) (by decide)
    tGeom_9.2.1 tGeom_9.2.2.1 tGeom_9.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def tRV_10 : G10 := (⟨(⟨2072917615, 1642126233, 2029250848, 1982158928, 1008844064⟩ : F5), (⟨347186039, 1221247609, 1901667543, 888234714, 461965505⟩ : F5)⟩ : G10)
private def tCsA_10 : List (ℕ × ℕ) := [(128, 0x49599c0002e990c22cf4cd73321c57933a73942a1cbf1ccb58ec223f19a453555ecc5c1a7a9a24846074da5722f2a399725209bb15948e8d22b34a0578e2a9e51432742670431a654192a7f0613b43d12ad70e7c09e7acde64de10c232b3711c1a85c2fd48b9f2d6014056cd43f553793e2a93d41d97ef590dd1e7ec42de8e93), (128, 0x173fa437717fd633571690b93add5a236ecd5d1e1cf783bc6e50adb1775111437173788e76b5fb941275e20a25881470249f3b064aafc1e6794ec5342bd5dc0e1d1ea5a2697c83241dcf0c916faa19867da74df50f32c4116fd635d76528f24f077f6c0f58196dd90331776a0b04af4c1ce765a30b5ca1d76ec55b02239b32aa), (128, 0x56f284c00a5cd4c16f5840153ce50fd74aa1e3c168a1d2c833d2afe56d473229527d27477e5255fd4c8752ab40fa760f7c1aae235c371a52360a2a051ef5ac2278cef3704210edab61b56d596b32cd931f07fecb28781d61270f4712438105b548b994d01f5b5ae33f6a083069ef337a330b342220199fac145e9b7f4e5ece89), (128, 0x42cbdda75c4b9c261af869982db6c940111f07355332feef075642d86dad6e7605833729314664485b179863316f1610220a53940d9268c9446e06c63773872e1c5772ca287d98d37c525f41648070135257037811233f0f399f8872015d573719718824005e19f70cb9eeeb114e19ab483c4a006529a64c0a40816473ff9ffd)]
private def tCsB_10 : List (ℕ × ℕ) := [(128, 0x57cdffd23347ba530cd4f9d848c50cd97f6e9fc406bdfb597f687e507dbcb47c7cd4a3c061a72bd861b8ebb31965b6787132c3ac42ad83141419c60860dcc79a3d7b83a80cca23640ed84c2f54145ff1346cc61236c5cf8725b0a93667a45930573529dd1c533db513cc6d185a554da931ed7a942c39d0fe5a99afef0ed5b25a), (32, 0x2295140e6d0e32836bf133994b648c5815f6158e4d66f29526f3e73d6754f37b)]
private def tCsF_10 : List (ℕ × ℕ) := [(128, 0x1cb87e1b6e0f278b607d5e207752928566ff475a4729b9fd356786765beda97d34ddf35e0f75b3fd373add3e1634ab2a57822c8e614031882a28cff779db1c054675d1675605a1256b70851b08c195c9285920535eeb3f3a45105bf227fcaad86b68a2d61be6875f07b9c66707d25fac2eb71066524888c73d42179e0869c4fe), (32, 0x6ffa856214c28d8b0f1c7a7078096b7952e7e15d05c0f9d816c6e77a2fb80b80)]
theorem tOpen_10 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨10, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨10, by decide⟩) = (tRV_10).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨10, by decide⟩
  rw [tOpeningsAt_10] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨10, by decide⟩)
    tAffine tFold0 tFold1
    (2090900972 : M) (1437967443 : M) (1958591748 : M) (1200148647 : M)
    (920924413 : M) (1014588885 : M) (1059320921 : M) (1940141522 : M) (278568577 : M) (627591187 : M)
    tCsA_10 tCsB_10 tCsF_10 tOpenS1_10 tOpenS2_10 tOpenSF_10 tRV_10
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_10, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsB_10, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsF_10, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_10.1 (by decide) (by decide)
    tGeom_10.2.1 tGeom_10.2.2.1 tGeom_10.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def tRV_11 : G10 := (⟨(⟨678222688, 1284906131, 1652830752, 348736814, 1731305408⟩ : F5), (⟨1738485125, 1278615862, 2018791081, 1462670830, 1097171266⟩ : F5)⟩ : G10)
private def tCsA_11 : List (ℕ × ℕ) := [(128, 0x14d79c7828d4830b652b16ab72feab057801e48a4e567b9c29ce37a14bad88cf5ba9c132616f8a2620d5d0792c90d48e45ef600508dde71347c0b7340a4a5e58592f84ab2343543d3dc3a4824bb61438531f710a76b79e4b3737abe74288481e7fa8a2e476165c2b6d73c58b634b9fd94d3ea6ee595312ce6fb4da3f26f5f75a), (128, 0x6b80a2f32c1270cc7c80d06b4d21c7f837bdb75c34a51fdc0f1c83de369291f51f1d8f5c7e7cd1e445db30c202d19b2d2c0beeae06d872976cd3a7661870368e000e12c75352740510b767f152a4a5b0650a24c10150c3854feabcf66db5c00c4779da4c50b54eb040768d577012a7be03b537172128079856c97d2b4a71e318), (128, 0x5d5eefd0629fa8b02c5fd32b45054bdc4bb7a410295730e94d7b3c95712835fa24e98ab025331711490492dd3895f0670667e5d514a03a104e8b433a7369edaa5aad282844cb5d6d28c431076cb4515a5c4b1d9908670ea6466029e921d335d461cb7c662d896b682c62df1759c6627827ec6e895455112a099db80e4d2b829b), (128, 0x25120c6d6b0c47ae171d5bd62d4c499e3e9880b26942209347fbd2cc71d56eda1fbe6a8a381057e0471158fe58f79f3a39a900c718b4b39755ce1c06020aaba26bef55d03089ab19718f39731d1263a031737d334f9c3e871579b533497781ac4fe9a5c27a9522994e45be2b16beecb50b639abe4a95076f057abfe532b76a04)]
private def tCsB_11 : List (ℕ × ℕ) := [(128, 0x68ff691a2206380157a3ed91227e26146adbb9e47c017d306a2b7554501127197d2689313f874ec62d6e116c26542bc90f3fa60e5d8396cf30cae9304f8bbffe4a80013f71754b1760b822141469f162407cef452ce7e76a2c93c47c2bc1e5d502f2eaa251a11a577505c43755609f75419fd56c480a5445557648a950db5f81), (32, 0x723b6f9874bf015443db117e4389c7b32e92bc6f44e7714420807aa427d5520a)]
private def tCsF_11 : List (ℕ × ℕ) := [(128, 0x2ebe478e524c570577a76d6a6c2b35e519aab78f398571cd167230d76857b04662bf3c1819d9b8361dd8e30276628d612e6daceb2bf9b9fb253d7a20673a70926d4091eb219659a45381ccb95a9771ed7b179af42e96e9dd78b93fb5323560da374dc41a0f2a8e1d0f64ee5756c056f0162f474d53f092d04a1dcbc8319cd7ed), (32, 0x384b9a3d5388136a4758d9053372c5792bc6be49613f1bf0024cde2a26445765)]
theorem tOpen_11 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨11, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨11, by decide⟩) = (tRV_11).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨11, by decide⟩
  rw [tOpeningsAt_11] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨11, by decide⟩)
    tAffine tFold0 tFold1
    (42536365 : M) (1414960428 : M) (591202789 : M) (2035276041 : M)
    (803456042 : M) (1533319809 : M) (1835950202 : M) (2060634526 : M) (213085590 : M) (411585702 : M)
    tCsA_11 tCsB_11 tCsF_11 tOpenS1_11 tOpenS2_11 tOpenSF_11 tRV_11
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_11, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsB_11, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsF_11, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_11.1 (by decide) (by decide)
    tGeom_11.2.1 tGeom_11.2.2.1 tGeom_11.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def tRV_12 : G10 := (⟨(⟨583505632, 1145140962, 108564339, 107510305, 315796056⟩ : F5), (⟨1231436966, 1110084474, 901232659, 2111591434, 742641516⟩ : F5)⟩ : G10)
private def tCsA_12 : List (ℕ × ℕ) := [(128, 0x5999c1717e611b3c7c1a4ac917d2ed2b0976abae7832f7bf23599c4415af8da13610906755fbe0277cde131e3ef4f422481ef49e0c1a0a1c320553c00308895902a697ea6dde915a2aba44c82362dcc16fbf1d7a161d46330903c9d779cfdd6377b4c8f76fb137204da3226e322203ad035169845f5de26c76a6790c2a34c6e3), (128, 0xad55c1c44a9836d3d6f3d0018afa5632f496bc0185aebfa3fdb06bd5bb17bf9636a079253a1549072e769c43dcfdd5624cea5620eb83ecc63f8719b59cbaab340dd3c2159463336701eae84640cf29441ccc90a1f72521752de394d028d057712bf43c55ec7472176b0fc7407ce2e6c33603a5f10bc6fc607b50250315ab866), (128, 0x529205872befac2e6620052f0e3b333f733bc5b44adaddf3425e46b400185f2258f3e6c06c7d2d1e49d725903ae72b21191b2c46308b9b470033b613151b23f43f14145a631ea9a1544799e50b93a78f0f4e875141c1410140eb4d8003d6e76e4afceed83ba0d66d4f0429f322fb42b238d6659b28576002442d83986d8a41f3), (128, 0x7fed9053043f2a5152df414b4dfa83011ceda4e36571df1a57906e07034db0d90a9f2c1916b737d93b9a3e1d7e2cee6a49bfb70a2dcecb52236c62a926d40f8d0cb82cdb1e2cb15522a9cba375935dc84cfb73bf468deee05e6d7de2606df1a274b8ffbb52bcecd1693d370a404c7ba82b31c35073e80db76ff1dacf49507c5f)]
private def tCsB_12 : List (ℕ × ℕ) := [(128, 0x14633629480f37f42c1075f151a966fb40ae71744129f6814bdcc1ae32b1f6e518513f36203b70e0013a45bd7fb20c6e3d468a2f22c91c4970bb51a928333be467dd702f44ae844267958baf36127cc75c676ebf2d1920421aecbaa06e1262f8317422653093bb1c74b2528829194a7d4b711a114a33ce690df9e76b17ae7cc5), (32, 0x2bfa24912f3f7ace5c6e974b2d674d5172d3a21d72893f5066a1ce9d29af8e50)]
private def tCsF_12 : List (ℕ × ℕ) := [(128, 0x27e99947370d94543d06e0070345e1890ee986186aa5c0025da9f9e95df6ea5b5ac8f75e771b96511eb0dd552921d963653c9e0758ff86db18c9d19236deba2912b8f8bc5e1bd1e402a5e4055b62ab7a7705058f27348b722352959202fdf0a0542be8fb07840e847dab70743d6829e6464a5f0c0624c9fc66424ce90f979bd5), (32, 0x5d9f26d4450b9bf5521d4bab602fc9ce5976fd4d7a624246582ce2cd76e869b6)]
theorem tOpen_12 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨12, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨12, by decide⟩) = (tRV_12).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨12, by decide⟩
  rw [tOpeningsAt_12] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨12, by decide⟩)
    tAffine tFold0 tFold1
    (1262916637 : M) (668208538 : M) (1238948925 : M) (1251827198 : M)
    (282431728 : M) (2141507466 : M) (122376993 : M) (1976626056 : M) (1966072411 : M) (1771165496 : M)
    tCsA_12 tCsB_12 tCsF_12 tOpenS1_12 tOpenS2_12 tOpenSF_12 tRV_12
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_12, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsB_12, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsF_12, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_12.1 (by decide) (by decide)
    tGeom_12.2.1 tGeom_12.2.2.1 tGeom_12.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def tRV_13 : G10 := (⟨(⟨1866122075, 937401840, 1226569260, 1118827362, 171812362⟩ : F5), (⟨504763903, 390860687, 440410662, 134108910, 2121335557⟩ : F5)⟩ : G10)
private def tCsA_13 : List (ℕ × ℕ) := [(128, 0x212757fe2b5dd662189304b64f902ca319d7712e40d02eb60b8789de4b12f7901efdf7e60cd999c41d07827a7c056d8256041fa20778d9230e3c78fa608f102934474199241d742f4b8ca8334152999131d9c6d069be16bb2f9b04fc41937f2d639f514b5fc1016c677566ae7e6bdc554d1da24f3b7e00183b2976d474b25feb), (128, 0x5ff55cd37e4009ba24c8ede514bc1969396c728755f964de6ff03a933d52a716484e17495de6738863764c40371c8792058fb18566aa77e6273b4df44fcbb7b053d184af6ff602e26972662c33a4cf164d0993a97075261b760bce5a5a0e78236b5d7e736c9f9d971c1ea74a69a29d611fe3ce254699bc895f940b856061a667), (128, 0x63db65f22743908e5afd4ede1716b33d6857ba806bc3dd6c2e2063d126c224805924a77b2078dc832c5dfc9c55f83b4a74b3904724de34f957ab67a0514d477a087567e1672afc7e4f1bf3200b0a9c763a53002a01c21ad9163303205e4c198947c288320d3cddc62e1948724add5855291b30911fa928490b87f87a121fc913), (128, 0x66bdd6747c089e737bf07e9c509af49c586840dd77438acd2720aa7b7a71557c019916f14c731ee074a1488b09e0bbda55bfd2f65f30bd9464e77926624be15f076cb92d23f014674bb755d754442cbd3763920f7920c1b9217328f379ad7b74552fb9672ad11dd463d39a2e7ba40e85242673b17347b096184c58820f97868e)]
private def tCsB_13 : List (ℕ × ℕ) := [(128, 0x3978b6461bdb3d914ebd03ee6e8117820d6a8054218f1d8303ebbf0100bbdb0a40dc44086e42e8d4461e4bc43e1a124f533a55275bb23ba2047817b244363f932effe5ab6b84de3748864ce71cc567fe2b4d37ef2d35c15072d75d2b0c9614d9737574c6740d94f605c35deb321b371c4ece30a715c8b4d10f7cee2b3083cf7b), (32, 0x55698fe8667a7d6b05f6e9744f86efc628d266f131a51c8966cc127d2ea8c0b7)]
private def tCsF_13 : List (ℕ × ℕ) := [(128, 0x651406f044c6b89e4da2136f06ba06ba09b9643575c98526434d9194638b9b093bc356304777cf15212094b635cdd7775cf0a813577bee723cb441f92221a7d209cfedba5ee70ec53ca9271f710c803e62601c4431b4d46116c9f74b640fefd744830a42561b5210795efd98239b20eb00068ca86cfaf5b354cf280e49acb4ec), (32, 0x4e265e5f0411db80044d81f46808526669669bd5568bc80565ea888551fd299c)]
theorem tOpen_13 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨13, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨13, by decide⟩) = (tRV_13).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨13, by decide⟩
  rw [tOpeningsAt_13] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨13, by decide⟩)
    tAffine tFold0 tFold1
    (848997674 : M) (1544438964 : M) (454415561 : M) (1878670185 : M)
    (1055093797 : M) (257341996 : M) (1919611925 : M) (1467825558 : M) (592274275 : M) (1065015493 : M)
    tCsA_13 tCsB_13 tCsF_13 tOpenS1_13 tOpenS2_13 tOpenSF_13 tRV_13
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_13, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsB_13, chunksBytes, D1Inst.T.Sized.size])
    (by simp [tCsF_13, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_13.1 (by decide) (by decide)
    tGeom_13.2.1 tGeom_13.2.2.1 tGeom_13.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

#print axioms tOpen_7
#print axioms tOpen_13
end V2Model.D1Replay
