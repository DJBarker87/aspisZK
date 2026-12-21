import d1replay.WGeom
import d1replay.DecodeCore

/-!
# W per-query opening proofs `left = 0` and `rightValue = rv` (queries 14..20)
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

def wRV_14 : G10 := (⟨(⟨34829463, 2109187157, 3640647, 305973039, 1403500370⟩ : F5), (⟨305497547, 1867255517, 925452194, 2030401385, 969438968⟩ : F5)⟩ : G10)
private def wCsA_14 : List (ℕ × ℕ) := [(128, 0x35c2f5467fc6415811b54fac075ccbbc688c8e03225571da1706d3557479e291710db6321952eb756b161bca1b25cc130f088f881a252211175c63121c92783b4a42b57c4d6b54016021be15054d9e3f1a2b0ca265c366620e0991d46dc8baeb7b75348348d6464c7f76760e4412db022c4cafaa5a924b306b67057b71ee6a9d), (128, 0x3c36492609e63fb03dfffcce7918a8777fb176f44f7f45c6023a9e9901ab79573ff674e319011efd46dad57a1278709434ec83657e7581857827d3c31030a3782bf2e46e25f96e71383918ee6b982db7101f756f7592f16f48f520c21e63b07f21284b224ef9a3d275d0c9e8086e46ed61f8f1a35747440e27a8bf2d122bf555), (128, 0x75743abe25b1371277c593cc7322a0b46fdc3a8e08fa49883ad66e612cd9d6367dbbbe817f0428cc376c966f223e672e3bd05575749647e632138b200a8a992c65926794657f5d5563cec62c29c000de2ed628d30ac191c22d0371c867880908325c1ad9259734dd47c2e4e54a0e7feb7e0982bb360af9a86706b31e6f096a72), (128, 0x199ff692100cc3620024682d5b7c201846dad02d2c6283001d69575d161f4b48174838c971863c9e00813b1e13ea067e22ad8181242019f451849c396567a03820f511ae5f0554d87ce5474b572cdf7b253cd1eb601d39f253ce9fca0a9eda7b2ce1d88a49723f984c74c5ab5ec437712d8127de3ec19c684ea3087170f4d339)]
private def wCsB_14 : List (ℕ × ℕ) := [(128, 0x2bcc6ec74ba7c4c21e2e71611e737cf60ec073ca3a07f26e31d3418448f486a614b228092f5a0b11567fbdd303e8d6b52722c0cd147d4535211270557cd3522b6702228d6df04af847176fd016cd0ad27d53e6b52b7f0a8d4dfc670e3146798e0d924976146bf51f3875d1743dd90f93638722a873515c6639b788446ab3f9eb), (32, 0xf88774a3e4e7f86420d9d1f7aa73d885b03b6ef66c2631816e10411479e0df0)]
private def wCsF_14 : List (ℕ × ℕ) := [(128, 0x7b6dd446039ab15036f77a97d1e4e3b49a4373a19f803966187981d3d7f8c0a2f19224469945e4933c1531f30f166f559a4fa793aea29f84c896a0837f802161e7ed2f10332e0482de677f54f7efeac755a8de12606f3126d0b6ae00997af6269be62f834ae6f891e988c546342b11a6719e8b73b1781df2e0e218833b786e2), (32, 0x23879dfb0eb2113c4ffa598d26dff2ad1d44f5bf5517b6102c7cc83b7ba24cb3)]
theorem wOpen_14 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨14, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨14, by decide⟩) = (wRV_14).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨14, by decide⟩
  rw [wOpeningsAt_14] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨14, by decide⟩)
    wAffine wFold0 wFold1
    (1382198104 : M) (819550910 : M) (334696728 : M) (1898480704 : M)
    (452853121 : M) (299185232 : M) (191284214 : M) (746863147 : M) (900709212 : M) (589856383 : M)
    wCsA_14 wCsB_14 wCsF_14 wOpenS1_14 wOpenS2_14 wOpenSF_14 wRV_14
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_14, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsB_14, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsF_14, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_14.1 (by decide) (by decide)
    wGeom_14.2.1 wGeom_14.2.2.1 wGeom_14.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def wRV_15 : G10 := (⟨(⟨185607711, 2115295797, 1445070428, 1587254563, 79538633⟩ : F5), (⟨1849700452, 1842610757, 410799196, 740855602, 2046913096⟩ : F5)⟩ : G10)
private def wCsA_15 : List (ℕ × ℕ) := [(128, 0x5f58bd7b6f5a32470b16c81a747e818b5bdea7b969e4f8dd6f9f397b390bf3b85bfb50b00c39b17e1114d2903b30404a64d0066f591c91f85752aa0c3eb7259053d1f7406696873f615c4b9b00a6a4092134d66f1989930d5a9067332165b3d30161df954e481862165a3abc6164a90d22c4ee8458b12c421819e37962db79c1), (128, 0x3a136ec664e1ba454957b15566c0d5f150972a244ef76b9a468c69b91d9a8d495296c3dd12cb340516845d3815fde6a65e68ccdc048d7ad5497203df3353b766205b5afa204af2657bbbea0e2ab6f8e33814fb77387790dc2605adfc0214ba19677be3f07314c5271615ea944537759d1a1f6b5f0f2601692b8e115f6e44216b), (128, 0x72c0a3620208a25777a1980609a2cd396a8d90d16c0179645c96b67777d845ea79513e1115d1b07f2fd2d5667d4e09950161176424eef8e35251460f6a2794b26fb00d7438ca33ce0c9ac5c06a915f637669d0544ee457573a9daba400376942476bfe277189652c343567d12bf9310c77a7162e0306abc73281320932d12a91), (128, 0xcc378465103859b736cefce5fd7cbe82073b9fb7a3458764cc5e50f43c286302b6710644a9364306783185d327487ea7c3b471b31d64dc5641f3f592e33bf9a1600bb1b5cd7ddbf161e518673571f6229541ce9022fcc0a0e2968ac7b0ef6ec3b2ebb234f6d71e72462a4e92d7ca22823a495225f8c62c2522888342ad2ee29)]
private def wCsB_15 : List (ℕ × ℕ) := [(128, 0x3c21d76a022ed0010e29b5fb6f7cb2c427a132f14bbd70f259a5f0bd2570bee26e7d3a111a555e091a91c33a316201984b17b4176c74cefd5aaea5486e7d58d974e4bf802227999a21f72050636aed242aacb23f420bba5c31398aa76c91c1997662f5273fa35b02238a57872ab5b2ba65418f377664703c4574b0ec60ffd845), (32, 0xd6a7089337e41321bde4fef7c2a2df0728b607e344033ae4974eb8007e68b13)]
private def wCsF_15 : List (ℕ × ℕ) := [(128, 0x21dc67b306d53ff63e5f72c8143ef4740c34cd4c5d73434518a048da78793b94273ff78f20ec340a403bfb6846a26fd46739081e461f31f747274e6657c517161abfb4380e6d184d2595f6e37281d93b0cf350ec609881cb67fb1a173791c24b7cd714c83717bff749a8dde27835552d335ad4365b87df107f80f1cc4407caac), (32, 0x3021b329283cf67f5a461b8101262e3b0df000e805ac9cef3ad1f50c09b54039)]
theorem wOpen_15 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨15, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨15, by decide⟩) = (wRV_15).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨15, by decide⟩
  rw [wOpeningsAt_15] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨15, by decide⟩)
    wAffine wFold0 wFold1
    (1187161650 : M) (1463403639 : M) (534623243 : M) (2144742846 : M)
    (908561148 : M) (496361238 : M) (374088471 : M) (1520135404 : M) (1172549854 : M) (623688626 : M)
    wCsA_15 wCsB_15 wCsF_15 wOpenS1_15 wOpenS2_15 wOpenSF_15 wRV_15
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_15, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsB_15, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsF_15, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_15.1 (by decide) (by decide)
    wGeom_15.2.1 wGeom_15.2.2.1 wGeom_15.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def wRV_16 : G10 := (⟨(⟨1307430345, 1457637613, 1038002827, 1927243410, 1913321034⟩ : F5), (⟨1792523824, 610127099, 252159045, 1738901871, 911324373⟩ : F5)⟩ : G10)
private def wCsA_16 : List (ℕ × ℕ) := [(128, 0x3f50dde833aa59b5228751be102c3188445335642e110b060f50cbd42a78a54359568aa168ff356c165a7c4d585e942a579cf7d26de278d4186887711872c3ee42335ba81fe0ea88750091c441c5833b6281f6383bf913391db48145390fb5ca5946e37c68ba66eb4d728374123f909970996e6d2031199903467c331982389b), (128, 0x29b0248849f82e216d1d0b1d220191d30e2a876a44e477d26c7e941033f41a15554b1ac30707f97e728c5f9e51d5b3a51df972e053ea709110515292174c9aeb78aecd8945b6da2b5b0972a10706610748ed574f0d420fd70ed4f659043d08c97e2a615a6c139289038806761b399b28153b94550fbdf5570dfe5f1908c4d841), (128, 0xe66f4ce2b5fa1e9373c333e0050fbf06c07433641b12e610c80c6567af4fa6c3367821a467696ca704ff94e28946bbf4a079ccd4c8ef84f4c842337754bd0d74798f2df5445797c73e4a9946e7ddf0143a3107c038fe3e469c791c143f240ad22bfe6252d9274c71029a6850a8a6a76609b2fb86a6dbb957a9c22974fbe107b), (128, 0x56d48be41dc0783f164831d31bde5b8b72c50cda6348fb84034b442e2773d20359b257f47803016e35bd7fca631d21b92802d1a4013b6ec5407d645119f647b0356d3da6224228a6781733f2538e371f2093c3141b43088f12be804c65b9085705d4996a5a37014e2988b5cf66e0c98a10392fce481229b9617c492122cbd45c)]
private def wCsB_16 : List (ℕ × ℕ) := [(128, 0x2be61533d5c349400f2af2a1887a2de617f0bc4686bcdfd3b554ee72d8a234a043495ca7c61ecbd5e433b4854d29fa6024804f9233921da03f8572669b508cb7bc0cc441032c99450cd5bbc0fba99814293b2ae2a035e2e6704c0a032023b7e68165b375d1424e73a9cb8616647b16972484fbb170c41e15755e8e0619dcf83), (32, 0x5c6e1cfd30ef273028d6678c1fd4378b259ad6ef42710d0f180888b738e3305e)]
private def wCsF_16 : List (ℕ × ℕ) := [(128, 0x3e2677f63b58b90310cad56a0b912370523f46197cc4ec8210cbcc2242fba42775eb8ad51e3e24a95fa4b32220285d0b38b1eea5669236fe3d6a2e386aeccf1610a640ae062b5d26420a8ede6ba2fb6a7a9673ba72ed541a4461ace7584f2c6205b7e4e705558bfc02a135a55ab8b4f245bc1c37569a6b34275a83ee44bfc71d), (32, 0x6e9355b776cc4a7a492e40ec43f32575230101b42095c90340962d796d40577f)]
theorem wOpen_16 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨16, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨16, by decide⟩) = (wRV_16).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨16, by decide⟩
  rw [wOpeningsAt_16] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨16, by decide⟩)
    wAffine wFold0 wFold1
    (1840742526 : M) (1231969925 : M) (353695929 : M) (1508549468 : M)
    (1118070822 : M) (154308331 : M) (729974892 : M) (1967591592 : M) (1399337941 : M) (847205628 : M)
    wCsA_16 wCsB_16 wCsF_16 wOpenS1_16 wOpenS2_16 wOpenSF_16 wRV_16
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_16, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsB_16, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsF_16, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_16.1 (by decide) (by decide)
    wGeom_16.2.1 wGeom_16.2.2.1 wGeom_16.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def wRV_17 : G10 := (⟨(⟨229223542, 1222148496, 1471181339, 107683513, 1431454523⟩ : F5), (⟨1397857853, 84916816, 492655078, 114397383, 959883719⟩ : F5)⟩ : G10)
private def wCsA_17 : List (ℕ × ℕ) := [(128, 0x669e948e6a2897b64035b80d4bfed2d24d4b37733be61b5a645d63fa21041e277d08298b45986f0f479e7e2563fe5663523841315662fe2e0693a97d72740806303d33644a22e9ef71ebf96d38b29e18470d684a681c27953a098425606ab0e35efbc75666befb5121960ef35bd6b05f53f1871e6b8793dc5dbfbd5e6a7ebf92), (128, 0x411d15176e5743c25ba8452617bb2211cbc6ec015aa668a568418ed47d1b6f00ade6e531d36d1a323e85dc76d02b039501d0d20527932b33fe6e8735ace38007bd3f38565a5745c2b3ef5e73c32a04d34fc66862cb7b22b55d4e5cc38f2f073518056e1523a31f7436d82f9645888715bf3d4b6635cc6f123c975c21bf868ee), (128, 0x75f779ec491d5fb321ae2cff4fbb35303d4277d6774963f105855b0b7137c84948c40d997e238f0042d2c1d81c4d1e75343794dd3b4b9bd754493258038f05691dc59fa82ba346fc0feaa8991f0c333d53a9c3155436c2755944171a6f940be562145d67416d1c7b2eea8fee27351db86bdcbe6c2201d4033907483f256b69a2), (128, 0x55bfb8d90b4c1eb75b4746ac2894bcec31c83a57406e85396d20174f3e5f7bbc2b29ecd32a9b28ca7b116aca43949b066a4020157587ac6d3762626d38469e140bb2b1fe35ec31f615e84f8242a982bc3b94808d027a6b542e27b425051887de2183e26d7cc18adf6c277e162c5721fe43f9314a2608c0dc382a5e96645a2eb0)]
private def wCsB_17 : List (ℕ × ℕ) := [(128, 0x140feedb79834337498477f540605e55008731774982131069cc14b041dd61b543044ed51a7170d62702b84e4a5cb54d40d323863d9dc8736c7f6a9438f97b136966d2285ebffb661fd2f8977114cc6b7c61cf2104e2fb2a5f9263f92fef6ba37f51824226f61d5b249bdffd5b8d281826b32cd34085d0a3192f41c76d69c414), (32, 0x3b04015c189c813a209f4b154729983b4f2f175012f2e3112eaf98750f020116)]
private def wCsF_17 : List (ℕ × ℕ) := [(128, 0xedf6fc64e3371d5474eace44bb7d42e2e81cb1a68dd4ea91b1af4ed688d08f339dcd01846f5336240648d4170cebf382ecbbed54265e6501d663f67178032007c38af8254782bb54abceed65a46049b5a31af6d726c953505ad6608240367052a62e78d18573c1c2f6ac0c540dd477e3d07ef52775e605917d94e1601c73933), (32, 0x192d763946acc35e572938c835edc31b57c5f9c54185fbc059e710572d9ab420)]
theorem wOpen_17 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨17, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨17, by decide⟩) = (wRV_17).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨17, by decide⟩
  rw [wOpeningsAt_17] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨17, by decide⟩)
    wAffine wFold0 wFold1
    (155625161 : M) (704840232 : M) (2018100475 : M) (1689509130 : M)
    (176341128 : M) (478408732 : M) (2006087625 : M) (1072719224 : M) (1006041909 : M) (163585281 : M)
    wCsA_17 wCsB_17 wCsF_17 wOpenS1_17 wOpenS2_17 wOpenSF_17 wRV_17
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_17, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsB_17, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsF_17, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_17.1 (by decide) (by decide)
    wGeom_17.2.1 wGeom_17.2.2.1 wGeom_17.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def wRV_18 : G10 := (⟨(⟨2012173796, 1773120019, 688815192, 42881734, 1166320938⟩ : F5), (⟨93571038, 1537303027, 868534747, 1502769628, 612172345⟩ : F5)⟩ : G10)
private def wCsA_18 : List (ℕ × ℕ) := [(128, 0x8b2a76f65b8f0b500865b2e18af36eb62465672386c2dbf16143a297ce2cc44423d19131bffd85838ecf1dc65c0049673ae97555b3f808073e7233d135f5dac5e0cbbac2b4af93d678c55fe32dfcc116edbde3b7485341776780cab5570080a3a41a20b435d5aeb4a8b5b7815703feb31ad4ee4489cc4a64735af3d03e7bd88), (128, 0x236b3d7d72b8e870177fcf682ae021ac1fbebf944448b1d66d9a429d3bc6c31a6796fb8e345b8e1d729373400cbb769854f27eb861101a8f2c0019692d0d50397fe9cc7250e7df366caeca7b2b62d7846f582faf143a0020204f2cb455740eb4405277a70b0a2e787ea1dc2b37881fda479ab28f4e55693736739594728b75f5), (128, 0x571f5c11626cd0e35680228503d163922315cb7417d092424ec2dd4c34cbb0520a2c8d992a8100da1a5f4ad342eb5f004ace422c4b76674b01ab10014d2e377d7078de9221712f7930be3a8d225327c54e755dbf3660856a73d4befd2d6022275b2c007b7555dbef635013c725cb9e5748bdf0c110c240e56c8169ab77d23ed3), (128, 0x6df34d0036881e2d7e07899874f0eb68638de27e6f0305c95cd8173542033b55401ba4737d8be09753ba54d661917e0b41c91d823424ba531e1ebb692eb365653a74444b3fee1cc331131c45665c3b2355c72e61477902f55a8c6e1d23a18f7a5cf154e527c16ddd2bb647297ebec76a12b088ec7492a4e865f1f8d122ad93bd)]
private def wCsB_18 : List (ℕ × ℕ) := [(128, 0x403b9b9973a300dd01a6c8cb31a5f5760a2a76da6050cf173ed5bfec4586cf9c04fa265e38ff06243486db9c0ae8a9ee2535d27f6980bbcc2d6443b7214b4e4b49020e3663dca82a4405a2af5074f53b3b7315422c5388f8625f91ab6945ecf61944c3c01c3ae904028b61da3e02f2e063aeba436eb7a192559d7d9a62863b48), (32, 0x59c6a9fd686b2e49632cb2b128f570da004ffeaa72d9778a7c8f975165292e3e)]
private def wCsF_18 : List (ℕ × ℕ) := [(128, 0x74fddb797c92c76576a4cf2a5dbe7ed43903a49b1ef8817b5ff23d7807c8dd84400c8ffc4e713392190acfc7372e44314ec5117b557d9fa62480eb9324ec977c0c9415372b1ef65a2da70b3936c7305e32a7dfa25469f6f626f83f8639ef696d591f6ff8357979033012dcbc401ce1cb5a5ab1c61428e197216ac6b50c577dce), (32, 0x4461547b2df15c7964a8acde4c27beee66134e2277e7d17e3d5e8a6820a6637a)]
theorem wOpen_18 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨18, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨18, by decide⟩) = (wRV_18).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨18, by decide⟩
  rw [wOpeningsAt_18] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨18, by decide⟩)
    wAffine wFold0 wFold1
    (1430833269 : M) (150756679 : M) (1909308832 : M) (602973032 : M)
    (1303013673 : M) (1825328593 : M) (1569530859 : M) (2136797452 : M) (1881533372 : M) (1256937904 : M)
    wCsA_18 wCsB_18 wCsF_18 wOpenS1_18 wOpenS2_18 wOpenSF_18 wRV_18
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_18, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsB_18, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsF_18, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_18.1 (by decide) (by decide)
    wGeom_18.2.1 wGeom_18.2.2.1 wGeom_18.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def wRV_19 : G10 := (⟨(⟨885101028, 1963934943, 1109730379, 1988012082, 1901300944⟩ : F5), (⟨805567947, 2002756154, 375031652, 314248945, 1779509876⟩ : F5)⟩ : G10)
private def wCsA_19 : List (ℕ × ℕ) := [(128, 0x79a827fa2d5ad07065e6a2a16ddf1bec0069dd9240c8003a1e919b7f33d5b7602734c920709ceaad3d7b3e836c30a4a040c582f14aca61a1533338a83ae4407c2df7057d1dafa3cd4c264f713aa19e6c33cc6d2d2b96186d39310b365cb15fb766859a9c380f56e557e11285455615f52e4c49705f8e1ef33694773138c3e737), (128, 0x3e842f0239480073677a07432be624af4cd8cda358e478cb69cbc8d238b455bf0235ffd61e5d0b1d3f9cf50c4694d0766c73c223479744b47f05e0b65e32d44f2de58b5833ecb1602d2db16515f9ae57022065ff7a706a0c6f7e01406a1f1dbd041f1b012239a4ed654c7b851b0fdb993152a6fd74b050d31004c9c2197a289f), (128, 0x590e4202046509fc550d156423a2b1451b769bf663dcff8627e86a2e0b0d2c406e308fd872af90a5659bfad462e0f3e637b8655e46dafc8406e0d60f3c0a808e208f658a6f73ad62373d8eef7509e5504d75e45e1e56a46464f93eec6a845f0e0acf57d221654c314ae5bfdc395951f26e3929c1029692ca103f04f61043637f), (128, 0x4ff3e8e66e7eec30709f02a0eaeccde1d7346e934c2dca368200e663bdc697a4f1635bb7936149e687baef569827d3d57f5ca184db16a463eeac2806273205777d19b39757d842c7f6cfb4a27e537fd0dffe40755fe200350633ac841da020f679445c736a0d70875451f1d5edcd6d865f995f47db580743581e55a472dd185)]
private def wCsB_19 : List (ℕ × ℕ) := [(128, 0x4d0cce872aa6f57b707383f47c12dd843421bc46578432290025ab76294f499b098ccf6557a0931f2680f6450b39503c4da2b78c6378d3892d4f29407a8560cb19c85a1e40136cdb4d9f1c7379e826e5489348f85f455e5d76b6afdb715cef1d29294d507dce49ae2538a7410da1b35954e689040685aa7f7d840f1e5b5aa585), (32, 0x77f12ce556a83031590b20e7647c4aab24ccffab21675e855fdd38974628e80a)]
private def wCsF_19 : List (ℕ × ℕ) := [(128, 0x5eac709f6de4e1a367e6ed8903d86194265f4aba12ec277a257cb0f75a32f9324310985722324c191e83eb8d338a4e9e5ed3f74c55ddab600c565eb144856d351da235506b9cdaae0dd9380a2f0e00ae7f7b2db01cf6b8291ef91f42432ef5b17bf2c5ae25fc1f576ea6423121ef1f7b0a524d75767e2af80025760408209a8f), (32, 0x5b1e73ea0b261ae570a73dba28bc02464dcd629523e1b7262df04fff296e9f9f)]
theorem wOpen_19 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨19, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨19, by decide⟩) = (wRV_19).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨19, by decide⟩
  rw [wOpeningsAt_19] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨19, by decide⟩)
    wAffine wFold0 wFold1
    (737144085 : M) (931760273 : M) (1558168364 : M) (1064486112 : M)
    (1639219998 : M) (877285000 : M) (1473812893 : M) (1066602662 : M) (1673805271 : M) (1694881948 : M)
    wCsA_19 wCsB_19 wCsF_19 wOpenS1_19 wOpenS2_19 wOpenSF_19 wRV_19
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_19, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsB_19, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsF_19, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_19.1 (by decide) (by decide)
    wGeom_19.2.1 wGeom_19.2.2.1 wGeom_19.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def wRV_20 : G10 := (⟨(⟨1660930989, 1052024417, 946072271, 130339115, 1858045428⟩ : F5), (⟨506512977, 52412867, 470230116, 1519322982, 1912469648⟩ : F5)⟩ : G10)
private def wCsA_20 : List (ℕ × ℕ) := [(128, 0x5b16b65d2e5505b1701966fa19c761dc0e606313524162246151ebbd743f75082b8b0bf62240def66f54d8730d4b97512c30296352c0d1df6904a3d0779d2bb23cc2342945bee0f100c522ce7d456a4f04fe28cc48b619953a8743ef669390d800f39d1b4e215df977524eb53ec03ff56c28862851742e243d62bdcb48604002), (128, 0x36a93fc66f89831a065d27300bbaa24a143d1ebe214fc722567f78ea21b0685f6f494abb709980af5a966de301cc88297ef2b172711d0e317b4dc2d21d747e5e0b085eea4548b1c86600dc8655b85753753ba0375c6dcf58420dfcd439faf3af2de6cd6b0a7e734365de61613c75bef9233f17a64f5740df74e9ade236fb09fe), (128, 0x9a98ef91e5f630529897de8087b97a11596dcd163cc06310b798807520a429d33fe97513d89834a33ca2f6b46aefc3d28831a0a2e8485af0ec8d181354c349b795886f8723c7d1c592463b2479fe64853c1588f2d3f18815d16bb037c92a7fe7bde049f13d0864f3ce0514e78d91e7e12bb93156a3a76a82e8d21ff15d9e9f5), (128, 0x73bb1b0806ab964b6cde35cc7277962514cdc7ac7571ce75534aab0e55e2a473265502b32bfbe24a3d57b49362379433532688e66b1dee1d6aa16ac73f8e2fd8635a9a0218cc70da35d1d7ca79774db8479a44bb5fedd67a7d97433c4d4eae866f3b69f04c6df2435388ba6d6b56779b70b6ded146c0888d396f1ba62ba739bc)]
private def wCsB_20 : List (ℕ × ℕ) := [(128, 0x1851d85c2a1f02941af511a97ebfee8d0e3fa8c8518fcff13fca3e163db5f0ee6f2dcd1d4a971be2529f665a3b4a429e6e05d85f47cd6c5c5ef6ac3c1273df362e311d1900a0a55e5c77cb994ac71ce402a160295a4152bf3a405c3903f6cf334733772f703611334dec863f530577fd677d603c2fa77a775fed3e72302b783d), (32, 0x490b726b5d3fb4665cc73b0928c0b4c73d001a915ea1d7c87709bba44d40eb12)]
private def wCsF_20 : List (ℕ × ℕ) := [(128, 0x30b1eb54636f9d0408d606a8252e82e0083f664d285d456e68b979d35cc131e71151b06a28139267399e395e14c1336812036f0d3593ec7e1aa03dec329ccf325f493e9f186430e0458a85c8640259405b8ba4427e885d1b3de307832a67641c23611fec07a2373032af0cb5522cba6705b3712b509060877b36056214245d6d), (32, 0x58472a6f77e42c503576e16a693b9e8154b813e1150df1772d3105a570a41bc4)]
theorem wOpen_20 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨20, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨20, by decide⟩) = (wRV_20).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨20, by decide⟩
  rw [wOpeningsAt_20] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨20, by decide⟩)
    wAffine wFold0 wFold1
    (1419464772 : M) (908213426 : M) (1463925269 : M) (716532934 : M)
    (958509124 : M) (1060883721 : M) (415971284 : M) (546151421 : M) (732332850 : M) (587677233 : M)
    wCsA_20 wCsB_20 wCsF_20 wOpenS1_20 wOpenS2_20 wOpenSF_20 wRV_20
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_20, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsB_20, chunksBytes, D1Inst.T.Sized.size])
    (by simp [wCsF_20, chunksBytes, D1Inst.T.Sized.size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_20.1 (by decide) (by decide)
    wGeom_20.2.1 wGeom_20.2.2.1 wGeom_20.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

#print axioms wOpen_14
#print axioms wOpen_20
end V2Model.D1Replay
