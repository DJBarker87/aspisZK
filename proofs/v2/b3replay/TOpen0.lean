import b3replay.TGeom
import b3replay.DecodeCore

/-!
# T per-query opening proofs `left = 0` and `rightValue = rv` (queries 0..6)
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

def tRV_0 : G10 := (⟨(⟨1486580171, 1268066345, 480135748, 1812377214, 864464311⟩ : F5), (⟨823666206, 1144611200, 1289210938, 894458030, 313550166⟩ : F5)⟩ : G10)
private def tCsA_0 : List (ℕ × ℕ) := [(128, 0x4148fbbf1659cc2536ebe35c60d5fb240c1dfabb1126b72b53ae44977f3ddfb86a4d0eae48792bb977f2be232579cfd14815239e3b6c9fbd48d103fd163b623b25fd89fd2257c028588e1622524fe0380b13b22744b0d84936859d617041d18163f39e3578df76db7ef0700a720583ff1b35c08763a44fc32849702f38c8809a), (128, 0x775454be780d784e078e5f3f43f6f0281968881a178ec34f3f8834615da8cec25119d69059621f153d069c7119788f9f463170db17e816080cc7cdf37cc74719719b034103dd8f727e2828d461099499305d1416588f17db58e4c39a0660c402197d5d0d1fe135c95cbfedf44bd6acc14342a9f8105dccbe2de9277330a69d5b), (128, 0x278f79a3678013472068472025ad6dd647e4f5b859e4f9090c24c1fb5aceefbc7f73fff2352708c54a5d602b6492b6cd1e01800e12259f0d0255b16b301b37172cd50172714c88af15f6ce611016ca9c735adccb0ee4a4f33c60c50042c3300e4a45067423efb2146d2df80b461260c06d9dcc5458a721ef6eedc9a464e6cd47), (128, 0x26fbe6b0309516d95b11d46143007b2c245a741557294c8900ebabf91717f700531807416d123d77561dc87456197518741923b27186f5fe38a0c113017ede150e30a0f3362406f712cd307b3a03f49d3a50ce1857963d674d8e44c07643eab101638eba248f81cb4c2a5b9117927886783d84fe3ee1b4756893885f318891e2)]
private def tCsB_0 : List (ℕ × ℕ) := [(128, 0x1d4083ed017f7ca52761a4a32e2616264eaf4fbc70e45d522e9fa0d0044b78c304e2455f5b22d61b6d5314512aaf25e541b9e623278e6bb465e55e9358622dd04274202d376c93bf611459bd153f337152bbfff2072151f339de89f9559d294371e1e44d3623b4f66c8827b271dbcf6d1a608d17375139c55ced862638075ca7), (32, 0x5ee035d832a4596b4449b1c04b7092d05e22843a77520ae3358202bf380c130f)]
private def tCsF_0 : List (ℕ × ℕ) := [(128, 0x22855244425a0e3233751ba9070d109b391efbeb643a5e082d28760d1f3a83630a62bfad2e5c75422cb3b77362830a6c3922738d397c79f22e57d84d403e51081d69b3186db3c7a670a1b1bb7d32913a50a826ac21cdd9177a85703f574afadc01bdd16a7ae4eac17c45b87857ee29f870321d9c61fb94564efc15292350c977), (32, 0x127b2d2665c0531b2f7a3fb912142a1e29b2d2da6861af006e9bb44b6d326eff)]
theorem tOpen_0 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨0, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨0, by decide⟩) = (tRV_0).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨0, by decide⟩
  rw [tOpeningsAt_0] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨0, by decide⟩)
    tAffine tFold0 tFold1
    (1493035301 : M) (1774976829 : M) (2043041844 : M) (586164972 : M)
    (1431638221 : M) (1833110635 : M) (138341891 : M) (1436579283 : M) (1135051276 : M) (183964061 : M)
    tCsA_0 tCsB_0 tCsF_0 tOpenS1_0 tOpenS2_0 tOpenSF_0 tRV_0
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_0, chunksBytes, Blob.Sized_size])
    (by simp [tCsB_0, chunksBytes, Blob.Sized_size])
    (by simp [tCsF_0, chunksBytes, Blob.Sized_size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_0.1 (by decide) (by decide)
    tGeom_0.2.1 tGeom_0.2.2.1 tGeom_0.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def tRV_1 : G10 := (⟨(⟨992633280, 1142204762, 2140840512, 582002387, 48659952⟩ : F5), (⟨1900759956, 678748392, 1572608893, 1839536122, 281880197⟩ : F5)⟩ : G10)
private def tCsA_1 : List (ℕ × ℕ) := [(128, 0xd50d5bc547a6c325ff1f9652ab32f7e665a9527605a64d96911855310254bec5746b8c83bd1cff27f70f50c79a6bbab52e93eca3e9f24ee14825eb80f58e38235bb9b603c348a1f76aa38cc13d9733539ace61062ae24655790eaa54319e3ba3abbecfc60e2eac706902196501d6f8b22f9b44d79e9be1e3c5d67e9327ab2bf), (128, 0x7d40920a43f9e17130400d681873cd337a680946494de4f57c53cfea72538c2843f04de3199fba785d9ca76a651c51e35cb9d7b25900964d1550da6f79c9a17113cf49780179200019d80144420935a657f222ac61e785c029a7308e5111c76d5f47e78a3cf722b3444fb32275fb011637cff9f37c5b6d9a3023c789713fb304), (128, 0x7d738ce6531dc1303eaeaa5d2ca0198d41550dba05d3e75c1e8d723c09c027031cbaf2dd45f79ddc6ea943090727fddf1e6456ab43d53c707366f95f77db26817a7fd14a746d25a135b4d3740ae36db8413a087818964fab140fc936266c0567435b35eb09185d950dd16dcd25b8edad17525e0f38adb5542373099575781160), (128, 0x347a3bc53f774ab5054df2ad6930d82f66cec357322274101347f4816bfc82df7283c6b9639ac00120fbb8e12c10e8da03142ecd1537c4720601f7d83556141f3aefe2fa5b694b597e193190080ac894025c74ba54840dc45b963a030e1f0e756152f94653346ae41f2d7b2e781d2e7614adc3d057375f234a008b9222de7cf3)]
private def tCsB_1 : List (ℕ × ℕ) := [(128, 0x57edfab124d9434325bab3f33b348b852ac548f9353072ab1b21b2a806607219282021c86c9c69871e285cf50a0924456823f7346140ad757aee5f5058bf0bad728e58f70a98f6e019d2b9561810c8ec027aeec9142948ca2fcad2317d3e0ec274d7ab7a201dbf0d173c18fe02da4a6a07ca2f0b35845dc620aa42a2541103a3), (32, 0x4c6f682711cec7284b271ba35514f33463acad954b16684f2660abd349a721b3)]
private def tCsF_1 : List (ℕ × ℕ) := [(128, 0x328a6a5b5824bc8a78cdd8f84ac894c1636af45b1a26717d77ad304a7594dd7f11d10ecf6f85b17829b90e5554e62b21096853532634469a0f4ff4641137e4220e47dd3863a3327e521cfed57c0708da4a90249e226b58680a470fc320df7ba54f8bd9e024e59ef762e2075e2e06663c70d72ecf35ee0dbc1837eb4944d9a19a), (32, 0x53e1e34d4f21332a1730bc851a70a9145ad4f43d3d8aa57f0a5dc9a76b034495)]
theorem tOpen_1 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨1, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨1, by decide⟩) = (tRV_1).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨1, by decide⟩
  rw [tOpeningsAt_1] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨1, by decide⟩)
    tAffine tFold0 tFold1
    (1896600365 : M) (781823587 : M) (204039375 : M) (501729724 : M)
    (330271517 : M) (472895559 : M) (478879400 : M) (308905251 : M) (363824665 : M) (1743602208 : M)
    tCsA_1 tCsB_1 tCsF_1 tOpenS1_1 tOpenS2_1 tOpenSF_1 tRV_1
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_1, chunksBytes, Blob.Sized_size])
    (by simp [tCsB_1, chunksBytes, Blob.Sized_size])
    (by simp [tCsF_1, chunksBytes, Blob.Sized_size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_1.1 (by decide) (by decide)
    tGeom_1.2.1 tGeom_1.2.2.1 tGeom_1.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def tRV_2 : G10 := (⟨(⟨7757295, 354113567, 731182145, 1470752230, 522510292⟩ : F5), (⟨1088894907, 1811699294, 58860954, 1121815265, 1046898301⟩ : F5)⟩ : G10)
private def tCsA_2 : List (ℕ × ℕ) := [(128, 0xe2563073dc9f85f363e35c21af7e3566912eb1c526841e81d32b1ab53682f5405fba48e25c061a4501c03c661765ecf7af358d73096bc6e12ca2a60353b67b94ad8fb147e7343357ddc3c6f277e03ac5ceec45f7d2606b46401bbb753203fba0fbefeae75f802895df971ec715113d1060db2f16a865df4104f6b1062cd770c), (128, 0x5f46cbee78c5cf0967de54ad76865b780049de24727ce0cd4c25424320dbcdc12fbe62e22bdac46e06964469474a4e1e113662615e310b8f0fe0a4b7148f03891d4de0de6b7f2ead677152686650e27e3c3f6cf434ef4d03457bdb1405bd8c094af09d3d43c32a124ba573201a0dfd9e5fe5615f6c343a157bf8f4de0bf88be1), (128, 0x2eaccb902e2ddd0b2b3b0c737e2e8ea725f9eb04089315012139b85957cd50f47572afea448cbe58050762f53c45391e74b64b531552b49165441a13623375800d771f114640d2a3765777d66f77b3e06a6abc5b5d70370c57ac7558267e298d639450690756de481ef67dcf230180860c5eeb9e3d6cef435c529883431654c0), (128, 0xf5cac5e1c042494086c2b176980809468bdb69f3cef0eb330a9567d2ff096ab70a83e6c68d3683c721464e55c1aee5650b2653c15669aa006646a9c6ee717743b45cb374a62366f1aed52780ad7b5b30e4479e67cd0fb8e58445502705e279767bcdd970b9be065049bb69c1e251ed2027fed39683c49515a3eafe152c480c0)]
private def tCsB_2 : List (ℕ × ℕ) := [(128, 0x44cb3e071ea1696d4299043e778ee2cc78afbc8114d3061e35a67e0f27bcc6b365e48bfa510f7ff72327fa6b62493b1b1da7f73a0323fbde3b44fcb1743bbdc50212792d7b7e33980880c0bc65f82c117233b016164b37e12b67c25020ca6f0e40218a547dbed42054136a7652af7e2626c053ac52dada1a1cfbefa17fdc6146), (32, 0x577ed7104299ecba50bf4ddb7b5ec2f26c8d7b717b31722c38f8c1db7dabde71)]
private def tCsF_2 : List (ℕ × ℕ) := [(128, 0x66ae19fa01aa930f3d3379cf56e9e3fe6638e0fd3a943a8d35107e4e12b5fc6d705e08b9364b75336425956c5ba9cd6705721df87c1607b6439c0b5c4a0d4b395e2aa37a4210848d1c824f234828ba52031e97ab69a47bcf53baf3376784dfdd216ef1d711f05b5b5fd4145a60655c881f73dd7c0b728d4c3c695db16450b16e), (32, 0x65fa21d2f8900487dd9fd2f4afb7e65432d2d4f530bbb87085be17662a4fdbf)]
theorem tOpen_2 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨2, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨2, by decide⟩) = (tRV_2).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨2, by decide⟩
  rw [tOpeningsAt_2] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨2, by decide⟩)
    tAffine tFold0 tFold1
    (641844799 : M) (1779060813 : M) (906052962 : M) (628793023 : M)
    (166028805 : M) (2016953209 : M) (280736545 : M) (2057016700 : M) (1356550865 : M) (710821146 : M)
    tCsA_2 tCsB_2 tCsF_2 tOpenS1_2 tOpenS2_2 tOpenSF_2 tRV_2
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_2, chunksBytes, Blob.Sized_size])
    (by simp [tCsB_2, chunksBytes, Blob.Sized_size])
    (by simp [tCsF_2, chunksBytes, Blob.Sized_size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_2.1 (by decide) (by decide)
    tGeom_2.2.1 tGeom_2.2.2.1 tGeom_2.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def tRV_3 : G10 := (⟨(⟨1721809698, 364964840, 120839398, 634448017, 1341378622⟩ : F5), (⟨145340768, 1574118324, 532471567, 1076343446, 1633013737⟩ : F5)⟩ : G10)
private def tCsA_3 : List (ℕ × ℕ) := [(128, 0x4d40dd265ae87efa0b47e3973119492d2f8ac79d491379176091d5ab01d745ef7c918d294dc5aa5b295fa15a5acd8fa23db5617323d9fbce334b0b18427ed7e90b9a16ed2113f0aa4ca6917f01aa6e2a676e2d384c706d4e1767616f321911ed38ee12c5044a786d01fb0ab3523dce5278163624324520820c741ac168a9da6e), (128, 0x7c2ff017c037abb323e33b163157d51206724b76acf819905641aeb4acea0bf68178bef46fb50b10cc8b2225cc7793f133ad21c2ed318d362b73b4d5fc6023e6d14f09d0107b38a5f1758764467037b1fb6fb3b0070b2f340de94d323e12e1149bff2734ee8fc11391f189a2112e324467fd4845ce9cf09185fa53508dbc4cb), (128, 0x5c6af98009578d40302537b769f8e2a937861b2068cac9332ddde1f65ebfa59f2b927ffd312594360421054811247c625e036dd51b7dbbb913d0d8b233a402837da8247828ae35f42aa4d0f74792fb6709129ceb3bec85205d4e9cf049e2eedf18b3477741049acd126e162f2dbe4adb42e3d7bd6753ad597bf925542b8718cf), (128, 0x5da9fd8448dc4a9542e13e8008129d3a0bc1ce175a3bb12e1cb2a79a6236e30c79c5da0229154c236ba7b8df2df1cfcf3379a4644e24f7b70601148e755e3eef1cb856220da58cda1a857ead2512fdbf7a4c0e5c03a5b1681b9daf5a5499cf275461893d03848ec9748027b01708b22a5cb0d7592cafefb07011895b2307acd0)]
private def tCsB_3 : List (ℕ × ℕ) := [(128, 0x4b31dacf0dc9ebd516d651b604b67fe94c29c79a19418f135a151c2c72141abc11c01d2f013d077115a89a2159ef28bd218b118625a5861d581a1a982d2a94926c8b520471fa71ec26c89108067388d61b864cfe1b2846ca6f60e165250ca59e71b33c512e77d896269f924114109fee74fd017b6b6e3f905af9bf6e2d00c90e), (32, 0x5188e6892b873bf803624ab50eafc8ec73a1676f61dcf6f057f6a61e28513319)]
private def tCsF_3 : List (ℕ × ℕ) := [(128, 0x266898ec34b5cb703b24fcb30551e6331a76b02f029aacd80b4afc837f24b2317db31673352102d70b5382b463b0306b4b65853770b2a98710529be13c51337e1e32d6174055c4391364f3b33fe1189e68005597407956bd190af76a57856be45d02107442fb2a677193975037a5c42629551fc46105b6ce7cc2245e7e1de5da), (32, 0x275c301157f122e811d8adc6498d9d56490922bf6ff9ca920008b1ef03282898)]
theorem tOpen_3 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨3, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨3, by decide⟩) = (tRV_3).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨3, by decide⟩
  rw [tOpeningsAt_3] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨3, by decide⟩)
    tAffine tFold0 tFold1
    (1732907789 : M) (184467993 : M) (1784176915 : M) (816602469 : M)
    (723376447 : M) (1668243359 : M) (1380967641 : M) (1062517215 : M) (1627365961 : M) (69243045 : M)
    tCsA_3 tCsB_3 tCsF_3 tOpenS1_3 tOpenS2_3 tOpenSF_3 tRV_3
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_3, chunksBytes, Blob.Sized_size])
    (by simp [tCsB_3, chunksBytes, Blob.Sized_size])
    (by simp [tCsF_3, chunksBytes, Blob.Sized_size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_3.1 (by decide) (by decide)
    tGeom_3.2.1 tGeom_3.2.2.1 tGeom_3.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def tRV_4 : G10 := (⟨(⟨976937836, 507914960, 1384637430, 632104294, 100432610⟩ : F5), (⟨1511235823, 1711105116, 856817431, 1366146689, 1221267654⟩ : F5)⟩ : G10)
private def tCsA_4 : List (ℕ × ℕ) := [(128, 0x1b404a296929c5a200272d2c1bafe4b5049a07cd7879abb13d649afd5762e7385a4b465023ffd741271893df5f76f2973e5b6793435a1dd0658788c766fc10fc0d222a16680bf9331b9d24563788751e32423a47634e22ab1a7cb9654f2c58c474d437c15d16360850256693624253b91ddfd5ea7aa86ae87b0966eb5083c8dd), (128, 0x374512ed321cc15c5e6886925d7db85b4963769f23fdbcf86186ccbe569109bf0afa59552fa6cb60125125477ae589830aa43e9d5eb6b89b0fe83a696aa1a47f228b534877c9c79405b43bb03123ae7e2695bb750d92ce3c52e3684d17da1c282d94d99933da256b0a268ecf671ae2e77f09a6774dfb92dc7b3dfc52695e5d43), (128, 0x1a0e52434b08fd63272afac36c88a75d3b79b72a3b0b43a723f705f0372f560f421e03e6073b9d172d34194c245492fb633665b81c7442735fdbc2624884983d1c34f1325c8ad26133406d57639ea3317408ed5e7b04c9715e4e030643fead534e18897e71b0a34d4a11c29b3e3517ad7813040c076f9bc340050085569af0e2), (128, 0x69378101208464cd755e539c00e20b746375943533b57bf86adcd3a250eaaf194d6f29176ccddd1d18b9099b1d897e7406fad4d66ce2dfdd3af5317d3dcc00165b5e595450298c18592b18c3744f10d7189558d51d55faa574735c253bd8b25c7d13485f3dde231a5866eacf70202cdd2916acfe2e8a9c02230177951a6a3346)]
private def tCsB_4 : List (ℕ × ℕ) := [(128, 0xb446ee10274f624248849b6285dd18b1a4a17b878bf835d5fc95cd616a7a4d84df24c4b6965266554f02f7f1f0b2d854202610a516f76bd3d01600b394f3de37823ed3a2c90973d4533d9fc4521c62e6198e4265be1507e6a7d30e968ce6cf05dd46bab3a07f1f412f916c33ce9d31a720a4ec0705bdf5851ab202b0e3975ef), (32, 0x13044c11238a3edd009a639b3be75ed773f711f853e1f81057cebc6d7d1c972b)]
private def tCsF_4 : List (ℕ × ℕ) := [(128, 0x366d5a6272aa87f91257261b39ab8f22419153311ae020be3bcd2283617c152a4eb280cd7535f77410e05a5e4df6c4770949514d5975d52c258860c370f84a762e0d73262a6f6ece40c477c34ae119276787aa3361e48ea735d773920405e9a306f89f3e17e2d5182332adce747f119651e2e9661c4783ea27dddedb13ea135d), (32, 0x90cd6f86b9ab82535d0853721ef63545fedf7864eb0b70e118b4342466f975a)]
theorem tOpen_4 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨4, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨4, by decide⟩) = (tRV_4).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨4, by decide⟩
  rw [tOpeningsAt_4] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨4, by decide⟩)
    tAffine tFold0 tFold1
    (1375307257 : M) (253092479 : M) (171309644 : M) (1945206720 : M)
    (1442627671 : M) (1572137871 : M) (1998356533 : M) (725795190 : M) (1623615526 : M) (1360074860 : M)
    tCsA_4 tCsB_4 tCsF_4 tOpenS1_4 tOpenS2_4 tOpenSF_4 tRV_4
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_4, chunksBytes, Blob.Sized_size])
    (by simp [tCsB_4, chunksBytes, Blob.Sized_size])
    (by simp [tCsF_4, chunksBytes, Blob.Sized_size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_4.1 (by decide) (by decide)
    tGeom_4.2.1 tGeom_4.2.2.1 tGeom_4.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def tRV_5 : G10 := (⟨(⟨1624839880, 662801310, 950333633, 1663110716, 1851896738⟩ : F5), (⟨1140329303, 1805858195, 1094619521, 2045099735, 652310194⟩ : F5)⟩ : G10)
private def tCsA_5 : List (ℕ × ℕ) := [(128, 0x6ea8c6dd22fb7fcf448ce401302ecc433893919267741a602eb267c30a687aae1a7a2f43570e1e3e3e0b88434a86c0e32ae0ac0a329d3a1257fa02541887b9bb76f79eda511482885aed32c10d27575145e10c0a5d60407212b4843152c67c562104ea39357b63fa4367597a4673b7d67415d32e27672cdb1f7cf34f341ad5f3), (128, 0xcb78e6e7c3fbbe824998daa3240b3c34e830cbd441f4c9d6ed8376e3e297c374c5d42e82fabca361502bc6c0319acd434e0feb1311069a02e04a2046d8fdc4c668b77e507ca79204ac454da7b4fac8b7cc9ea1f7caab6d52cf1dc2b24f0ec69397716ea14d5a1fc3a6f82fa3636ec6c3085e35512bd303b7821774d2773dcb2), (128, 0x42224cb22e73bf8452bc7ff3748166f83e370faf5927b667649e83da627ef36b0bfa45bd79e919894e75df424f3fb47a42a5d94a0fca3536150a7244253200884f679755086b46c54abb42fe72bc581b45f71e7344766d814a7923d20de9460319aec48b5a5317c50b42de887204458267e640195a156a7651ca27e509f84b5e), (128, 0x7c50eac10577108e239715377a3cc58c790a18e01a452cbe56d658295a1718a66f6c774e2a30d402611c7967514e6e6f38b61c8c3f73f1cc6947874b38d3a0e93ef506c4209529ff74bab0d61656aef7101cf42c5b70796f502eb0c300886b850bd29b5671bbb8e076109ee42a146005432a4c8427d6675f2f94ce1073dc16a3)]
private def tCsB_5 : List (ℕ × ℕ) := [(128, 0x1f1580a8327ec87f63abd80128ee28be1e37e82751b473f1496e66b749a413c00e589b4d727d775a6980d2326f8ed9f627a9a5816681996d43060fb06e523d1c3cd62965301feb185b47ba5856122fd26f6fbc9b2836add3656175ce37b2130873a907194518b88d02df542b76dec88a659acb746b07d1c542090d7677cc9af2), (32, 0x5294ba1c17166bd3600bbeb464aa471d42d4a27f62c089d62bdf95e93e3ae73f)]
private def tCsF_5 : List (ℕ × ℕ) := [(128, 0x58fd628c10e21ecf18e920d621d2eb3f2229a2222087e6c32739a9613a81fada549af86b779406ed4ab8c69c76ad392e252eda342dd60e33318af9eb2555458e469ee15e6fe1e7194383628353ecd026483fad6c231ad75022a564b8596425a64d94b89f070c6931146b2ebb66aba997038df7de7f0b6cfd006cc69703702c0a), (32, 0x37d6cfa5ce9855349e645383f5ea823495a9a7d31ef85cc1d10c52a637771b6)]
theorem tOpen_5 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨5, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨5, by decide⟩) = (tRV_5).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨5, by decide⟩
  rw [tOpeningsAt_5] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨5, by decide⟩)
    tAffine tFold0 tFold1
    (679292513 : M) (767403543 : M) (1745969629 : M) (525791655 : M)
    (1355686090 : M) (1608478803 : M) (2023499939 : M) (1050174722 : M) (1883741841 : M) (1794313676 : M)
    tCsA_5 tCsB_5 tCsF_5 tOpenS1_5 tOpenS2_5 tOpenSF_5 tRV_5
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_5, chunksBytes, Blob.Sized_size])
    (by simp [tCsB_5, chunksBytes, Blob.Sized_size])
    (by simp [tCsF_5, chunksBytes, Blob.Sized_size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_5.1 (by decide) (by decide)
    tGeom_5.2.1 tGeom_5.2.2.1 tGeom_5.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def tRV_6 : G10 := (⟨(⟨1477577140, 2033286244, 1291809624, 1532100304, 1456902712⟩ : F5), (⟨568990417, 1026020713, 1781339969, 1713901455, 1642110871⟩ : F5)⟩ : G10)
private def tCsA_6 : List (ℕ × ℕ) := [(128, 0x2f266b30fec587b66c33c110a93c7e81b78d0087156a23027804ddf7bbe4dcf1418619e3f0a99bf1cd9998535914bdd29a0f9b93f31ff401bfa991a73e58e2664a470f02f63ffc971c0682c24b53f3967b8337f0f2d547c424321054071e90214119a7f70217f417bab31417624d1582fc7f4f3567af0e6615ed90168f6b4e2), (128, 0x9e85e2069b56e7068dd5fc831be053112af95031fe399cc0e2790f677ecb438011b4c583c54f87f1c492bc16dce4eab7162ab67249675c24ec2ec7e626f0dc232f5a24210addf9758909f8d5a5bc5ac0b0b8b3c70a60b6d1e31d2c177a4cfe3631c6d4341279ab8650dc5a85b552f191cbc80575b426910216722ad3af75f54), (128, 0x3383e3663d3a52e37b2770c69c406722529781a055c2344664ead9678b9607a2c94c31c5d6182a44d7523346aefc8d0157c882d16610b120258695f15f8c0313ebf90171786987e1bb604e8247c14216715925c74e66c2f4b8928fa2eefd0642d95160376a94ecf15df663557ac69716ee6c637101656fb21123bde167b220f), (128, 0x2af2e7fb7b1390f56b9378cb2b1b2a264ecda3e718dda4d83520cfe95c786b9d38c77cf939be727528ff3711690c146b4e8671d95d004b8137c914dc762710cc7fe546aa58dd73c05564cef01f50b8cc202bf23961cb92851e5258cd19a673c84b3b85a45f3ee3f91df612215dac6f512a9e53d613ecd1a27e35643667c8f56f)]
private def tCsB_6 : List (ℕ × ℕ) := [(128, 0x5583447f000cad8247bb727c0a35597124d020a9207015743b44beeb24324c20192382e84aca563a631c0915301da1110cd769342016435d1871447c295fd07031fe7195596c6c725754bc194e15a94f4240d5b61a825b5613f157f10405bd4444d54f123a2102ca1082b47326c18b381378601e492c6def6bb76f645d318e71), (32, 0x329a38a852a6ee7f5ffec15e5a998d7227bdebab09a4e94d12ca02da036f97ef)]
private def tCsF_6 : List (ℕ × ℕ) := [(128, 0x507dc4a07393963769468d6523e8dc3f7ed4139d5f00a9066165f23f11f029c84d1664212c4b57d461140f601be553b23c2518227a9b7677479615416734882b1520627e37b8b8ab4055bbde6b435ff500eba0f7550c9f36771f59d758e2467e17fad9e42efcd0394f554a4a6a7cdfe341b3b595775e2d911312fb284b3f3f35), (32, 0x283ac726374d7e466fc316bb550dc8431843bc132c1880070b95c49e164fe2da)]
theorem tOpen_6 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨6, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T tLeaves) tAttempt.w (transferOrd ⟨6, by decide⟩) = (tRV_6).toG := by
  have hlv := leavesOfOrd_at tProof transferOrd (by decide) (by decide) ⟨6, by decide⟩
  rw [tOpeningsAt_6] at hlv
  refine opening_of_chunks T tLeaves tAttempt.w (transferOrd ⟨6, by decide⟩)
    tAffine tFold0 tFold1
    (1670261035 : M) (1693956833 : M) (56038329 : M) (1907467975 : M)
    (968906052 : M) (58893718 : M) (1223249408 : M) (1865246333 : M) (1215540599 : M) (195902373 : M)
    tCsA_6 tCsB_6 tCsF_6 tOpenS1_6 tOpenS2_6 tOpenSF_6 tRV_6
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [tCsA_6, chunksBytes, Blob.Sized_size])
    (by simp [tCsB_6, chunksBytes, Blob.Sized_size])
    (by simp [tCsF_6, chunksBytes, Blob.Sized_size])
    (fun k => congrFun tW_affineBatch k) tW_fold0 tW_fold1
    tGeom_6.1 (by decide) (by decide)
    tGeom_6.2.1 tGeom_6.2.2.1 tGeom_6.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

#print axioms tOpen_0
#print axioms tOpen_6
end V2Model.B3Replay
