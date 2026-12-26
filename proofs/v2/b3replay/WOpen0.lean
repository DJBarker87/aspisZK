import b3replay.WGeom
import b3replay.DecodeCore

/-!
# W per-query opening proofs `left = 0` and `rightValue = rv` (queries 0..6)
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

def wRV_0 : G10 := (⟨(⟨1889226727, 790795581, 1349849077, 108705419, 1157853339⟩ : F5), (⟨1787539393, 1885787211, 186643889, 1927467665, 2015625942⟩ : F5)⟩ : G10)
private def wCsA_0 : List (ℕ × ℕ) := [(128, 0x39e1a63039809ec75dc8a372b2cccc46fbdb0d869372e4f3596a8eb2491878366ce58822cd063430c19f5a43e014c9722588fdc146b35b224765738792f87f91a98b80b7cec694f745be55461da90ee080c5c3974831e42081325182892fe7a16f9f662380228005f0c5fd73670ce0303ec527d5f0ff10c641e98847132f00e), (128, 0x4b43347940876f7457a8a4e90f557a377db7884021942b8f297dd3d96684664f610987597c507109773043b0576165f13070898811beb52b6f063e2650415daf46139a1f332456e770b3a45e64160c756fc758ed4cc1f3b7554ae59d3cc99f8405d2e44c537f1ec4683302cb5d6fbe090ec93735064f6a8b455af3246a41bc6f), (128, 0x6bc2c5f135409483404c73185677172c32f1531d48b2461166c0cbcd2ae9824f4cfd70640a7c3ae446436a0a634a021a34210b76671d5e985a387bfb3b203ea65f07b6456fedd3874d15aa6c4e6dda987a3418471d43c4700fb43aaa12b242907968db9e43e9f9bc40ff64993705fb1d4cdd2590248385f0290ffee65f389e6d), (128, 0x320822a477fbb7565350dd5d40730c3134fafc625966c4cd4ae4f3ef0ea466c66b569d047a2254a02b41c4965791b1827b2322793705a221355dc08b37fd498658d971f8263f30ee71b76ba50af0fc0f2037c8655899bc757bc36b1f39b427df28f5896705f089106cba59982ca0307d1a10021d3025755402f2b6683b916b70)]
private def wCsB_0 : List (ℕ × ℕ) := [(128, 0x72bd87b0130005f17fccc1e47610c7a74fadb9791485befd09bddaf42da480ae609b18f859ea08747a601101666aa96559963747728cdf3f0a25759d774cce7645b4f49976679ad040ac0b8b3d13598e6eeb30692497be560e1e5bb758ef90706b0c6d564c39561f4a75e7602f6ded6f0b00afe028fbf83b237a3d0b23923232), (32, 0x7c3e1e42267d6c6c4505292412377f101395af90326249163c87dced53000b87)]
private def wCsF_0 : List (ℕ × ℕ) := [(128, 0x3c3ac2e310b98f0d5e21f4125674abd358252be57506b0b72136200b4a16722579d0c763588ef1522b137f335c16dfca49cbc8113204dac96997d0d25f6fbde65eb26e796d334be435b2f21e580e60db5ed37d6f2e284907743b229d67aadb0b271b28556fe188992acfe35c2292d3922dbb5f1d2c75684c736532d2007297dc), (32, 0x69716a5609a6596d7b13721e4c8963ef63d5100d44d9fdcd55fd40c11f4daf6e)]
theorem wOpen_0 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨0, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨0, by decide⟩) = (wRV_0).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨0, by decide⟩
  rw [wOpeningsAt_0] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨0, by decide⟩)
    wAffine wFold0 wFold1
    (1948235786 : M) (799837157 : M) (1076579243 : M) (220515431 : M)
    (539478949 : M) (2104853472 : M) (1823610132 : M) (291349795 : M) (1783806190 : M) (1640712566 : M)
    wCsA_0 wCsB_0 wCsF_0 wOpenS1_0 wOpenS2_0 wOpenSF_0 wRV_0
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_0, chunksBytes, Blob.Sized_size])
    (by simp [wCsB_0, chunksBytes, Blob.Sized_size])
    (by simp [wCsF_0, chunksBytes, Blob.Sized_size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_0.1 (by decide) (by decide)
    wGeom_0.2.1 wGeom_0.2.2.1 wGeom_0.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def wRV_1 : G10 := (⟨(⟨1251637284, 1240123438, 367533281, 1753516451, 1517132330⟩ : F5), (⟨1842089719, 108432920, 100708631, 1090159217, 425537100⟩ : F5)⟩ : G10)
private def wCsA_1 : List (ℕ × ℕ) := [(128, 0x5f4ac2bd2b693df432526b007e067c056bfdda52114fb758775c082c1dcb770d58a80c7e2c3426a855ffab0406f3f8ee29b03f685f05b7a56efe564e0baa947604beb56376bff1ba353b0a454af4ee227e77e67851906fbb1c1d89983fb2564149a4053857f97a114b0371c2095465dd6d30fb6b430f014d2985558b0eac223b), (128, 0x23975f622df6467583b4f105249bd5d06e70bb144b506b642ff1dab3aeb8c332ad1cb23470f5cfe61acbc9503d348164e29e7857ce16afe542abb035e132d7e63d746af767d3f6e71c0bc3307a4b1475fc86635257d3871759adfe265f4f7403864895e1483b49b2347794e209a038422dc8d505225698370439a1406bdf737), (128, 0x301d9c28631b1c95602855393905cc603b8f67770c4d75995fd192797a6c120020c5e9c05fa60d3e40f2f2e209c6f65b1e2b6ff82b5b9d0e2151a12d7e7ab64a71da4c0e7150040664813450436ddfe9432d2d8506e601b07a582ee543f59f317ce21d20709e71d73549cbfd4693bd1e0f27661d502da030146ccc8a77f341c3), (128, 0x36ec093846115e8e7bd615677c8846c711f00d0f2962273b0f783ea62b73390c04ef79b12a324ca10a7d78c8416c577557da78255c4f652b4c07f9775c47208b28b5882057fc3ee5760ded4c12ad56162d8a107f269d885975d3f75b3c011a27055873022e4a969a199e806e6664ecf61b07f9c32065d3fc29ff6dd62673fea0)]
private def wCsB_1 : List (ℕ × ℕ) := [(128, 0x705684d673a529d635ff309d30d3da404a939b8632b34ef064fe015f503bcb00304ab5d673f8b78a6d7f8b9e73b77878109b6988246b8db90ebde2925a296032675dbd451b369879439a14d53529d84d7010590968af03132da3f5ca0d7400242164c9c046e27c6624dc01ad5882d34f4ba55af64997f725493f0e3e717f73e4), (32, 0x6d0dae8777819fc2454104576a300eb21f6d96c76044356d4b36623b47c92c54)]
private def wCsF_1 : List (ℕ × ℕ) := [(128, 0x5c08343421b6159b44510f68000f95bc1e2506f847ed0bb4776f544a54e1a3da7925600033e90a1d3d6398962c861f560b4a7cb30a115b5e2be26e2877ffde146ec34db22770a8530bed751803ea859b379ebd7248d39a6133d361283908807f0800837f1b6d5c4066e8019d4feb40eb75c41d385023aead0ec32e784f66dc79), (32, 0x4d37885275beb6d0194560af2d5dec584fe14e943f48dcfd64f536e2776aaf12)]
theorem wOpen_1 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨1, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨1, by decide⟩) = (wRV_1).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨1, by decide⟩
  rw [wOpeningsAt_1] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨1, by decide⟩)
    wAffine wFold0 wFold1
    (650912959 : M) (1094861865 : M) (771920070 : M) (2135702099 : M)
    (1428061233 : M) (2029305431 : M) (883690281 : M) (525289767 : M) (1897258793 : M) (2070491565 : M)
    wCsA_1 wCsB_1 wCsF_1 wOpenS1_1 wOpenS2_1 wOpenSF_1 wRV_1
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_1, chunksBytes, Blob.Sized_size])
    (by simp [wCsB_1, chunksBytes, Blob.Sized_size])
    (by simp [wCsF_1, chunksBytes, Blob.Sized_size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_1.1 (by decide) (by decide)
    wGeom_1.2.1 wGeom_1.2.2.1 wGeom_1.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def wRV_2 : G10 := (⟨(⟨749125339, 407675742, 1335339591, 994697228, 1967887897⟩ : F5), (⟨2140991340, 1587684613, 888094420, 1443997835, 1758570086⟩ : F5)⟩ : G10)
private def wCsA_2 : List (ℕ × ℕ) := [(128, 0x1241c26e3f5f00701a29a5ac66db19f72e06508f662a3c25293f848657d6221174adbe9b223fc8d43da8cfad721ef925405ecb805c070c2f08f70eff4becfd65433141aa1dd0458d6f1103385b6c00790f93a1f75b05dc0737821a512a3925451e0af21557a7bbc20349fa1430c48ef16c1f04ad67dc82531ce35e2a581c9db1), (128, 0x2900901f3a0a1c82470142b254cadc8673ae401c1dcfdd9a3189ca5341209353345fbde13444cabe25ff365a4865559d6c9306ce779ae46e1dd071d95b26514a38b58f14402610a20a62ad63026631a42dd8bf8f6e913a26463927e1551b863848ee5f980e7424da4a0d33db2500dba11574832e4ee1e615738ff7ba5e3f6189), (128, 0x77e832c431268c503a6c1788798bbcbd39dff4332714bee07931552105961a74103c95e64280e0f210989f0516045473634a47b674a32ed92dc57a17073d18a1227fcc526a6fa80873d72a3479d9f3070dea87d81a25ddc42bc7b9fd5c2854a95b37ffb612caf2c77c42134f73b425c67336757d24fda0070e9a111d5799d63b), (128, 0x248ca9c05ee2fc952c9812b451ed57c92bd4128b13351a8a0e9a8f422659ac0f2c3a910a7816d7de0b5cc55b2fa647dc3e12a1f66de8b5c561b1434d71153f1d5675030f6d2fc014545f12a40868c0485ea2036403724954080d44c324b8a1984b7007a37b99365958a4c3e67c7cab5906a5fc577674f09f32a68a447fcc42de)]
private def wCsB_2 : List (ℕ × ℕ) := [(128, 0x4f0dff6856c60fec52f3b9b525c76a2e519f73dd39c29672459f2eb330af996e64f3fa6a0d452d88430b2b9033e75abe692c17544418bac23cd4125177d76fe12cc5565f2b4f958e58347eb56cf98f78729972025bfc8c2614405d896939b85946c0888b1a9ae3a52cfbb3224fdb9dd10fb845e604750e6f17c8ec464c871dcf), (32, 0x7ef62548526891d345289ab43d25b7b866769daf573205ef7e56b26b2e04e416)]
private def wCsF_2 : List (ℕ × ℕ) := [(128, 0xb605f5f47ea21d45c9475d060e6bd8b4a3466b92e73ebe476d5d8af7216c594420e96072d2b4445751894671366ca495cff4fa8370839c25531c4ff5b41441f19e484573f7032d31ecfce41312c4f8475de6fb3382ff699290df4645b4206885f4d08047daaf76771c55e961974a82810c1b3d46e3ba16733e8e2167a8f0260), (32, 0x578380fb4cb625cd27b45551409a9d685cad0e1667a1efe65c71222925c41af5)]
theorem wOpen_2 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨2, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨2, by decide⟩) = (wRV_2).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨2, by decide⟩
  rw [wOpeningsAt_2] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨2, by decide⟩)
    wAffine wFold0 wFold1
    (416133861 : M) (1705343244 : M) (1901060051 : M) (639366172 : M)
    (383296259 : M) (989593348 : M) (165769585 : M) (925563493 : M) (1250395708 : M) (1407650127 : M)
    wCsA_2 wCsB_2 wCsF_2 wOpenS1_2 wOpenS2_2 wOpenSF_2 wRV_2
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_2, chunksBytes, Blob.Sized_size])
    (by simp [wCsB_2, chunksBytes, Blob.Sized_size])
    (by simp [wCsF_2, chunksBytes, Blob.Sized_size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_2.1 (by decide) (by decide)
    wGeom_2.2.1 wGeom_2.2.2.1 wGeom_2.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def wRV_3 : G10 := (⟨(⟨81022833, 975610974, 392139697, 312634143, 1872392288⟩ : F5), (⟨16984037, 771519719, 1693564656, 103200706, 127786168⟩ : F5)⟩ : G10)
private def wCsA_3 : List (ℕ × ℕ) := [(128, 0x446a08ea6fdffe5725de3a8d255557ee069d02cd1f8b364e4dcad623495e896661b6cd5b57149bc928d81bc707c1905a3113359e3fef342f1d1aa8106ce2a4ad4d08da8e48c58f422428958e1ee04a0c2076bd204391e65f796cb6a1329bcff0349ff12306275f03135d3eea5323d91e538471c73b231ccd40ddbcda24e7f37e), (128, 0x57dbc5cf34a99462711c099202fd6c9e1c7a421f6ded6f300b61076b5a6aa58d757c5bae4a6670161b291a106e3801b4732f9b9951d8e73b5b3cbeeb2127b27361cce793295c925717a3de920466e4e80f6622d7072f28092c2ec66e7cffb5ff73fa84d644fb7395642b2a6853c8132a6d9e41db329e8c647b299923615d6919), (128, 0x3f03460d654747b66bf971ea3c03a7bf65c035be028ce8f26a1a6d1b1aa477834e2d947240ad977266ec28565e88fad864d2006d581d88b84b1e36c64b2f1c77041884ca7f066c4e40886bfd5d95c8f4256129eb523e55f604a7c85337c2b52b372061983dd71e1d2d8db0d76446497277b9f5a4275b865c13bb847a7d269264), (128, 0x42727852c687fe8415e209a120a64016c6b71457e95c7752c5412de0c989cae17f0fac816398b037e65e248449f88127c3a1d2876d3a65b5a3bbadb690fca8b4553e08f0bccf1b43dbd64ca1b8673c21ebac18e5d0e3f5604e1456059c923ec1531d7b72dfd491b08f51379084a17ab6d96539e7002ae3b6410eb636f65b541)]
private def wCsB_3 : List (ℕ × ℕ) := [(128, 0x5ac646fd47595d566f0e00345b8eb5350db41ce908c408c1452ea0ce6a1ef2fe18d0526251f3757e4477240f7d3dc1c80543d69a3f9f56fc7640fa0c40aea2a2208617072a88aec96411195c0a10bfca621e3c4a750a065915470ce02d9eea8b74f8910774bf99d4625e376557ed103e4c3bb914533d28621d54501e65f22426), (32, 0x75255fc1462858f1250e3ff443fe44c36556adaf3c9e0fd374d2b3a277dd7b5a)]
private def wCsF_3 : List (ℕ × ℕ) := [(128, 0x3841af95497d3c922187bc706cb81a3c48ae2d0671e78d2b3dd440d00a4dc44b658238d21e118647739e5df57620ef23205d842f7440e10567de2c2e1167779c4ec6cb8459da7bac34ec294664b5614b352aef52110685ef74241aaf12f64352590564d44b6792b74a2c796e72c8edfd21384c523f415260255c393b3c478aa0), (32, 0x52ee5117bc946b00af69e820ea8450f28a5b2d952bc5a962e896eb9123efc8a)]
theorem wOpen_3 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨3, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨3, by decide⟩) = (wRV_3).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨3, by decide⟩
  rw [wOpeningsAt_3] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨3, by decide⟩)
    wAffine wFold0 wFold1
    (1515588024 : M) (549847133 : M) (1345944590 : M) (576336488 : M)
    (647655618 : M) (813738112 : M) (2104328348 : M) (1341884588 : M) (699531342 : M) (1422231219 : M)
    wCsA_3 wCsB_3 wCsF_3 wOpenS1_3 wOpenS2_3 wOpenSF_3 wRV_3
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_3, chunksBytes, Blob.Sized_size])
    (by simp [wCsB_3, chunksBytes, Blob.Sized_size])
    (by simp [wCsF_3, chunksBytes, Blob.Sized_size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_3.1 (by decide) (by decide)
    wGeom_3.2.1 wGeom_3.2.2.1 wGeom_3.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def wRV_4 : G10 := (⟨(⟨183300780, 1220963266, 1302089646, 1082392375, 1003919800⟩ : F5), (⟨1749246613, 1368975120, 520345559, 451330894, 876160746⟩ : F5)⟩ : G10)
private def wCsA_4 : List (ℕ × ℕ) := [(128, 0x6deaa4bc1a2ec0570f8f8e2315d42c7423fe17665de519b7297604883a717aaf6674222055c6200137ab43610efcea671f4540cf53d601d838280a7877874cb412f8a6ee47762e1810e218a949baa76968570bd84a034cac5a47d94600015f7c0a1b144e649ef0cb0f218e6033f1501c19fd006069ef773f50c8cf490adaa37b), (128, 0x5d9775f76aec2def5d340ed555a3e7752c2a3efd2d9f4aaf6bed623838adc7353f97409933b5659a27253c9e05b9b8433d8b2c211b1e9d605d66ac5a4cf962a20b84b6140f273a1b022b3bbd65d3673549964d096e0b479b63901027242829542395baa430202cbd01d943a25530e3c07b42580910fe810f1e7b230a358bd211), (128, 0x748c8ead40037a2b05b875c443312a302233f56b0f99f6e70759bcb319f8d3b30fff22fb5c135e057b0c2d722ae178aa47af621c26c51c072d220eab0376628765d1768e7c61a8cc21af4db204f2f8250c0f371470c3769637f2bcf078c05fa2185133c241d5f5da4bb2601573583e435aa3125e50264f833a639cb2779177c7), (128, 0xeb1c83d227ee22e011e628e4a2fee14183aaa767ce1347a2513983e5352f37e4870fd7d709b142b5b0f734720563d7050d7b15034fb3fda0860663f630b933c00f333467d98b3a13a7f12b85a91aeba180cdc194ed62085043a32595a17919551edef885bb7b7195831743651d641290b3831b6539533a8328c97df4edf37de)]
private def wCsB_4 : List (ℕ × ℕ) := [(128, 0x11ff42537325a86319aed32f02beccb045f60f0a05bd581f397d831d1cd3770d35e6c1104ebf78636c57ef270fc99d4f31bf023b77eff00d6d982352542c09a6766ab0e720612006374ea7e03f6b9fd2676c54f45c2ee29049cfccf6676d242435cac97355f4e3f527e4e38e6f942a4731a60d35517aefeb544d6b663281243c), (32, 0x21f5e20a37b5593c626dc5de69654ad75c56c75b48103d0f54684de537b06664)]
private def wCsF_4 : List (ℕ × ℕ) := [(128, 0x53c2332ad1a54476f9315e75cd2f53003ea2a0153e693d5419860374b84d2a2d08df346b4fc62d543b5f4438a8029770f3c9a64906884b021a57de0cd31c0877dfad521cead8627081b339570876c7012952741645bde55258c2df569a4eae743ac0b33921a7e97396219e1c9d14a63fbb472a00b58ce5160b36ce248fd8f3), (32, 0x43f771f611cdd57260be0a91447cefc167e353556c223a65e15de264a120bc6)]
theorem wOpen_4 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨4, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨4, by decide⟩) = (wRV_4).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨4, by decide⟩
  rw [wOpeningsAt_4] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨4, by decide⟩)
    wAffine wFold0 wFold1
    (1459929966 : M) (1952029558 : M) (1712492541 : M) (1213323489 : M)
    (767153568 : M) (1603435061 : M) (129153026 : M) (1749245318 : M) (823285450 : M) (1229000871 : M)
    wCsA_4 wCsB_4 wCsF_4 wOpenS1_4 wOpenS2_4 wOpenSF_4 wRV_4
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_4, chunksBytes, Blob.Sized_size])
    (by simp [wCsB_4, chunksBytes, Blob.Sized_size])
    (by simp [wCsF_4, chunksBytes, Blob.Sized_size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_4.1 (by decide) (by decide)
    wGeom_4.2.1 wGeom_4.2.2.1 wGeom_4.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def wRV_5 : G10 := (⟨(⟨2105389292, 1897915388, 1931491498, 947963640, 731834945⟩ : F5), (⟨1380688144, 264808418, 1593953417, 849041326, 1818626163⟩ : F5)⟩ : G10)
private def wCsA_5 : List (ℕ × ℕ) := [(128, 0x6de13337909700b78c495dd35a6268741cc56ae433c5d0325660b8509a32ae77ba7feb572077ddd0e06e1ae35c022782d13fb785329533351784d670fe11d0b3a6d95b17590db3c1c31a36038ccf1d76a67227c4649fcc563e6762728614c4c459d2eab5588319d460d4fc92a6cfca15acc1f7223c9329e32b9f6dc5b32f9c7), (128, 0x1c1e1d21217903904a7641876c6f8202e53f27b28998ad4125626c462e4b16b2cd9d583120adfc23c24cb494334decc6743f6246f602da40bd7030a40be57e07d20077265a00ac3142ff7f4082e4dfc799c851b135d988b3cbadcdc5a808daf6b91a1a410fab4314220f7ea5c6817ce13ea7ccf4a5ac8924ace1747644f7db2), (128, 0x2d1aabc04e04eeff6e094f8c32d43bac01b9a2bb7b597e3761e2d7f7722f71a86ff849531da32d3a4f66ba5a0ce24b1771b2a0a050116d0c59f7e75102279d2044383bb3377ecc0f100423826ca96a76545455c85cd133eb76e50ba712d1408a11575a0313375d6e5beeb0887d95f42122f7c1e4305d75100a1818dd6146db94), (128, 0x48723e38778ee6625bfc20c021b24e823c86c7045de4bc69444baced3833736e718535e46c816d9107fd3b12774a525f7d4898af7cc1f0d767b40cc368c2fdc233d2c8c65d0c8acc68f350fe7e82e9da4aed9753227477a63e314d571f5a10681d4c5d760c0240421e8d90140507c07c11ff81a11c3437935a64bc6e15b8e8f6)]
private def wCsB_5 : List (ℕ × ℕ) := [(128, 0x15a9800a492754dc60307699058f56230bcdafef0af8ac8c26b8ae4a560c31986afcfa84388ef53e4b0e488f7f8e766b07056fc00d76c9416f8d1c347c70c8a3528b2e4d74b65d3e235e7ba50b5715877f6b0c3b5272505734cf458f28265fd6331447a4714f14dc4eb72cfc50343b293004f05d685348752ce5104d6dab1082), (32, 0x4254d05f77b3427a61458b0b2cbc476063f6e8fd7a0fc6aa446822c65229bc01)]
private def wCsF_5 : List (ℕ × ℕ) := [(128, 0x3f70011663c3294a263dab2e6ea7fd49282eecfd307e4ea555b42c8e6cf760363d1e495e06a30f5a6d78f40d18efd5c7129b3beb32c9cd6e7e50cfa305f7fef27821cb4d1e44d69a4d536d5b4a3f14412b666aab1ac4c7982eedbcb5286278ab6407a3cf24f9806648f902b64ba660d43836b22953971d876a0edd2703a749cf), (32, 0x65af09207986017b2288d0f669632d645b7ad5fa0e0a5f1723531ece1d9e206b)]
theorem wOpen_5 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨5, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨5, by decide⟩) = (wRV_5).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨5, by decide⟩
  rw [wOpeningsAt_5] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨5, by decide⟩)
    wAffine wFold0 wFold1
    (982626995 : M) (248472779 : M) (167016044 : M) (1157279831 : M)
    (1437919860 : M) (1151349221 : M) (376903502 : M) (1730801253 : M) (2022338362 : M) (42599190 : M)
    wCsA_5 wCsB_5 wCsF_5 wOpenS1_5 wOpenS2_5 wOpenSF_5 wRV_5
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_5, chunksBytes, Blob.Sized_size])
    (by simp [wCsB_5, chunksBytes, Blob.Sized_size])
    (by simp [wCsF_5, chunksBytes, Blob.Sized_size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_5.1 (by decide) (by decide)
    wGeom_5.2.1 wGeom_5.2.2.1 wGeom_5.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

def wRV_6 : G10 := (⟨(⟨1050218564, 1147561080, 1203546171, 727397393, 1024085045⟩ : F5), (⟨278138145, 663388805, 824322421, 1300605146, 84727011⟩ : F5)⟩ : G10)
private def wCsA_6 : List (ℕ × ℕ) := [(128, 0x3252ad2f49e3f84d78b930521c9afda84a9bfe1e7a6684576b4b8e153299049b21c7acdb302c6be15bfb328d717d3c5756fc285f2819d0e10a5b09a0198191242ffece443148e3cd2b74e5523b153320271233d327933a9d4a33cb0c7fdd2ab407aa268e5a0ab41730b45d1028b307a571c3760025a1469243e9ba225b7029f8), (128, 0x206e45f90196d8896ebef0f65c0c5e774cd96b3c74b1ccfd4bf01fcb3bc0472154d5cc7d3d06355a530057733fc6688c2ea7230c5920d6055b1debfc21e99bf06b0e1a043f23dd5311454b086e0a1fa3012d071a1b45f6964372b63652818037440024494f8b239b03a5a3934a64fe105e812c715ef18e58086eef8d02acc351), (128, 0x79be640654e117c7270a7c79159fe74a5f0798e00d49425427aadd8b60ba10d039d57baf0530280f50c75ebe253df9350ab502fb4b009de7147496c222d6e16c4f797f6f318b08e647a030a03c40ad4326f0488d4ce34f43728e77e93f3b6ecf1b17bdf906fa145860e5f85f4b4e3258129390ba17a184dc219e1167774be039), (128, 0x1999a9481670dffe7d5b6a2b5e4e9aa55c37ec6b0f0574435962289f55d8e4b5565390012290c25d6244058604a25ce3391ac67d21ede519469fbc8c7583add54a0d7468765c643d106114fc750e382f775449a6556653014939b588003f88ad113a5ef655682d4d51ea11792240c5751f3e36310401fa401cf09b6e2d39f882)]
private def wCsB_6 : List (ℕ × ℕ) := [(128, 0x22c28b9298de4cb11a2c5a012c6a790133d5368238846c56ab3c5e559d8a6d50189d3eb7a56757258a9b49011af3ca279880b6733aaca7748072edc7673b2b44e0d6a704445f8ad4ef7dc6f46d7d4ec1d54d2f17b8b18e657c9c9980a22b2502370385869a7296b00c9d8e420b54b923795f0eb132fa23a56a6e5ae703d75dc), (32, 0x26e4440212f7b1980f21e8e2571e2bce13376810635b4879545c08f0092636a5)]
private def wCsF_6 : List (ℕ × ℕ) := [(128, 0x68ce2a01852c2b50081ca7165d86bcc737980274b9aef0f4670addb72bf6dd12a476aad27e7bfbb13d62f900f586645676f15d2433d03161ff47d2e03d009d962c0c7cd39fbccd760657c75467240245444811866f1f05003b1e27679aee3703e49dace69fcfa0747fe1b3429daaf395431cc9c0a6740ee1533239d60e50961), (32, 0x2c2fded277368160519c780d17f6b01b620c4a926be4fcba3908e37a044c4fd4)]
theorem wOpen_6 (T : Messages M F G) :
    IOP.left v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨6, by decide⟩) = 0 ∧
    IOP.rightValue v2Geometry Record.excluded (scaledFill v2ScaledLayout T wLeaves) wAttempt.w (withdrawalOrd ⟨6, by decide⟩) = (wRV_6).toG := by
  have hlv := leavesOfOrd_at wProof withdrawalOrd (by decide) (by decide) ⟨6, by decide⟩
  rw [wOpeningsAt_6] at hlv
  refine opening_of_chunks T wLeaves wAttempt.w (withdrawalOrd ⟨6, by decide⟩)
    wAffine wFold0 wFold1
    (1125595044 : M) (1078951564 : M) (1005471253 : M) (772925694 : M)
    (1921751284 : M) (1456265301 : M) (1438110339 : M) (845965418 : M) (1953614432 : M) (1360616816 : M)
    wCsA_6 wCsB_6 wCsF_6 wOpenS1_6 wOpenS2_6 wOpenSF_6 wRV_6
    hlv.1 hlv.2.1 hlv.2.2
    (by simp [wCsA_6, chunksBytes, Blob.Sized_size])
    (by simp [wCsB_6, chunksBytes, Blob.Sized_size])
    (by simp [wCsF_6, chunksBytes, Blob.Sized_size])
    (fun k => congrFun wW_affineBatch k) wW_fold0 wW_fold1
    wGeom_6.1 (by decide) (by decide)
    wGeom_6.2.1 wGeom_6.2.2.1 wGeom_6.2.2.2.1
    (by decide) (by decide) (by decide)
    (by decide) (by decide)

#print axioms wOpen_0
#print axioms wOpen_6
end V2Model.B3Replay
