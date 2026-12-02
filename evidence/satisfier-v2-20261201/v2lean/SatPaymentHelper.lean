import SatEndpointReads0
import SatEndpointReads1
import SatEndpointReads2
import SatEndpointReads3
import SatHelperCore
import SatListCertificate

noncomputable section
open scoped BigOperators
namespace PTOP.Satisfier.CopyReadback
open PTOP.Satisfier PTOP.Satisfier.Payment
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
attribute [local irreducible] pre

def Agree (l : R0P.CopyLink) : Prop :=
  R0P.copyLinkWeight (K := F) l 9 .privateTransfer = 0 ∨
  R0P.copyProducerTuple (fun l r => pre l (PTOP.TraceModelP.physicalRow r)) l =
  R0P.copyConsumerTuple (fun l r => pre l (PTOP.TraceModelP.physicalRow r)) l

def link0 : R0P.CopyLink := ⟨1124073472,0,0,⟨27,0,0⟩,⟨32,0,0⟩⟩
theorem link0_agree : Agree link0 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073472 : Nat) : F),t))
    (endpoint27_0.trans endpoint32_0.symm)

def link1 : R0P.CopyLink := ⟨1124073473,0,0,⟨43,0,0⟩,⟨48,0,0⟩⟩
theorem link1_agree : Agree link1 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073473 : Nat) : F),t))
    (endpoint43_0.trans endpoint48_0.symm)

def link2 : R0P.CopyLink := ⟨1124073474,0,0,⟨411,0,0⟩,⟨416,0,0⟩⟩
theorem link2_agree : Agree link2 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073474 : Nat) : F),t))
    (endpoint411_0.trans endpoint416_0.symm)

def link3 : R0P.CopyLink := ⟨1124073475,1,0,⟨443,0,0⟩,⟨448,0,0⟩⟩
theorem link3_agree : Agree link3 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073475 : Nat) : F),t))
    (endpoint443_0.trans endpoint448_0.symm)

def link4 : R0P.CopyLink := ⟨1124073476,1,0,⟨459,0,0⟩,⟨464,0,0⟩⟩
theorem link4_agree : Agree link4 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073476 : Nat) : F),t))
    (endpoint459_0.trans endpoint464_0.symm)

def link5 : R0P.CopyLink := ⟨1124073477,0,0,⟨491,0,0⟩,⟨496,0,0⟩⟩
theorem link5_agree : Agree link5 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073477 : Nat) : F),t))
    (endpoint491_0.trans endpoint496_0.symm)

def link6 : R0P.CopyLink := ⟨1124073478,0,0,⟨507,0,0⟩,⟨512,0,0⟩⟩
theorem link6_agree : Agree link6 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073478 : Nat) : F),t))
    (endpoint507_0.trans endpoint512_0.symm)

def link7 : R0P.CopyLink := ⟨1124073479,0,0,⟨11,0,1⟩,⟨28,0,1⟩⟩
theorem link7_agree : Agree link7 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073479 : Nat) : F),t))
    (endpoint11_1.trans endpoint28_1.symm)

def link8 : R0P.CopyLink := ⟨1124073480,0,0,⟨12,0,1⟩,⟨412,0,1⟩⟩
theorem link8_agree : Agree link8 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073480 : Nat) : F),t))
    (endpoint12_1.trans endpoint412_1.symm)

def link9 : R0P.CopyLink := ⟨1124073481,0,0,⟨44,0,2⟩,⟨428,0,3⟩⟩
theorem link9_agree : Agree link9 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073481 : Nat) : F),t))
    (endpoint44_2.trans endpoint428_3.symm)

def link10 : R0P.CopyLink := ⟨1124073482,0,0,⟨60,0,4⟩,⟨428,1,5⟩⟩
theorem link10_agree : Agree link10 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073482 : Nat) : F),t))
    (endpoint60_4.trans endpoint428_5.symm)

def link11 : R0P.CopyLink := ⟨1124073483,0,0,⟨44,1,6⟩,⟨1008,0,7⟩⟩
theorem link11_agree : Agree link11 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073483 : Nat) : F),t))
    (endpoint44_6.trans endpoint1008_7.symm)

def link12 : R0P.CopyLink := ⟨1124073484,1,0,⟨460,0,6⟩,⟨1010,0,7⟩⟩
theorem link12_agree : Agree link12 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073484 : Nat) : F),t))
    (endpoint460_6.trans endpoint1010_7.symm)

def link13 : R0P.CopyLink := ⟨1124073485,0,0,⟨508,0,6⟩,⟨1012,0,7⟩⟩
theorem link13_agree : Agree link13 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073485 : Nat) : F),t))
    (endpoint508_6.trans endpoint1012_7.symm)

def link14 : R0P.CopyLink := ⟨1124073486,0,0,⟨1008,0,7⟩,⟨1014,0,6⟩⟩
theorem link14_agree : Agree link14 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073486 : Nat) : F),t))
    (endpoint1008_7.trans endpoint1014_6.symm)

def link15 : R0P.CopyLink := ⟨1124073487,0,0,⟨1010,0,7⟩,⟨1014,1,8⟩⟩
theorem link15_agree : Agree link15 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073487 : Nat) : F),t))
    (endpoint1010_7.trans endpoint1014_8.symm)

def link16 : R0P.CopyLink := ⟨1124073488,0,0,⟨1012,0,7⟩,⟨1015,0,8⟩⟩
theorem link16_agree : Agree link16 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073488 : Nat) : F),t))
    (endpoint1012_7.trans endpoint1015_8.symm)

def link17 : R0P.CopyLink := ⟨1124073489,0,0,⟨1014,0,9⟩,⟨1015,1,6⟩⟩
theorem link17_agree : Agree link17 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073489 : Nat) : F),t))
    (endpoint1014_9.trans endpoint1015_6.symm)

def link18 : R0P.CopyLink := ⟨1124073490,0,0,⟨64,0,10⟩,⟨1017,0,11⟩⟩
theorem link18_agree : Agree link18 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073490 : Nat) : F),t))
    (endpoint64_10.trans endpoint1017_11.symm)

def link19 : R0P.CopyLink := ⟨1124073491,0,0,⟨913,0,6⟩,⟨1017,1,7⟩⟩
theorem link19_agree : Agree link19 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073491 : Nat) : F),t))
    (endpoint913_6.trans endpoint1017_7.symm)

def link20 : R0P.CopyLink := ⟨1124073492,1,0,⟨523,0,1⟩,⟨1018,0,11⟩⟩
theorem link20_agree : Agree link20 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073492 : Nat) : F),t))
    (endpoint523_1.trans endpoint1018_11.symm)

def link21 : R0P.CopyLink := ⟨1124073493,1,0,⟨475,0,1⟩,⟨540,0,1⟩⟩
theorem link21_agree : Agree link21 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073493 : Nat) : F),t))
    (endpoint475_1.trans endpoint540_1.symm)

def link22 : R0P.CopyLink := ⟨1124073494,2,0,⟨523,1,1⟩,⟨540,1,1⟩⟩
theorem link22_agree : Agree link22 := by
  left
  simp [R0P.copyLinkWeight,link22]

def link23 : R0P.CopyLink := ⟨1124073495,0,0,⟨1018,0,11⟩,⟨528,0,10⟩⟩
theorem link23_agree : Agree link23 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073495 : Nat) : F),t))
    (endpoint1018_11.trans endpoint528_10.symm)

def link24 : R0P.CopyLink := ⟨1124073496,3,0,⟨539,0,1⟩,⟨556,0,1⟩⟩
theorem link24_agree : Agree link24 := by
  left
  simp [R0P.copyLinkWeight,link24]

def link25 : R0P.CopyLink := ⟨1124073497,4,0,⟨539,1,1⟩,⟨544,0,10⟩⟩
theorem link25_agree : Agree link25 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073497 : Nat) : F),t))
    (endpoint539_1.trans endpoint544_10.symm)

def link26 : R0P.CopyLink := ⟨1124073498,3,1,⟨555,0,1⟩,⟨572,0,1⟩⟩
theorem link26_agree : Agree link26 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073498 : Nat) : F),t))
    (endpoint555_1.trans endpoint572_1.symm)

def link27 : R0P.CopyLink := ⟨1124073499,4,1,⟨555,1,1⟩,⟨560,0,10⟩⟩
theorem link27_agree : Agree link27 := by
  left
  simp [R0P.copyLinkWeight,link27]

def link28 : R0P.CopyLink := ⟨1124073500,3,2,⟨571,0,1⟩,⟨588,0,1⟩⟩
theorem link28_agree : Agree link28 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073500 : Nat) : F),t))
    (endpoint571_1.trans endpoint588_1.symm)

def link29 : R0P.CopyLink := ⟨1124073501,4,2,⟨571,1,1⟩,⟨576,0,10⟩⟩
theorem link29_agree : Agree link29 := by
  left
  simp [R0P.copyLinkWeight,link29]

def link30 : R0P.CopyLink := ⟨1124073502,3,3,⟨587,0,1⟩,⟨604,0,1⟩⟩
theorem link30_agree : Agree link30 := by
  left
  simp [R0P.copyLinkWeight,link30]

def link31 : R0P.CopyLink := ⟨1124073503,4,3,⟨587,1,1⟩,⟨592,0,10⟩⟩
theorem link31_agree : Agree link31 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073503 : Nat) : F),t))
    (endpoint587_1.trans endpoint592_10.symm)

def link32 : R0P.CopyLink := ⟨1124073504,3,4,⟨603,0,1⟩,⟨620,0,1⟩⟩
theorem link32_agree : Agree link32 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073504 : Nat) : F),t))
    (endpoint603_1.trans endpoint620_1.symm)

def link33 : R0P.CopyLink := ⟨1124073505,4,4,⟨603,1,1⟩,⟨608,0,10⟩⟩
theorem link33_agree : Agree link33 := by
  left
  simp [R0P.copyLinkWeight,link33]

def link34 : R0P.CopyLink := ⟨1124073506,3,5,⟨619,0,1⟩,⟨636,0,1⟩⟩
theorem link34_agree : Agree link34 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073506 : Nat) : F),t))
    (endpoint619_1.trans endpoint636_1.symm)

def link35 : R0P.CopyLink := ⟨1124073507,4,5,⟨619,1,1⟩,⟨624,0,10⟩⟩
theorem link35_agree : Agree link35 := by
  left
  simp [R0P.copyLinkWeight,link35]

def link36 : R0P.CopyLink := ⟨1124073508,3,6,⟨635,0,1⟩,⟨652,0,1⟩⟩
theorem link36_agree : Agree link36 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073508 : Nat) : F),t))
    (endpoint635_1.trans endpoint652_1.symm)

def link37 : R0P.CopyLink := ⟨1124073509,4,6,⟨635,1,1⟩,⟨640,0,10⟩⟩
theorem link37_agree : Agree link37 := by
  left
  simp [R0P.copyLinkWeight,link37]

def link38 : R0P.CopyLink := ⟨1124073510,3,7,⟨651,0,1⟩,⟨668,0,1⟩⟩
theorem link38_agree : Agree link38 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073510 : Nat) : F),t))
    (endpoint651_1.trans endpoint668_1.symm)

def link39 : R0P.CopyLink := ⟨1124073511,4,7,⟨651,1,1⟩,⟨656,0,10⟩⟩
theorem link39_agree : Agree link39 := by
  left
  simp [R0P.copyLinkWeight,link39]

def link40 : R0P.CopyLink := ⟨1124073512,3,8,⟨667,0,1⟩,⟨684,0,1⟩⟩
theorem link40_agree : Agree link40 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073512 : Nat) : F),t))
    (endpoint667_1.trans endpoint684_1.symm)

def link41 : R0P.CopyLink := ⟨1124073513,4,8,⟨667,1,1⟩,⟨672,0,10⟩⟩
theorem link41_agree : Agree link41 := by
  left
  simp [R0P.copyLinkWeight,link41]

def link42 : R0P.CopyLink := ⟨1124073514,3,9,⟨683,0,1⟩,⟨700,0,1⟩⟩
theorem link42_agree : Agree link42 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073514 : Nat) : F),t))
    (endpoint683_1.trans endpoint700_1.symm)

def link43 : R0P.CopyLink := ⟨1124073515,4,9,⟨683,1,1⟩,⟨688,0,10⟩⟩
theorem link43_agree : Agree link43 := by
  left
  simp [R0P.copyLinkWeight,link43]

def link44 : R0P.CopyLink := ⟨1124073516,3,10,⟨699,0,1⟩,⟨716,0,1⟩⟩
theorem link44_agree : Agree link44 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073516 : Nat) : F),t))
    (endpoint699_1.trans endpoint716_1.symm)

def link45 : R0P.CopyLink := ⟨1124073517,4,10,⟨699,1,1⟩,⟨704,0,10⟩⟩
theorem link45_agree : Agree link45 := by
  left
  simp [R0P.copyLinkWeight,link45]

def link46 : R0P.CopyLink := ⟨1124073518,3,11,⟨715,0,1⟩,⟨732,0,1⟩⟩
theorem link46_agree : Agree link46 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073518 : Nat) : F),t))
    (endpoint715_1.trans endpoint732_1.symm)

def link47 : R0P.CopyLink := ⟨1124073519,4,11,⟨715,1,1⟩,⟨720,0,10⟩⟩
theorem link47_agree : Agree link47 := by
  left
  simp [R0P.copyLinkWeight,link47]

def link48 : R0P.CopyLink := ⟨1124073520,3,12,⟨731,0,1⟩,⟨748,0,1⟩⟩
theorem link48_agree : Agree link48 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073520 : Nat) : F),t))
    (endpoint731_1.trans endpoint748_1.symm)

def link49 : R0P.CopyLink := ⟨1124073521,4,12,⟨731,1,1⟩,⟨736,0,10⟩⟩
theorem link49_agree : Agree link49 := by
  left
  simp [R0P.copyLinkWeight,link49]

def link50 : R0P.CopyLink := ⟨1124073522,3,13,⟨747,0,1⟩,⟨764,0,1⟩⟩
theorem link50_agree : Agree link50 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073522 : Nat) : F),t))
    (endpoint747_1.trans endpoint764_1.symm)

def link51 : R0P.CopyLink := ⟨1124073523,4,13,⟨747,1,1⟩,⟨752,0,10⟩⟩
theorem link51_agree : Agree link51 := by
  left
  simp [R0P.copyLinkWeight,link51]

def link52 : R0P.CopyLink := ⟨1124073524,3,14,⟨763,0,1⟩,⟨780,0,1⟩⟩
theorem link52_agree : Agree link52 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073524 : Nat) : F),t))
    (endpoint763_1.trans endpoint780_1.symm)

def link53 : R0P.CopyLink := ⟨1124073525,4,14,⟨763,1,1⟩,⟨768,0,10⟩⟩
theorem link53_agree : Agree link53 := by
  left
  simp [R0P.copyLinkWeight,link53]

def link54 : R0P.CopyLink := ⟨1124073526,3,15,⟨779,0,1⟩,⟨796,0,1⟩⟩
theorem link54_agree : Agree link54 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073526 : Nat) : F),t))
    (endpoint779_1.trans endpoint796_1.symm)

def link55 : R0P.CopyLink := ⟨1124073527,4,15,⟨779,1,1⟩,⟨784,0,10⟩⟩
theorem link55_agree : Agree link55 := by
  left
  simp [R0P.copyLinkWeight,link55]

def link56 : R0P.CopyLink := ⟨1124073528,3,16,⟨795,0,1⟩,⟨812,0,1⟩⟩
theorem link56_agree : Agree link56 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073528 : Nat) : F),t))
    (endpoint795_1.trans endpoint812_1.symm)

def link57 : R0P.CopyLink := ⟨1124073529,4,16,⟨795,1,1⟩,⟨800,0,10⟩⟩
theorem link57_agree : Agree link57 := by
  left
  simp [R0P.copyLinkWeight,link57]

def link58 : R0P.CopyLink := ⟨1124073530,3,17,⟨811,0,1⟩,⟨828,0,1⟩⟩
theorem link58_agree : Agree link58 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073530 : Nat) : F),t))
    (endpoint811_1.trans endpoint828_1.symm)

def link59 : R0P.CopyLink := ⟨1124073531,4,17,⟨811,1,1⟩,⟨816,0,10⟩⟩
theorem link59_agree : Agree link59 := by
  left
  simp [R0P.copyLinkWeight,link59]

def link60 : R0P.CopyLink := ⟨1124073532,3,18,⟨827,0,1⟩,⟨844,0,1⟩⟩
theorem link60_agree : Agree link60 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073532 : Nat) : F),t))
    (endpoint827_1.trans endpoint844_1.symm)

def link61 : R0P.CopyLink := ⟨1124073533,4,18,⟨827,1,1⟩,⟨832,0,10⟩⟩
theorem link61_agree : Agree link61 := by
  left
  simp [R0P.copyLinkWeight,link61]

def link62 : R0P.CopyLink := ⟨1124073534,3,19,⟨843,0,1⟩,⟨860,0,1⟩⟩
theorem link62_agree : Agree link62 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073534 : Nat) : F),t))
    (endpoint843_1.trans endpoint860_1.symm)

def link63 : R0P.CopyLink := ⟨1124073535,4,19,⟨843,1,1⟩,⟨848,0,10⟩⟩
theorem link63_agree : Agree link63 := by
  left
  simp [R0P.copyLinkWeight,link63]

def link64 : R0P.CopyLink := ⟨1124073536,0,0,⟨59,0,1⟩,⟨913,0,12⟩⟩
theorem link64_agree : Agree link64 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073536 : Nat) : F),t))
    (endpoint59_1.trans endpoint913_12.symm)

def link65 : R0P.CopyLink := ⟨1124073537,0,0,⟨914,0,1⟩,⟨76,0,1⟩⟩
theorem link65_agree : Agree link65 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073537 : Nat) : F),t))
    (endpoint914_1.trans endpoint76_1.symm)

def link66 : R0P.CopyLink := ⟨1124073538,0,0,⟨914,1,13⟩,⟨64,0,10⟩⟩
theorem link66_agree : Agree link66 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073538 : Nat) : F),t))
    (endpoint914_13.trans endpoint64_10.symm)

def link67 : R0P.CopyLink := ⟨1124073539,0,0,⟨75,0,1⟩,⟨917,0,12⟩⟩
theorem link67_agree : Agree link67 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073539 : Nat) : F),t))
    (endpoint75_1.trans endpoint917_12.symm)

def link68 : R0P.CopyLink := ⟨1124073540,0,0,⟨918,0,1⟩,⟨92,0,1⟩⟩
theorem link68_agree : Agree link68 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073540 : Nat) : F),t))
    (endpoint918_1.trans endpoint92_1.symm)

def link69 : R0P.CopyLink := ⟨1124073541,0,0,⟨918,1,13⟩,⟨80,0,10⟩⟩
theorem link69_agree : Agree link69 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073541 : Nat) : F),t))
    (endpoint918_13.trans endpoint80_10.symm)

def link70 : R0P.CopyLink := ⟨1124073542,0,0,⟨91,0,1⟩,⟨921,0,12⟩⟩
theorem link70_agree : Agree link70 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073542 : Nat) : F),t))
    (endpoint91_1.trans endpoint921_12.symm)

def link71 : R0P.CopyLink := ⟨1124073543,0,0,⟨922,0,1⟩,⟨108,0,1⟩⟩
theorem link71_agree : Agree link71 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073543 : Nat) : F),t))
    (endpoint922_1.trans endpoint108_1.symm)

def link72 : R0P.CopyLink := ⟨1124073544,0,0,⟨922,1,13⟩,⟨96,0,10⟩⟩
theorem link72_agree : Agree link72 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073544 : Nat) : F),t))
    (endpoint922_13.trans endpoint96_10.symm)

def link73 : R0P.CopyLink := ⟨1124073545,0,0,⟨107,0,1⟩,⟨925,0,12⟩⟩
theorem link73_agree : Agree link73 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073545 : Nat) : F),t))
    (endpoint107_1.trans endpoint925_12.symm)

def link74 : R0P.CopyLink := ⟨1124073546,0,0,⟨926,0,1⟩,⟨124,0,1⟩⟩
theorem link74_agree : Agree link74 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073546 : Nat) : F),t))
    (endpoint926_1.trans endpoint124_1.symm)

def link75 : R0P.CopyLink := ⟨1124073547,0,0,⟨926,1,13⟩,⟨112,0,10⟩⟩
theorem link75_agree : Agree link75 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073547 : Nat) : F),t))
    (endpoint926_13.trans endpoint112_10.symm)

def link76 : R0P.CopyLink := ⟨1124073548,0,0,⟨123,0,1⟩,⟨929,0,12⟩⟩
theorem link76_agree : Agree link76 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073548 : Nat) : F),t))
    (endpoint123_1.trans endpoint929_12.symm)

def link77 : R0P.CopyLink := ⟨1124073549,0,0,⟨930,0,1⟩,⟨140,0,1⟩⟩
theorem link77_agree : Agree link77 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073549 : Nat) : F),t))
    (endpoint930_1.trans endpoint140_1.symm)

def link78 : R0P.CopyLink := ⟨1124073550,0,0,⟨930,1,13⟩,⟨128,0,10⟩⟩
theorem link78_agree : Agree link78 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073550 : Nat) : F),t))
    (endpoint930_13.trans endpoint128_10.symm)

def link79 : R0P.CopyLink := ⟨1124073551,0,0,⟨139,0,1⟩,⟨933,0,12⟩⟩
theorem link79_agree : Agree link79 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073551 : Nat) : F),t))
    (endpoint139_1.trans endpoint933_12.symm)

def link80 : R0P.CopyLink := ⟨1124073552,0,0,⟨934,0,1⟩,⟨156,0,1⟩⟩
theorem link80_agree : Agree link80 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073552 : Nat) : F),t))
    (endpoint934_1.trans endpoint156_1.symm)

def link81 : R0P.CopyLink := ⟨1124073553,0,0,⟨934,1,13⟩,⟨144,0,10⟩⟩
theorem link81_agree : Agree link81 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073553 : Nat) : F),t))
    (endpoint934_13.trans endpoint144_10.symm)

def link82 : R0P.CopyLink := ⟨1124073554,0,0,⟨155,0,1⟩,⟨937,0,12⟩⟩
theorem link82_agree : Agree link82 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073554 : Nat) : F),t))
    (endpoint155_1.trans endpoint937_12.symm)

def link83 : R0P.CopyLink := ⟨1124073555,0,0,⟨938,0,1⟩,⟨172,0,1⟩⟩
theorem link83_agree : Agree link83 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073555 : Nat) : F),t))
    (endpoint938_1.trans endpoint172_1.symm)

def link84 : R0P.CopyLink := ⟨1124073556,0,0,⟨938,1,13⟩,⟨160,0,10⟩⟩
theorem link84_agree : Agree link84 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073556 : Nat) : F),t))
    (endpoint938_13.trans endpoint160_10.symm)

def link85 : R0P.CopyLink := ⟨1124073557,0,0,⟨171,0,1⟩,⟨941,0,12⟩⟩
theorem link85_agree : Agree link85 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073557 : Nat) : F),t))
    (endpoint171_1.trans endpoint941_12.symm)

def link86 : R0P.CopyLink := ⟨1124073558,0,0,⟨942,0,1⟩,⟨188,0,1⟩⟩
theorem link86_agree : Agree link86 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073558 : Nat) : F),t))
    (endpoint942_1.trans endpoint188_1.symm)

def link87 : R0P.CopyLink := ⟨1124073559,0,0,⟨942,1,13⟩,⟨176,0,10⟩⟩
theorem link87_agree : Agree link87 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073559 : Nat) : F),t))
    (endpoint942_13.trans endpoint176_10.symm)

def link88 : R0P.CopyLink := ⟨1124073560,0,0,⟨187,0,1⟩,⟨945,0,12⟩⟩
theorem link88_agree : Agree link88 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073560 : Nat) : F),t))
    (endpoint187_1.trans endpoint945_12.symm)

def link89 : R0P.CopyLink := ⟨1124073561,0,0,⟨946,0,1⟩,⟨204,0,1⟩⟩
theorem link89_agree : Agree link89 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073561 : Nat) : F),t))
    (endpoint946_1.trans endpoint204_1.symm)

def link90 : R0P.CopyLink := ⟨1124073562,0,0,⟨946,1,13⟩,⟨192,0,10⟩⟩
theorem link90_agree : Agree link90 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073562 : Nat) : F),t))
    (endpoint946_13.trans endpoint192_10.symm)

def link91 : R0P.CopyLink := ⟨1124073563,0,0,⟨203,0,1⟩,⟨949,0,12⟩⟩
theorem link91_agree : Agree link91 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073563 : Nat) : F),t))
    (endpoint203_1.trans endpoint949_12.symm)

def link92 : R0P.CopyLink := ⟨1124073564,0,0,⟨950,0,1⟩,⟨220,0,1⟩⟩
theorem link92_agree : Agree link92 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073564 : Nat) : F),t))
    (endpoint950_1.trans endpoint220_1.symm)

def link93 : R0P.CopyLink := ⟨1124073565,0,0,⟨950,1,13⟩,⟨208,0,10⟩⟩
theorem link93_agree : Agree link93 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073565 : Nat) : F),t))
    (endpoint950_13.trans endpoint208_10.symm)

def link94 : R0P.CopyLink := ⟨1124073566,0,0,⟨219,0,1⟩,⟨953,0,12⟩⟩
theorem link94_agree : Agree link94 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073566 : Nat) : F),t))
    (endpoint219_1.trans endpoint953_12.symm)

def link95 : R0P.CopyLink := ⟨1124073567,0,0,⟨954,0,1⟩,⟨236,0,1⟩⟩
theorem link95_agree : Agree link95 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073567 : Nat) : F),t))
    (endpoint954_1.trans endpoint236_1.symm)

def link96 : R0P.CopyLink := ⟨1124073568,0,0,⟨954,1,13⟩,⟨224,0,10⟩⟩
theorem link96_agree : Agree link96 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073568 : Nat) : F),t))
    (endpoint954_13.trans endpoint224_10.symm)

def link97 : R0P.CopyLink := ⟨1124073569,0,0,⟨235,0,1⟩,⟨957,0,12⟩⟩
theorem link97_agree : Agree link97 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073569 : Nat) : F),t))
    (endpoint235_1.trans endpoint957_12.symm)

def link98 : R0P.CopyLink := ⟨1124073570,0,0,⟨958,0,1⟩,⟨252,0,1⟩⟩
theorem link98_agree : Agree link98 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073570 : Nat) : F),t))
    (endpoint958_1.trans endpoint252_1.symm)

def link99 : R0P.CopyLink := ⟨1124073571,0,0,⟨958,1,13⟩,⟨240,0,10⟩⟩
theorem link99_agree : Agree link99 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073571 : Nat) : F),t))
    (endpoint958_13.trans endpoint240_10.symm)

def link100 : R0P.CopyLink := ⟨1124073572,0,0,⟨251,0,1⟩,⟨961,0,12⟩⟩
theorem link100_agree : Agree link100 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073572 : Nat) : F),t))
    (endpoint251_1.trans endpoint961_12.symm)

def link101 : R0P.CopyLink := ⟨1124073573,0,0,⟨962,0,1⟩,⟨268,0,1⟩⟩
theorem link101_agree : Agree link101 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073573 : Nat) : F),t))
    (endpoint962_1.trans endpoint268_1.symm)

def link102 : R0P.CopyLink := ⟨1124073574,0,0,⟨962,1,13⟩,⟨256,0,10⟩⟩
theorem link102_agree : Agree link102 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073574 : Nat) : F),t))
    (endpoint962_13.trans endpoint256_10.symm)

def link103 : R0P.CopyLink := ⟨1124073575,0,0,⟨267,0,1⟩,⟨965,0,12⟩⟩
theorem link103_agree : Agree link103 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073575 : Nat) : F),t))
    (endpoint267_1.trans endpoint965_12.symm)

def link104 : R0P.CopyLink := ⟨1124073576,0,0,⟨966,0,1⟩,⟨284,0,1⟩⟩
theorem link104_agree : Agree link104 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073576 : Nat) : F),t))
    (endpoint966_1.trans endpoint284_1.symm)

def link105 : R0P.CopyLink := ⟨1124073577,0,0,⟨966,1,13⟩,⟨272,0,10⟩⟩
theorem link105_agree : Agree link105 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073577 : Nat) : F),t))
    (endpoint966_13.trans endpoint272_10.symm)

def link106 : R0P.CopyLink := ⟨1124073578,0,0,⟨283,0,1⟩,⟨969,0,12⟩⟩
theorem link106_agree : Agree link106 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073578 : Nat) : F),t))
    (endpoint283_1.trans endpoint969_12.symm)

def link107 : R0P.CopyLink := ⟨1124073579,0,0,⟨970,0,1⟩,⟨300,0,1⟩⟩
theorem link107_agree : Agree link107 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073579 : Nat) : F),t))
    (endpoint970_1.trans endpoint300_1.symm)

def link108 : R0P.CopyLink := ⟨1124073580,0,0,⟨970,1,13⟩,⟨288,0,10⟩⟩
theorem link108_agree : Agree link108 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073580 : Nat) : F),t))
    (endpoint970_13.trans endpoint288_10.symm)

def link109 : R0P.CopyLink := ⟨1124073581,0,0,⟨299,0,1⟩,⟨973,0,12⟩⟩
theorem link109_agree : Agree link109 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073581 : Nat) : F),t))
    (endpoint299_1.trans endpoint973_12.symm)

def link110 : R0P.CopyLink := ⟨1124073582,0,0,⟨974,0,1⟩,⟨316,0,1⟩⟩
theorem link110_agree : Agree link110 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073582 : Nat) : F),t))
    (endpoint974_1.trans endpoint316_1.symm)

def link111 : R0P.CopyLink := ⟨1124073583,0,0,⟨974,1,13⟩,⟨304,0,10⟩⟩
theorem link111_agree : Agree link111 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073583 : Nat) : F),t))
    (endpoint974_13.trans endpoint304_10.symm)

def link112 : R0P.CopyLink := ⟨1124073584,0,0,⟨315,0,1⟩,⟨977,0,12⟩⟩
theorem link112_agree : Agree link112 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073584 : Nat) : F),t))
    (endpoint315_1.trans endpoint977_12.symm)

def link113 : R0P.CopyLink := ⟨1124073585,0,0,⟨978,0,1⟩,⟨332,0,1⟩⟩
theorem link113_agree : Agree link113 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073585 : Nat) : F),t))
    (endpoint978_1.trans endpoint332_1.symm)

def link114 : R0P.CopyLink := ⟨1124073586,0,0,⟨978,1,13⟩,⟨320,0,10⟩⟩
theorem link114_agree : Agree link114 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073586 : Nat) : F),t))
    (endpoint978_13.trans endpoint320_10.symm)

def link115 : R0P.CopyLink := ⟨1124073587,0,0,⟨331,0,1⟩,⟨981,0,12⟩⟩
theorem link115_agree : Agree link115 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073587 : Nat) : F),t))
    (endpoint331_1.trans endpoint981_12.symm)

def link116 : R0P.CopyLink := ⟨1124073588,0,0,⟨982,0,1⟩,⟨348,0,1⟩⟩
theorem link116_agree : Agree link116 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073588 : Nat) : F),t))
    (endpoint982_1.trans endpoint348_1.symm)

def link117 : R0P.CopyLink := ⟨1124073589,0,0,⟨982,1,13⟩,⟨336,0,10⟩⟩
theorem link117_agree : Agree link117 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073589 : Nat) : F),t))
    (endpoint982_13.trans endpoint336_10.symm)

def link118 : R0P.CopyLink := ⟨1124073590,0,0,⟨347,0,1⟩,⟨985,0,12⟩⟩
theorem link118_agree : Agree link118 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073590 : Nat) : F),t))
    (endpoint347_1.trans endpoint985_12.symm)

def link119 : R0P.CopyLink := ⟨1124073591,0,0,⟨986,0,1⟩,⟨364,0,1⟩⟩
theorem link119_agree : Agree link119 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073591 : Nat) : F),t))
    (endpoint986_1.trans endpoint364_1.symm)

def link120 : R0P.CopyLink := ⟨1124073592,0,0,⟨986,1,13⟩,⟨352,0,10⟩⟩
theorem link120_agree : Agree link120 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073592 : Nat) : F),t))
    (endpoint986_13.trans endpoint352_10.symm)

def link121 : R0P.CopyLink := ⟨1124073593,0,0,⟨363,0,1⟩,⟨989,0,12⟩⟩
theorem link121_agree : Agree link121 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073593 : Nat) : F),t))
    (endpoint363_1.trans endpoint989_12.symm)

def link122 : R0P.CopyLink := ⟨1124073594,0,0,⟨990,0,1⟩,⟨380,0,1⟩⟩
theorem link122_agree : Agree link122 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073594 : Nat) : F),t))
    (endpoint990_1.trans endpoint380_1.symm)

def link123 : R0P.CopyLink := ⟨1124073595,0,0,⟨990,1,13⟩,⟨368,0,10⟩⟩
theorem link123_agree : Agree link123 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073595 : Nat) : F),t))
    (endpoint990_13.trans endpoint368_10.symm)

def link124 : R0P.CopyLink := ⟨1124073596,0,0,⟨379,0,1⟩,⟨993,0,12⟩⟩
theorem link124_agree : Agree link124 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073596 : Nat) : F),t))
    (endpoint379_1.trans endpoint993_12.symm)

def link125 : R0P.CopyLink := ⟨1124073597,0,0,⟨994,0,1⟩,⟨396,0,1⟩⟩
theorem link125_agree : Agree link125 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073597 : Nat) : F),t))
    (endpoint994_1.trans endpoint396_1.symm)

def link126 : R0P.CopyLink := ⟨1124073598,0,0,⟨994,1,13⟩,⟨384,0,10⟩⟩
theorem link126_agree : Agree link126 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073598 : Nat) : F),t))
    (endpoint994_13.trans endpoint384_10.symm)

def link127 : R0P.CopyLink := ⟨1124073599,0,0,⟨395,0,1⟩,⟨997,0,12⟩⟩
theorem link127_agree : Agree link127 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073599 : Nat) : F),t))
    (endpoint395_1.trans endpoint997_12.symm)

def link128 : R0P.CopyLink := ⟨1124073600,0,0,⟨998,0,1⟩,⟨876,0,1⟩⟩
theorem link128_agree : Agree link128 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073600 : Nat) : F),t))
    (endpoint998_1.trans endpoint876_1.symm)

def link129 : R0P.CopyLink := ⟨1124073601,0,0,⟨998,1,13⟩,⟨864,0,10⟩⟩
theorem link129_agree : Agree link129 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073601 : Nat) : F),t))
    (endpoint998_13.trans endpoint864_10.symm)

def link130 : R0P.CopyLink := ⟨1124073602,0,0,⟨875,0,1⟩,⟨1001,0,12⟩⟩
theorem link130_agree : Agree link130 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073602 : Nat) : F),t))
    (endpoint875_1.trans endpoint1001_12.symm)

def link131 : R0P.CopyLink := ⟨1124073603,0,0,⟨1002,0,1⟩,⟨892,0,1⟩⟩
theorem link131_agree : Agree link131 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073603 : Nat) : F),t))
    (endpoint1002_1.trans endpoint892_1.symm)

def link132 : R0P.CopyLink := ⟨1124073604,0,0,⟨1002,1,13⟩,⟨880,0,10⟩⟩
theorem link132_agree : Agree link132 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073604 : Nat) : F),t))
    (endpoint1002_13.trans endpoint880_10.symm)

def link133 : R0P.CopyLink := ⟨1124073605,0,0,⟨891,0,1⟩,⟨1005,0,12⟩⟩
theorem link133_agree : Agree link133 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073605 : Nat) : F),t))
    (endpoint891_1.trans endpoint1005_12.symm)

def link134 : R0P.CopyLink := ⟨1124073606,0,0,⟨1006,0,1⟩,⟨908,0,1⟩⟩
theorem link134_agree : Agree link134 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073606 : Nat) : F),t))
    (endpoint1006_1.trans endpoint908_1.symm)

def link135 : R0P.CopyLink := ⟨1124073607,0,0,⟨1006,1,13⟩,⟨896,0,10⟩⟩
theorem link135_agree : Agree link135 := by
  right
  exact congrArg (fun t : Fin 16 → F => (((1124073607 : Nat) : F),t))
    (endpoint1006_13.trans endpoint896_10.symm)

theorem before_agree : ∀ l ∈ R0P.copyLinksBeforePositivity, Agree l := by
  change ∀ l ∈ [link0,link1,link2,link3,link4,link5,link6,link7,link8,link9,link10,link11,link12,link13], Agree l
  exact
    PTOP.Satisfier.ListCertificate.cons _ _ link0_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link1_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link2_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link3_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link4_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link5_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link6_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link7_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link8_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link9_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link10_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link11_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link12_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link13_agree (
    PTOP.Satisfier.ListCertificate.nil))))))))))))))

theorem positive_agree : ∀ l ∈ R0P.copyPositivityLinks, Agree l := by
  change ∀ l ∈ [link14,link15,link16,link17], Agree l
  exact
    PTOP.Satisfier.ListCertificate.cons _ _ link14_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link15_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link16_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link17_agree (
    PTOP.Satisfier.ListCertificate.nil))))

theorem after_agree : ∀ l ∈ R0P.copyLinksAfterPositivity, Agree l := by
  change ∀ l ∈ [link18,link19,link20,link21,link22,link23,link24,link25,link26,link27,link28,link29,link30,link31,link32,link33,link34,link35,link36,link37,link38,link39,link40,link41,link42,link43,link44,link45,link46,link47,link48,link49,link50,link51,link52,link53,link54,link55,link56,link57,link58,link59,link60,link61,link62,link63,link64,link65,link66,link67,link68,link69,link70,link71,link72,link73,link74,link75,link76,link77,link78,link79,link80,link81,link82,link83,link84,link85,link86,link87,link88,link89,link90,link91,link92,link93,link94,link95,link96,link97,link98,link99,link100,link101,link102,link103,link104,link105,link106,link107,link108,link109,link110,link111,link112,link113,link114,link115,link116,link117,link118,link119,link120,link121,link122,link123,link124,link125,link126,link127,link128,link129,link130,link131,link132,link133,link134,link135], Agree l
  exact
    PTOP.Satisfier.ListCertificate.cons _ _ link18_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link19_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link20_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link21_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link22_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link23_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link24_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link25_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link26_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link27_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link28_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link29_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link30_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link31_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link32_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link33_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link34_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link35_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link36_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link37_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link38_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link39_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link40_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link41_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link42_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link43_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link44_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link45_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link46_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link47_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link48_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link49_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link50_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link51_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link52_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link53_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link54_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link55_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link56_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link57_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link58_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link59_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link60_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link61_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link62_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link63_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link64_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link65_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link66_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link67_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link68_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link69_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link70_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link71_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link72_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link73_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link74_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link75_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link76_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link77_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link78_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link79_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link80_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link81_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link82_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link83_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link84_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link85_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link86_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link87_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link88_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link89_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link90_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link91_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link92_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link93_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link94_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link95_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link96_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link97_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link98_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link99_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link100_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link101_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link102_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link103_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link104_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link105_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link106_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link107_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link108_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link109_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link110_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link111_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link112_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link113_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link114_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link115_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link116_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link117_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link118_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link119_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link120_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link121_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link122_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link123_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link124_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link125_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link126_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link127_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link128_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link129_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link130_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link131_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link132_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link133_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link134_agree (
    PTOP.Satisfier.ListCertificate.cons _ _ link135_agree (
    PTOP.Satisfier.ListCertificate.nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem all_agree : ∀ l ∈ R0P.copyLinks, Agree l := by
  unfold R0P.copyLinks
  exact PTOP.Satisfier.ListCertificate.append _ _
    (PTOP.Satisfier.ListCertificate.append _ _ before_agree positive_agree) after_agree

/-- Exact helper-balance target premise at the unchanged real payment. -/
theorem helper_balance : ∀ lambda chi,
    PTOP.ComposeArithmetic23P.helperClear23 pre 9 .privateTransfer lambda chi →
    ∑ r, PTOP.TraceValidityP.helperR pre 9 .privateTransfer lambda chi r = 0 := by
  intro lambda chi _
  exact PTOP.Satisfier.Copy.helper_total_of_tuples pre 9 .privateTransfer all_agree lambda chi

#print axioms all_agree
#print axioms helper_balance
end PTOP.Satisfier.CopyReadback
end
