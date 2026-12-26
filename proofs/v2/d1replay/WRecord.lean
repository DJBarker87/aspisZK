import d1replay.RecordCore
import d1replay.Trace

/-!
# W producer schedule (`Steps`, `Recorded`, `script`, and `parseProof`)
-/

namespace V2Model.D1Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Concrete V2.Cost V2.Cost2
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096

private theorem wProdAt (i : Fin 380)
    (h : (transFn i).1[32]? ≠ some 1 ∨ 35 < (transFn i).1.length) :
    producerAt v2EquivF_comp tr (⟨i.val, by omega⟩ : Fin 2535) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hji
    have hjv : j.val < i.val := hji
    have hjlt : j.val < 380 := by have := i.isLt; omega
    rw [tr_input_trans ⟨j.val, hjlt⟩, tr_input_trans i]
    intro heq
    have := congrArg Fin.val (transKeyInj heq)
    dsimp at this; omega
  · rw [tr_input_trans i, tr_beforeRead_trans i]
    refine lookup_eq_none_of_forall_ne _ _ ?_
    intro p hp
    rw [mkRevTrace, List.mem_ofFn] at hp
    obtain ⟨j, rfl⟩ := hp
    intro heq
    have := congrArg Fin.val (transKeyInj heq)
    dsimp at this; omega
  · exact assignment_eq_none_of_route_none _ _ _
      (route_eq_none_of_drop32 _ _ _ _ _ (tr_entry_trans i) h)

private theorem wFindSlot_ne (i j : Test) (k n : ℕ) (a : Fin 2535) (d r : RO.Digest)
    (l : List (Fin 2535))
    (hk : Strict.key tr a = .ask j n (input tr a) d r)
    (hne : i ≠ j ∨ k ≠ n) :
    findSlot tr i k (a :: l) = findSlot tr i k l := by
  conv_lhs => unfold findSlot
  rw [hk]
  dsimp only
  rw [ite_eq_right]
  rintro ⟨rfl, rfl, _⟩
  exact hne.elim (fun h => h rfl) (fun h => h rfl)

private theorem wFindSlot_eq (i : Test) (k : ℕ) (a : Fin 2535) (d r : RO.Digest)
    (l : List (Fin 2535))
    (hk : Strict.key tr a = .ask i k (input tr a) d r) :
    findSlot tr i k (a :: l) = some ⟨a, d, r, l⟩ := by
  conv_lhs => unfold findSlot
  rw [hk]
  dsimp only
  rw [ite_eq_left ⟨rfl, rfl, rfl⟩]

def wLog_0 : List (Fin 2535) := []
def wLog_1 : List (Fin 2535) := ⟨190, by decide⟩ :: wLog_0
def wLog_2 : List (Fin 2535) := ⟨191, by decide⟩ :: wLog_1
def wLog_3 : List (Fin 2535) := ⟨193, by decide⟩ :: wLog_2
def wLog_4 : List (Fin 2535) := ⟨194, by decide⟩ :: wLog_3
def wLog_5 : List (Fin 2535) := ⟨196, by decide⟩ :: wLog_4
def wLog_6 : List (Fin 2535) := ⟨197, by decide⟩ :: wLog_5
def wLog_7 : List (Fin 2535) := ⟨199, by decide⟩ :: wLog_6
def wLog_8 : List (Fin 2535) := ⟨200, by decide⟩ :: wLog_7
def wLog_9 : List (Fin 2535) := ⟨202, by decide⟩ :: wLog_8
def wLog_10 : List (Fin 2535) := ⟨203, by decide⟩ :: wLog_9
def wLog_11 : List (Fin 2535) := ⟨205, by decide⟩ :: wLog_10
def wLog_12 : List (Fin 2535) := ⟨206, by decide⟩ :: wLog_11
def wLog_13 : List (Fin 2535) := ⟨208, by decide⟩ :: wLog_12
def wLog_14 : List (Fin 2535) := ⟨209, by decide⟩ :: wLog_13
def wLog_15 : List (Fin 2535) := ⟨211, by decide⟩ :: wLog_14
def wLog_16 : List (Fin 2535) := ⟨212, by decide⟩ :: wLog_15
def wLog_17 : List (Fin 2535) := ⟨214, by decide⟩ :: wLog_16
def wLog_18 : List (Fin 2535) := ⟨215, by decide⟩ :: wLog_17
def wLog_19 : List (Fin 2535) := ⟨217, by decide⟩ :: wLog_18
def wLog_20 : List (Fin 2535) := ⟨218, by decide⟩ :: wLog_19
def wLog_21 : List (Fin 2535) := ⟨220, by decide⟩ :: wLog_20
def wLog_22 : List (Fin 2535) := ⟨221, by decide⟩ :: wLog_21
def wLog_23 : List (Fin 2535) := ⟨223, by decide⟩ :: wLog_22
def wLog_24 : List (Fin 2535) := ⟨224, by decide⟩ :: wLog_23
def wLog_25 : List (Fin 2535) := ⟨226, by decide⟩ :: wLog_24
def wLog_26 : List (Fin 2535) := ⟨227, by decide⟩ :: wLog_25
def wLog_27 : List (Fin 2535) := ⟨229, by decide⟩ :: wLog_26
def wLog_28 : List (Fin 2535) := ⟨230, by decide⟩ :: wLog_27
def wLog_29 : List (Fin 2535) := ⟨232, by decide⟩ :: wLog_28
def wLog_30 : List (Fin 2535) := ⟨233, by decide⟩ :: wLog_29
def wLog_31 : List (Fin 2535) := ⟨235, by decide⟩ :: wLog_30
def wLog_32 : List (Fin 2535) := ⟨236, by decide⟩ :: wLog_31
def wLog_33 : List (Fin 2535) := ⟨238, by decide⟩ :: wLog_32
def wLog_34 : List (Fin 2535) := ⟨239, by decide⟩ :: wLog_33
def wLog_35 : List (Fin 2535) := ⟨241, by decide⟩ :: wLog_34
def wLog_36 : List (Fin 2535) := ⟨242, by decide⟩ :: wLog_35
def wLog_37 : List (Fin 2535) := ⟨244, by decide⟩ :: wLog_36
def wLog_38 : List (Fin 2535) := ⟨245, by decide⟩ :: wLog_37
def wLog_39 : List (Fin 2535) := ⟨247, by decide⟩ :: wLog_38
def wLog_40 : List (Fin 2535) := ⟨248, by decide⟩ :: wLog_39
def wLog_41 : List (Fin 2535) := ⟨250, by decide⟩ :: wLog_40
def wLog_42 : List (Fin 2535) := ⟨251, by decide⟩ :: wLog_41
def wLog_43 : List (Fin 2535) := ⟨253, by decide⟩ :: wLog_42
def wLog_44 : List (Fin 2535) := ⟨254, by decide⟩ :: wLog_43
def wLog_45 : List (Fin 2535) := ⟨256, by decide⟩ :: wLog_44
def wLog_46 : List (Fin 2535) := ⟨257, by decide⟩ :: wLog_45
def wLog_47 : List (Fin 2535) := ⟨259, by decide⟩ :: wLog_46
def wLog_48 : List (Fin 2535) := ⟨260, by decide⟩ :: wLog_47
def wLog_49 : List (Fin 2535) := ⟨262, by decide⟩ :: wLog_48
def wLog_50 : List (Fin 2535) := ⟨263, by decide⟩ :: wLog_49
def wLog_51 : List (Fin 2535) := ⟨265, by decide⟩ :: wLog_50
def wLog_52 : List (Fin 2535) := ⟨266, by decide⟩ :: wLog_51
def wLog_53 : List (Fin 2535) := ⟨268, by decide⟩ :: wLog_52
def wLog_54 : List (Fin 2535) := ⟨269, by decide⟩ :: wLog_53
def wLog_55 : List (Fin 2535) := ⟨271, by decide⟩ :: wLog_54
def wLog_56 : List (Fin 2535) := ⟨272, by decide⟩ :: wLog_55
def wLog_57 : List (Fin 2535) := ⟨276, by decide⟩ :: wLog_56
def wLog_58 : List (Fin 2535) := ⟨277, by decide⟩ :: wLog_57
def wLog_59 : List (Fin 2535) := ⟨278, by decide⟩ :: wLog_58
def wLog_60 : List (Fin 2535) := ⟨337, by decide⟩ :: wLog_59
def wLog_61 : List (Fin 2535) := ⟨338, by decide⟩ :: wLog_60
def wLog_62 : List (Fin 2535) := ⟨340, by decide⟩ :: wLog_61
def wLog_63 : List (Fin 2535) := ⟨341, by decide⟩ :: wLog_62
def wLog_64 : List (Fin 2535) := ⟨344, by decide⟩ :: wLog_63
def wLog_65 : List (Fin 2535) := ⟨345, by decide⟩ :: wLog_64
def wLog_66 : List (Fin 2535) := ⟨348, by decide⟩ :: wLog_65
def wLog_67 : List (Fin 2535) := ⟨349, by decide⟩ :: wLog_66
def wLog_68 : List (Fin 2535) := ⟨351, by decide⟩ :: wLog_67
def wLog_69 : List (Fin 2535) := ⟨353, by decide⟩ :: wLog_68
def wLog_70 : List (Fin 2535) := ⟨355, by decide⟩ :: wLog_69
def wLog_71 : List (Fin 2535) := ⟨356, by decide⟩ :: wLog_70
def wLog_72 : List (Fin 2535) := ⟨358, by decide⟩ :: wLog_71
def wLog_73 : List (Fin 2535) := ⟨359, by decide⟩ :: wLog_72
def wLog_74 : List (Fin 2535) := ⟨361, by decide⟩ :: wLog_73
def wLog_75 : List (Fin 2535) := ⟨362, by decide⟩ :: wLog_74
def wLog_76 : List (Fin 2535) := ⟨364, by decide⟩ :: wLog_75
def wLog_77 : List (Fin 2535) := ⟨365, by decide⟩ :: wLog_76
def wLog_78 : List (Fin 2535) := ⟨367, by decide⟩ :: wLog_77
def wLog_79 : List (Fin 2535) := ⟨368, by decide⟩ :: wLog_78
def wLog_80 : List (Fin 2535) := ⟨370, by decide⟩ :: wLog_79
def wLog_81 : List (Fin 2535) := ⟨371, by decide⟩ :: wLog_80
def wLog_82 : List (Fin 2535) := ⟨373, by decide⟩ :: wLog_81
def wLog_83 : List (Fin 2535) := ⟨374, by decide⟩ :: wLog_82
def wLog_84 : List (Fin 2535) := ⟨376, by decide⟩ :: wLog_83
def wLog_85 : List (Fin 2535) := ⟨377, by decide⟩ :: wLog_84
def wLog_86 : List (Fin 2535) := ⟨379, by decide⟩ :: wLog_85
abbrev wLog : List (Fin 2535) := wLog_86

theorem wKey_0 : Strict.key tr (⟨190, by decide⟩ : Fin 2535) = .ask .copy 0 (input tr (⟨190, by decide⟩ : Fin 2535)) 0 wRoot1 := by
  rw [Strict.key, tr_input_trans ⟨190, by decide⟩]
  exact parse_init V2Model.D1Route.Linked.withdrawalStatement.data wRoot1 V2Model.D1Route.Linked.withdrawalStatement.size
private theorem wProd_0 : producerAt v2EquivF_comp tr (⟨190, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨190, by decide⟩ (Or.inr ?_)
  change (header ++ V2Model.D1Route.Linked.withdrawalStatement.data ++ octets wRoot1).length > 35
  rw [List.length_append, List.length_append, V2Model.D1Route.Linked.withdrawalStatement.size, octets_len]; decide
theorem wKey_1 : Strict.key tr (⟨191, by decide⟩ : Fin 2535) = .ask .copy 1 (input tr (⟨191, by decide⟩ : Fin 2535)) (transDig ⟨190, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨191, by decide⟩]
  have hlen : (octets (transDig ⟨190, by decide⟩) ++ ([(0 : UInt8), (160 + 0).toUInt8] ++ ([(0 : UInt8)] ++ le32 0) ++ wBody_0)).length = 39 := by
    change (octets (transDig ⟨190, by decide⟩) ++ wFrame_0).length = _
    rw [List.length_append, octets_len, wFrame_len_0]
  exact parse_framed_other (transDig ⟨190, by decide⟩) 0 [0] wBody_0 0
    (by decide) rfl (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem wProd_1 : producerAt v2EquivF_comp tr (⟨191, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨191, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨190, by decide⟩) ++ wFrame_0).length > 35
  rw [List.length_append, octets_len, wFrame_len_0]; decide
theorem wKey_2 : Strict.key tr (⟨193, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨193, by decide⟩ : Fin 2535)) (transDig ⟨191, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨193, by decide⟩]
  exact parse_short (transDig ⟨191, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_2 : producerAt v2EquivF_comp tr (⟨193, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨193, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨191, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_3 : Strict.key tr (⟨194, by decide⟩ : Fin 2535) = .ask .copy 2 (input tr (⟨194, by decide⟩ : Fin 2535)) (transDig ⟨193, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨194, by decide⟩]
  have hlen : (octets (transDig ⟨193, by decide⟩) ++ ([(0 : UInt8), (160 + 1).toUInt8] ++ ([(0 : UInt8)] ++ le32 0) ++ wBody_1)).length = 39 := by
    change (octets (transDig ⟨193, by decide⟩) ++ wFrame_1).length = _
    rw [List.length_append, octets_len, wFrame_len_1]
  exact parse_framed_other (transDig ⟨193, by decide⟩) 1 [0] wBody_1 0
    (by decide) rfl (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem wProd_3 : producerAt v2EquivF_comp tr (⟨194, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨194, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨193, by decide⟩) ++ wFrame_1).length > 35
  rw [List.length_append, octets_len, wFrame_len_1]; decide
theorem wKey_4 : Strict.key tr (⟨196, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨196, by decide⟩ : Fin 2535)) (transDig ⟨194, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨196, by decide⟩]
  exact parse_short (transDig ⟨194, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_4 : producerAt v2EquivF_comp tr (⟨196, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨196, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨194, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_5 : Strict.key tr (⟨197, by decide⟩ : Fin 2535) = .ask .copy 3 (input tr (⟨197, by decide⟩ : Fin 2535)) (transDig ⟨196, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨197, by decide⟩]
  have hlen : (octets (transDig ⟨196, by decide⟩) ++ ([(0 : UInt8), (160 + 2).toUInt8] ++ ([(0 : UInt8)] ++ le32 0) ++ wBody_2)).length = 39 := by
    change (octets (transDig ⟨196, by decide⟩) ++ wFrame_2).length = _
    rw [List.length_append, octets_len, wFrame_len_2]
  exact parse_framed_other (transDig ⟨196, by decide⟩) 2 [0] wBody_2 0
    (by decide) rfl (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem wProd_5 : producerAt v2EquivF_comp tr (⟨197, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨197, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨196, by decide⟩) ++ wFrame_2).length > 35
  rw [List.length_append, octets_len, wFrame_len_2]; decide
theorem wKey_6 : Strict.key tr (⟨199, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨199, by decide⟩ : Fin 2535)) (transDig ⟨197, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨199, by decide⟩]
  exact parse_short (transDig ⟨197, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_6 : producerAt v2EquivF_comp tr (⟨199, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨199, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨197, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_7 : Strict.key tr (⟨200, by decide⟩ : Fin 2535) = .ask .copy 4 (input tr (⟨200, by decide⟩ : Fin 2535)) (transDig ⟨199, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨200, by decide⟩]
  have hlen : (octets (transDig ⟨199, by decide⟩) ++ ([(0 : UInt8), (160 + 3).toUInt8] ++ ([(0 : UInt8)] ++ le32 0) ++ wBody_3)).length = 39 := by
    change (octets (transDig ⟨199, by decide⟩) ++ wFrame_3).length = _
    rw [List.length_append, octets_len, wFrame_len_3]
  exact parse_framed_other (transDig ⟨199, by decide⟩) 3 [0] wBody_3 0
    (by decide) rfl (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem wProd_7 : producerAt v2EquivF_comp tr (⟨200, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨200, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨199, by decide⟩) ++ wFrame_3).length > 35
  rw [List.length_append, octets_len, wFrame_len_3]; decide
theorem wKey_8 : Strict.key tr (⟨202, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨202, by decide⟩ : Fin 2535)) (transDig ⟨200, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨202, by decide⟩]
  exact parse_short (transDig ⟨200, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_8 : producerAt v2EquivF_comp tr (⟨202, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨202, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨200, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_9 : Strict.key tr (⟨203, by decide⟩ : Fin 2535) = .ask .theta 0 (input tr (⟨203, by decide⟩ : Fin 2535)) (transDig ⟨202, by decide⟩) wRoot2 := by
  rw [Strict.key, tr_input_trans ⟨203, by decide⟩]
  have hb4 : wBody_4 = octets wRoot2 := (octets_eq_packed wRoot2).symm
  change Exchange.parse (octets (transDig ⟨202, by decide⟩) ++ ([(0 : UInt8), (160 + 4).toUInt8] ++ ([(1 : UInt8)] ++ le32 32) ++ wBody_4)) = _
  rw [hb4]; exact parse_framed_4 (transDig ⟨202, by decide⟩) wRoot2
private theorem wProd_9 : producerAt v2EquivF_comp tr (⟨203, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨203, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨202, by decide⟩) ++ wFrame_4).length > 35
  rw [List.length_append, octets_len, wFrame_len_4]; decide
theorem wKey_10 : Strict.key tr (⟨205, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨205, by decide⟩ : Fin 2535)) (transDig ⟨203, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨205, by decide⟩]
  exact parse_short (transDig ⟨203, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_10 : producerAt v2EquivF_comp tr (⟨205, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨205, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨203, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_11 : Strict.key tr (⟨206, by decide⟩ : Fin 2535) = .ask .equality 0 (input tr (⟨206, by decide⟩ : Fin 2535)) (transDig ⟨205, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨206, by decide⟩]
  have hlen : (octets (transDig ⟨205, by decide⟩) ++ ([(0 : UInt8), (160 + 5).toUInt8] ++ ([(0 : UInt8)] ++ le32 0) ++ wBody_5)).length = 39 := by
    change (octets (transDig ⟨205, by decide⟩) ++ wFrame_5).length = _
    rw [List.length_append, octets_len, wFrame_len_5]
  exact parse_framed_other (transDig ⟨205, by decide⟩) 5 [0] wBody_5 0
    (by decide) rfl (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem wProd_11 : producerAt v2EquivF_comp tr (⟨206, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨206, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨205, by decide⟩) ++ wFrame_5).length > 35
  rw [List.length_append, octets_len, wFrame_len_5]; decide
theorem wKey_12 : Strict.key tr (⟨208, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨208, by decide⟩ : Fin 2535)) (transDig ⟨206, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨208, by decide⟩]
  exact parse_short (transDig ⟨206, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_12 : producerAt v2EquivF_comp tr (⟨208, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨208, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨206, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_13 : Strict.key tr (⟨209, by decide⟩ : Fin 2535) = .ask .equality 1 (input tr (⟨209, by decide⟩ : Fin 2535)) (transDig ⟨208, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨209, by decide⟩]
  have hlen : (octets (transDig ⟨208, by decide⟩) ++ ([(0 : UInt8), (160 + 6).toUInt8] ++ ([(0 : UInt8)] ++ le32 0) ++ wBody_6)).length = 39 := by
    change (octets (transDig ⟨208, by decide⟩) ++ wFrame_6).length = _
    rw [List.length_append, octets_len, wFrame_len_6]
  exact parse_framed_other (transDig ⟨208, by decide⟩) 6 [0] wBody_6 0
    (by decide) rfl (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem wProd_13 : producerAt v2EquivF_comp tr (⟨209, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨209, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨208, by decide⟩) ++ wFrame_6).length > 35
  rw [List.length_append, octets_len, wFrame_len_6]; decide
theorem wKey_14 : Strict.key tr (⟨211, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨211, by decide⟩ : Fin 2535)) (transDig ⟨209, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨211, by decide⟩]
  exact parse_short (transDig ⟨209, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_14 : producerAt v2EquivF_comp tr (⟨211, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨211, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨209, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_15 : Strict.key tr (⟨212, by decide⟩ : Fin 2535) = .ask .equality 2 (input tr (⟨212, by decide⟩ : Fin 2535)) (transDig ⟨211, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨212, by decide⟩]
  have hlen : (octets (transDig ⟨211, by decide⟩) ++ ([(0 : UInt8), (160 + 7).toUInt8] ++ ([(0 : UInt8)] ++ le32 0) ++ wBody_7)).length = 39 := by
    change (octets (transDig ⟨211, by decide⟩) ++ wFrame_7).length = _
    rw [List.length_append, octets_len, wFrame_len_7]
  exact parse_framed_other (transDig ⟨211, by decide⟩) 7 [0] wBody_7 0
    (by decide) rfl (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem wProd_15 : producerAt v2EquivF_comp tr (⟨212, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨212, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨211, by decide⟩) ++ wFrame_7).length > 35
  rw [List.length_append, octets_len, wFrame_len_7]; decide
theorem wKey_16 : Strict.key tr (⟨214, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨214, by decide⟩ : Fin 2535)) (transDig ⟨212, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨214, by decide⟩]
  exact parse_short (transDig ⟨212, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_16 : producerAt v2EquivF_comp tr (⟨214, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨214, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨212, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_17 : Strict.key tr (⟨215, by decide⟩ : Fin 2535) = .ask .equality 3 (input tr (⟨215, by decide⟩ : Fin 2535)) (transDig ⟨214, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨215, by decide⟩]
  have hlen : (octets (transDig ⟨214, by decide⟩) ++ ([(0 : UInt8), (160 + 8).toUInt8] ++ ([(0 : UInt8)] ++ le32 0) ++ wBody_8)).length = 39 := by
    change (octets (transDig ⟨214, by decide⟩) ++ wFrame_8).length = _
    rw [List.length_append, octets_len, wFrame_len_8]
  exact parse_framed_other (transDig ⟨214, by decide⟩) 8 [0] wBody_8 0
    (by decide) rfl (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem wProd_17 : producerAt v2EquivF_comp tr (⟨215, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨215, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨214, by decide⟩) ++ wFrame_8).length > 35
  rw [List.length_append, octets_len, wFrame_len_8]; decide
theorem wKey_18 : Strict.key tr (⟨217, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨217, by decide⟩ : Fin 2535)) (transDig ⟨215, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨217, by decide⟩]
  exact parse_short (transDig ⟨215, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_18 : producerAt v2EquivF_comp tr (⟨217, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨217, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨215, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_19 : Strict.key tr (⟨218, by decide⟩ : Fin 2535) = .ask .equality 4 (input tr (⟨218, by decide⟩ : Fin 2535)) (transDig ⟨217, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨218, by decide⟩]
  have hlen : (octets (transDig ⟨217, by decide⟩) ++ ([(0 : UInt8), (160 + 9).toUInt8] ++ ([(0 : UInt8)] ++ le32 0) ++ wBody_9)).length = 39 := by
    change (octets (transDig ⟨217, by decide⟩) ++ wFrame_9).length = _
    rw [List.length_append, octets_len, wFrame_len_9]
  exact parse_framed_other (transDig ⟨217, by decide⟩) 9 [0] wBody_9 0
    (by decide) rfl (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem wProd_19 : producerAt v2EquivF_comp tr (⟨218, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨218, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨217, by decide⟩) ++ wFrame_9).length > 35
  rw [List.length_append, octets_len, wFrame_len_9]; decide
theorem wKey_20 : Strict.key tr (⟨220, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨220, by decide⟩ : Fin 2535)) (transDig ⟨218, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨220, by decide⟩]
  exact parse_short (transDig ⟨218, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_20 : producerAt v2EquivF_comp tr (⟨220, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨220, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨218, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_21 : Strict.key tr (⟨221, by decide⟩ : Fin 2535) = .ask .equality 5 (input tr (⟨221, by decide⟩ : Fin 2535)) (transDig ⟨220, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨221, by decide⟩]
  have hlen : (octets (transDig ⟨220, by decide⟩) ++ ([(0 : UInt8), (160 + 10).toUInt8] ++ ([(0 : UInt8)] ++ le32 0) ++ wBody_10)).length = 39 := by
    change (octets (transDig ⟨220, by decide⟩) ++ wFrame_10).length = _
    rw [List.length_append, octets_len, wFrame_len_10]
  exact parse_framed_other (transDig ⟨220, by decide⟩) 10 [0] wBody_10 0
    (by decide) rfl (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem wProd_21 : producerAt v2EquivF_comp tr (⟨221, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨221, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨220, by decide⟩) ++ wFrame_10).length > 35
  rw [List.length_append, octets_len, wFrame_len_10]; decide
theorem wKey_22 : Strict.key tr (⟨223, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨223, by decide⟩ : Fin 2535)) (transDig ⟨221, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨223, by decide⟩]
  exact parse_short (transDig ⟨221, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_22 : producerAt v2EquivF_comp tr (⟨223, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨223, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨221, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_23 : Strict.key tr (⟨224, by decide⟩ : Fin 2535) = .ask .equality 6 (input tr (⟨224, by decide⟩ : Fin 2535)) (transDig ⟨223, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨224, by decide⟩]
  have hlen : (octets (transDig ⟨223, by decide⟩) ++ ([(0 : UInt8), (160 + 11).toUInt8] ++ ([(0 : UInt8)] ++ le32 0) ++ wBody_11)).length = 39 := by
    change (octets (transDig ⟨223, by decide⟩) ++ wFrame_11).length = _
    rw [List.length_append, octets_len, wFrame_len_11]
  exact parse_framed_other (transDig ⟨223, by decide⟩) 11 [0] wBody_11 0
    (by decide) rfl (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem wProd_23 : producerAt v2EquivF_comp tr (⟨224, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨224, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨223, by decide⟩) ++ wFrame_11).length > 35
  rw [List.length_append, octets_len, wFrame_len_11]; decide
theorem wKey_24 : Strict.key tr (⟨226, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨226, by decide⟩ : Fin 2535)) (transDig ⟨224, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨226, by decide⟩]
  exact parse_short (transDig ⟨224, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_24 : producerAt v2EquivF_comp tr (⟨226, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨226, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨224, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_25 : Strict.key tr (⟨227, by decide⟩ : Fin 2535) = .ask .equality 7 (input tr (⟨227, by decide⟩ : Fin 2535)) (transDig ⟨226, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨227, by decide⟩]
  have hlen : (octets (transDig ⟨226, by decide⟩) ++ ([(0 : UInt8), (160 + 12).toUInt8] ++ ([(0 : UInt8)] ++ le32 0) ++ wBody_12)).length = 39 := by
    change (octets (transDig ⟨226, by decide⟩) ++ wFrame_12).length = _
    rw [List.length_append, octets_len, wFrame_len_12]
  exact parse_framed_other (transDig ⟨226, by decide⟩) 12 [0] wBody_12 0
    (by decide) rfl (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem wProd_25 : producerAt v2EquivF_comp tr (⟨227, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨227, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨226, by decide⟩) ++ wFrame_12).length > 35
  rw [List.length_append, octets_len, wFrame_len_12]; decide
theorem wKey_26 : Strict.key tr (⟨229, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨229, by decide⟩ : Fin 2535)) (transDig ⟨227, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨229, by decide⟩]
  exact parse_short (transDig ⟨227, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_26 : producerAt v2EquivF_comp tr (⟨229, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨229, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨227, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_27 : Strict.key tr (⟨230, by decide⟩ : Fin 2535) = .ask .equality 8 (input tr (⟨230, by decide⟩ : Fin 2535)) (transDig ⟨229, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨230, by decide⟩]
  have hlen : (octets (transDig ⟨229, by decide⟩) ++ ([(0 : UInt8), (160 + 13).toUInt8] ++ ([(0 : UInt8)] ++ le32 0) ++ wBody_13)).length = 39 := by
    change (octets (transDig ⟨229, by decide⟩) ++ wFrame_13).length = _
    rw [List.length_append, octets_len, wFrame_len_13]
  exact parse_framed_other (transDig ⟨229, by decide⟩) 13 [0] wBody_13 0
    (by decide) rfl (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem wProd_27 : producerAt v2EquivF_comp tr (⟨230, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨230, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨229, by decide⟩) ++ wFrame_13).length > 35
  rw [List.length_append, octets_len, wFrame_len_13]; decide
theorem wKey_28 : Strict.key tr (⟨232, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨232, by decide⟩ : Fin 2535)) (transDig ⟨230, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨232, by decide⟩]
  exact parse_short (transDig ⟨230, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_28 : producerAt v2EquivF_comp tr (⟨232, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨232, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨230, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_29 : Strict.key tr (⟨233, by decide⟩ : Fin 2535) = .ask .equality 9 (input tr (⟨233, by decide⟩ : Fin 2535)) (transDig ⟨232, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨233, by decide⟩]
  have hlen : (octets (transDig ⟨232, by decide⟩) ++ ([(0 : UInt8), (160 + 14).toUInt8] ++ ([(0 : UInt8)] ++ le32 0) ++ wBody_14)).length = 39 := by
    change (octets (transDig ⟨232, by decide⟩) ++ wFrame_14).length = _
    rw [List.length_append, octets_len, wFrame_len_14]
  exact parse_framed_other (transDig ⟨232, by decide⟩) 14 [0] wBody_14 0
    (by decide) rfl (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem wProd_29 : producerAt v2EquivF_comp tr (⟨233, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨233, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨232, by decide⟩) ++ wFrame_14).length > 35
  rw [List.length_append, octets_len, wFrame_len_14]; decide
theorem wKey_30 : Strict.key tr (⟨235, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨235, by decide⟩ : Fin 2535)) (transDig ⟨233, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨235, by decide⟩]
  exact parse_short (transDig ⟨233, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_30 : producerAt v2EquivF_comp tr (⟨235, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨235, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨233, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_31 : Strict.key tr (⟨236, by decide⟩ : Fin 2535) = .ask .mu 0 (input tr (⟨236, by decide⟩ : Fin 2535)) (transDig ⟨235, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨236, by decide⟩]
  have hlen : (octets (transDig ⟨235, by decide⟩) ++ ([(0 : UInt8), (160 + 15).toUInt8] ++ ([(0 : UInt8)] ++ le32 0) ++ wBody_15)).length = 39 := by
    change (octets (transDig ⟨235, by decide⟩) ++ wFrame_15).length = _
    rw [List.length_append, octets_len, wFrame_len_15]
  exact parse_framed_other (transDig ⟨235, by decide⟩) 15 [0] wBody_15 0
    (by decide) rfl (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem wProd_31 : producerAt v2EquivF_comp tr (⟨236, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨236, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨235, by decide⟩) ++ wFrame_15).length > 35
  rw [List.length_append, octets_len, wFrame_len_15]; decide
theorem wKey_32 : Strict.key tr (⟨238, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨238, by decide⟩ : Fin 2535)) (transDig ⟨236, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨238, by decide⟩]
  exact parse_short (transDig ⟨236, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_32 : producerAt v2EquivF_comp tr (⟨238, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨238, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨236, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_33 : Strict.key tr (⟨239, by decide⟩ : Fin 2535) = .ask .eta 0 (input tr (⟨239, by decide⟩ : Fin 2535)) (transDig ⟨238, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨239, by decide⟩]
  have hlen : (octets (transDig ⟨238, by decide⟩) ++ ([(0 : UInt8), (160 + 16).toUInt8] ++ ([(2 : UInt8)] ++ le32 20) ++ wBody_16)).length = 59 := by
    change (octets (transDig ⟨238, by decide⟩) ++ wFrame_16).length = _
    rw [List.length_append, octets_len, wFrame_len_16]
  exact parse_framed_other (transDig ⟨238, by decide⟩) 16 [2] wBody_16 20
    (by decide) (by unfold wBody_16; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem wProd_33 : producerAt v2EquivF_comp tr (⟨239, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨239, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨238, by decide⟩) ++ wFrame_16).length > 35
  rw [List.length_append, octets_len, wFrame_len_16]; decide
theorem wKey_34 : Strict.key tr (⟨241, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨241, by decide⟩ : Fin 2535)) (transDig ⟨239, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨241, by decide⟩]
  exact parse_short (transDig ⟨239, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_34 : producerAt v2EquivF_comp tr (⟨241, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨241, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨239, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_35 : Strict.key tr (⟨242, by decide⟩ : Fin 2535) = .ask .masked 0 (input tr (⟨242, by decide⟩ : Fin 2535)) (transDig ⟨241, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨242, by decide⟩]
  have hlen : (octets (transDig ⟨241, by decide⟩) ++ ([(0 : UInt8), (160 + 17).toUInt8] ++ ([(2 : UInt8)] ++ le32 540) ++ wBody_17)).length = 579 := by
    change (octets (transDig ⟨241, by decide⟩) ++ wFrame_17).length = _
    rw [List.length_append, octets_len, wFrame_len_17]
  exact parse_framed_other (transDig ⟨241, by decide⟩) 17 [2] wBody_17 540
    (by decide) (by unfold wBody_17; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem wProd_35 : producerAt v2EquivF_comp tr (⟨242, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨242, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨241, by decide⟩) ++ wFrame_17).length > 35
  rw [List.length_append, octets_len, wFrame_len_17]; decide
theorem wKey_36 : Strict.key tr (⟨244, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨244, by decide⟩ : Fin 2535)) (transDig ⟨242, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨244, by decide⟩]
  exact parse_short (transDig ⟨242, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_36 : producerAt v2EquivF_comp tr (⟨244, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨244, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨242, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_37 : Strict.key tr (⟨245, by decide⟩ : Fin 2535) = .ask .masked 1 (input tr (⟨245, by decide⟩ : Fin 2535)) (transDig ⟨244, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨245, by decide⟩]
  have hlen : (octets (transDig ⟨244, by decide⟩) ++ ([(0 : UInt8), (160 + 18).toUInt8] ++ ([(2 : UInt8)] ++ le32 540) ++ wBody_18)).length = 579 := by
    change (octets (transDig ⟨244, by decide⟩) ++ wFrame_18).length = _
    rw [List.length_append, octets_len, wFrame_len_18]
  exact parse_framed_other (transDig ⟨244, by decide⟩) 18 [2] wBody_18 540
    (by decide) (by unfold wBody_18; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem wProd_37 : producerAt v2EquivF_comp tr (⟨245, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨245, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨244, by decide⟩) ++ wFrame_18).length > 35
  rw [List.length_append, octets_len, wFrame_len_18]; decide
theorem wKey_38 : Strict.key tr (⟨247, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨247, by decide⟩ : Fin 2535)) (transDig ⟨245, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨247, by decide⟩]
  exact parse_short (transDig ⟨245, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_38 : producerAt v2EquivF_comp tr (⟨247, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨247, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨245, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_39 : Strict.key tr (⟨248, by decide⟩ : Fin 2535) = .ask .masked 2 (input tr (⟨248, by decide⟩ : Fin 2535)) (transDig ⟨247, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨248, by decide⟩]
  have hlen : (octets (transDig ⟨247, by decide⟩) ++ ([(0 : UInt8), (160 + 19).toUInt8] ++ ([(2 : UInt8)] ++ le32 540) ++ wBody_19)).length = 579 := by
    change (octets (transDig ⟨247, by decide⟩) ++ wFrame_19).length = _
    rw [List.length_append, octets_len, wFrame_len_19]
  exact parse_framed_other (transDig ⟨247, by decide⟩) 19 [2] wBody_19 540
    (by decide) (by unfold wBody_19; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem wProd_39 : producerAt v2EquivF_comp tr (⟨248, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨248, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨247, by decide⟩) ++ wFrame_19).length > 35
  rw [List.length_append, octets_len, wFrame_len_19]; decide
theorem wKey_40 : Strict.key tr (⟨250, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨250, by decide⟩ : Fin 2535)) (transDig ⟨248, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨250, by decide⟩]
  exact parse_short (transDig ⟨248, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_40 : producerAt v2EquivF_comp tr (⟨250, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨250, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨248, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_41 : Strict.key tr (⟨251, by decide⟩ : Fin 2535) = .ask .masked 3 (input tr (⟨251, by decide⟩ : Fin 2535)) (transDig ⟨250, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨251, by decide⟩]
  have hlen : (octets (transDig ⟨250, by decide⟩) ++ ([(0 : UInt8), (160 + 20).toUInt8] ++ ([(2 : UInt8)] ++ le32 540) ++ wBody_20)).length = 579 := by
    change (octets (transDig ⟨250, by decide⟩) ++ wFrame_20).length = _
    rw [List.length_append, octets_len, wFrame_len_20]
  exact parse_framed_other (transDig ⟨250, by decide⟩) 20 [2] wBody_20 540
    (by decide) (by unfold wBody_20; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem wProd_41 : producerAt v2EquivF_comp tr (⟨251, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨251, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨250, by decide⟩) ++ wFrame_20).length > 35
  rw [List.length_append, octets_len, wFrame_len_20]; decide
theorem wKey_42 : Strict.key tr (⟨253, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨253, by decide⟩ : Fin 2535)) (transDig ⟨251, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨253, by decide⟩]
  exact parse_short (transDig ⟨251, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_42 : producerAt v2EquivF_comp tr (⟨253, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨253, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨251, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_43 : Strict.key tr (⟨254, by decide⟩ : Fin 2535) = .ask .masked 4 (input tr (⟨254, by decide⟩ : Fin 2535)) (transDig ⟨253, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨254, by decide⟩]
  have hlen : (octets (transDig ⟨253, by decide⟩) ++ ([(0 : UInt8), (160 + 21).toUInt8] ++ ([(2 : UInt8)] ++ le32 540) ++ wBody_21)).length = 579 := by
    change (octets (transDig ⟨253, by decide⟩) ++ wFrame_21).length = _
    rw [List.length_append, octets_len, wFrame_len_21]
  exact parse_framed_other (transDig ⟨253, by decide⟩) 21 [2] wBody_21 540
    (by decide) (by unfold wBody_21; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem wProd_43 : producerAt v2EquivF_comp tr (⟨254, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨254, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨253, by decide⟩) ++ wFrame_21).length > 35
  rw [List.length_append, octets_len, wFrame_len_21]; decide
theorem wKey_44 : Strict.key tr (⟨256, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨256, by decide⟩ : Fin 2535)) (transDig ⟨254, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨256, by decide⟩]
  exact parse_short (transDig ⟨254, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_44 : producerAt v2EquivF_comp tr (⟨256, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨256, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨254, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_45 : Strict.key tr (⟨257, by decide⟩ : Fin 2535) = .ask .masked 5 (input tr (⟨257, by decide⟩ : Fin 2535)) (transDig ⟨256, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨257, by decide⟩]
  have hlen : (octets (transDig ⟨256, by decide⟩) ++ ([(0 : UInt8), (160 + 22).toUInt8] ++ ([(2 : UInt8)] ++ le32 540) ++ wBody_22)).length = 579 := by
    change (octets (transDig ⟨256, by decide⟩) ++ wFrame_22).length = _
    rw [List.length_append, octets_len, wFrame_len_22]
  exact parse_framed_other (transDig ⟨256, by decide⟩) 22 [2] wBody_22 540
    (by decide) (by unfold wBody_22; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem wProd_45 : producerAt v2EquivF_comp tr (⟨257, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨257, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨256, by decide⟩) ++ wFrame_22).length > 35
  rw [List.length_append, octets_len, wFrame_len_22]; decide
theorem wKey_46 : Strict.key tr (⟨259, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨259, by decide⟩ : Fin 2535)) (transDig ⟨257, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨259, by decide⟩]
  exact parse_short (transDig ⟨257, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_46 : producerAt v2EquivF_comp tr (⟨259, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨259, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨257, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_47 : Strict.key tr (⟨260, by decide⟩ : Fin 2535) = .ask .masked 6 (input tr (⟨260, by decide⟩ : Fin 2535)) (transDig ⟨259, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨260, by decide⟩]
  have hlen : (octets (transDig ⟨259, by decide⟩) ++ ([(0 : UInt8), (160 + 23).toUInt8] ++ ([(2 : UInt8)] ++ le32 540) ++ wBody_23)).length = 579 := by
    change (octets (transDig ⟨259, by decide⟩) ++ wFrame_23).length = _
    rw [List.length_append, octets_len, wFrame_len_23]
  exact parse_framed_other (transDig ⟨259, by decide⟩) 23 [2] wBody_23 540
    (by decide) (by unfold wBody_23; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem wProd_47 : producerAt v2EquivF_comp tr (⟨260, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨260, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨259, by decide⟩) ++ wFrame_23).length > 35
  rw [List.length_append, octets_len, wFrame_len_23]; decide
theorem wKey_48 : Strict.key tr (⟨262, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨262, by decide⟩ : Fin 2535)) (transDig ⟨260, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨262, by decide⟩]
  exact parse_short (transDig ⟨260, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_48 : producerAt v2EquivF_comp tr (⟨262, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨262, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨260, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_49 : Strict.key tr (⟨263, by decide⟩ : Fin 2535) = .ask .masked 7 (input tr (⟨263, by decide⟩ : Fin 2535)) (transDig ⟨262, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨263, by decide⟩]
  have hlen : (octets (transDig ⟨262, by decide⟩) ++ ([(0 : UInt8), (160 + 24).toUInt8] ++ ([(2 : UInt8)] ++ le32 540) ++ wBody_24)).length = 579 := by
    change (octets (transDig ⟨262, by decide⟩) ++ wFrame_24).length = _
    rw [List.length_append, octets_len, wFrame_len_24]
  exact parse_framed_other (transDig ⟨262, by decide⟩) 24 [2] wBody_24 540
    (by decide) (by unfold wBody_24; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem wProd_49 : producerAt v2EquivF_comp tr (⟨263, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨263, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨262, by decide⟩) ++ wFrame_24).length > 35
  rw [List.length_append, octets_len, wFrame_len_24]; decide
theorem wKey_50 : Strict.key tr (⟨265, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨265, by decide⟩ : Fin 2535)) (transDig ⟨263, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨265, by decide⟩]
  exact parse_short (transDig ⟨263, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_50 : producerAt v2EquivF_comp tr (⟨265, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨265, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨263, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_51 : Strict.key tr (⟨266, by decide⟩ : Fin 2535) = .ask .masked 8 (input tr (⟨266, by decide⟩ : Fin 2535)) (transDig ⟨265, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨266, by decide⟩]
  have hlen : (octets (transDig ⟨265, by decide⟩) ++ ([(0 : UInt8), (160 + 25).toUInt8] ++ ([(2 : UInt8)] ++ le32 540) ++ wBody_25)).length = 579 := by
    change (octets (transDig ⟨265, by decide⟩) ++ wFrame_25).length = _
    rw [List.length_append, octets_len, wFrame_len_25]
  exact parse_framed_other (transDig ⟨265, by decide⟩) 25 [2] wBody_25 540
    (by decide) (by unfold wBody_25; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem wProd_51 : producerAt v2EquivF_comp tr (⟨266, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨266, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨265, by decide⟩) ++ wFrame_25).length > 35
  rw [List.length_append, octets_len, wFrame_len_25]; decide
theorem wKey_52 : Strict.key tr (⟨268, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨268, by decide⟩ : Fin 2535)) (transDig ⟨266, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨268, by decide⟩]
  exact parse_short (transDig ⟨266, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_52 : producerAt v2EquivF_comp tr (⟨268, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨268, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨266, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_53 : Strict.key tr (⟨269, by decide⟩ : Fin 2535) = .ask .masked 9 (input tr (⟨269, by decide⟩ : Fin 2535)) (transDig ⟨268, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨269, by decide⟩]
  have hlen : (octets (transDig ⟨268, by decide⟩) ++ ([(0 : UInt8), (160 + 26).toUInt8] ++ ([(2 : UInt8)] ++ le32 540) ++ wBody_26)).length = 579 := by
    change (octets (transDig ⟨268, by decide⟩) ++ wFrame_26).length = _
    rw [List.length_append, octets_len, wFrame_len_26]
  exact parse_framed_other (transDig ⟨268, by decide⟩) 26 [2] wBody_26 540
    (by decide) (by unfold wBody_26; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem wProd_53 : producerAt v2EquivF_comp tr (⟨269, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨269, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨268, by decide⟩) ++ wFrame_26).length > 35
  rw [List.length_append, octets_len, wFrame_len_26]; decide
theorem wKey_54 : Strict.key tr (⟨271, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨271, by decide⟩ : Fin 2535)) (transDig ⟨269, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨271, by decide⟩]
  exact parse_short (transDig ⟨269, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_54 : producerAt v2EquivF_comp tr (⟨271, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨271, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨269, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_55 : Strict.key tr (⟨272, by decide⟩ : Fin 2535) = .ask .ood 0 (input tr (⟨272, by decide⟩ : Fin 2535)) (transDig ⟨271, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨272, by decide⟩]
  have hlen : (octets (transDig ⟨271, by decide⟩) ++ ([(0 : UInt8), (160 + 27).toUInt8] ++ ([(3 : UInt8)] ++ le32 2400) ++ wBody_27)).length = 2439 := by
    change (octets (transDig ⟨271, by decide⟩) ++ wFrame_27).length = _
    rw [List.length_append, octets_len, wFrame_len_27]
  exact parse_framed_other (transDig ⟨271, by decide⟩) 27 [3] wBody_27 2400
    (by decide) (by unfold wBody_27; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem wProd_55 : producerAt v2EquivF_comp tr (⟨272, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨272, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨271, by decide⟩) ++ wFrame_27).length > 35
  rw [List.length_append, octets_len, wFrame_len_27]; decide
theorem wKey_56 : Strict.key tr (⟨276, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨276, by decide⟩ : Fin 2535)) (transDig ⟨272, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨276, by decide⟩]
  exact parse_short (transDig ⟨272, by decide⟩) [2, 0, 0, 0] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_56 : producerAt v2EquivF_comp tr (⟨276, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨276, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨272, by decide⟩) ++ [2, 0, 0, 0])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_57 : Strict.key tr (⟨277, by decide⟩ : Fin 2535) = .ask .copy 5 (input tr (⟨277, by decide⟩ : Fin 2535)) (transDig ⟨276, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨277, by decide⟩]
  exact parse_reseed (transDig ⟨276, by decide⟩)
private theorem wProd_57 : producerAt v2EquivF_comp tr (⟨277, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨277, by decide⟩ (Or.inr ?_)
  change (reseed ++ octets (transDig ⟨276, by decide⟩)).length > 35
  rw [List.length_append, octets_len]; decide
theorem wKey_58 : Strict.key tr (⟨278, by decide⟩ : Fin 2535) = .ask .affineBatch 0 (input tr (⟨278, by decide⟩ : Fin 2535)) (transDig ⟨277, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨278, by decide⟩]
  have hlen : (octets (transDig ⟨277, by decide⟩) ++ ([(0 : UInt8), (160 + 30).toUInt8] ++ ([] ++ le32 1800) ++ wBody_30)).length = 1838 := by
    change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length = _
    rw [List.length_append, octets_len, wFrame_len_30]
  exact parse_framed_other (transDig ⟨277, by decide⟩) 30 [] wBody_30 1800
    (by decide) (by unfold wBody_30; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem wProd_58 : producerAt v2EquivF_comp tr (⟨278, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨278, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨277, by decide⟩) ++ wFrame_30).length > 35
  rw [List.length_append, octets_len, wFrame_len_30]; decide
theorem wKey_59 : Strict.key tr (⟨337, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨337, by decide⟩ : Fin 2535)) (transDig ⟨278, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨337, by decide⟩]
  exact parse_short (transDig ⟨278, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_59 : producerAt v2EquivF_comp tr (⟨337, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨337, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨278, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_60 : Strict.key tr (⟨338, by decide⟩ : Fin 2535) = .ask .kappa 0 (input tr (⟨338, by decide⟩ : Fin 2535)) (transDig ⟨337, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨338, by decide⟩]
  have hlen : (octets (transDig ⟨337, by decide⟩) ++ ([(0 : UInt8), (160 + 31).toUInt8] ++ ([] ++ le32 40) ++ wBody_31)).length = 78 := by
    change (octets (transDig ⟨337, by decide⟩) ++ wFrame_31).length = _
    rw [List.length_append, octets_len, wFrame_len_31]
  exact parse_framed_other (transDig ⟨337, by decide⟩) 31 [] wBody_31 40
    (by decide) (by unfold wBody_31; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem wProd_60 : producerAt v2EquivF_comp tr (⟨338, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨338, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨337, by decide⟩) ++ wFrame_31).length > 35
  rw [List.length_append, octets_len, wFrame_len_31]; decide
theorem wKey_61 : Strict.key tr (⟨340, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨340, by decide⟩ : Fin 2535)) (transDig ⟨338, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨340, by decide⟩]
  exact parse_short (transDig ⟨338, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_61 : producerAt v2EquivF_comp tr (⟨340, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨340, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨338, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_62 : Strict.key tr (⟨341, by decide⟩ : Fin 2535) = .ask .fold₀ 0 (input tr (⟨341, by decide⟩ : Fin 2535)) (transDig ⟨340, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨341, by decide⟩]
  have hlen : (octets (transDig ⟨340, by decide⟩) ++ ([(0 : UInt8), (160 + 32).toUInt8] ++ ([] ++ le32 240) ++ wBody_32)).length = 278 := by
    change (octets (transDig ⟨340, by decide⟩) ++ wFrame_32).length = _
    rw [List.length_append, octets_len, wFrame_len_32]
  exact parse_framed_other (transDig ⟨340, by decide⟩) 32 [] wBody_32 240
    (by decide) (by unfold wBody_32; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem wProd_62 : producerAt v2EquivF_comp tr (⟨341, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨341, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨340, by decide⟩) ++ wFrame_32).length > 35
  rw [List.length_append, octets_len, wFrame_len_32]; decide
theorem wKey_63 : Strict.key tr (⟨344, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨344, by decide⟩ : Fin 2535)) (transDig ⟨341, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨344, by decide⟩]
  exact parse_short (transDig ⟨341, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_63 : producerAt v2EquivF_comp tr (⟨344, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨344, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨341, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_64 : Strict.key tr (⟨345, by decide⟩ : Fin 2535) = .ask .fold₁ 0 (input tr (⟨345, by decide⟩ : Fin 2535)) (transDig ⟨344, by decide⟩) wRootV := by
  rw [Strict.key, tr_input_trans ⟨345, by decide⟩]
  have hb33 : wBody_33 = octets wRootV ++ ((D1Inst.T.packed 128 0x38c9452236d4e22d20bff4250c7ef4d0516b2b565bedaa5a24dad8601a73c41e001c84df2e52b249773bdc9e6892bbb9133cc791793b28f418b46f88065d004f32b88dc36753699022ff81da08e848f96c67f31620ed828e0d573fc76a2296516cc34fd30723d8916845c609458e6d4f4ca8c15642501b530ed9cb7211cae693).data ++ (D1Inst.T.packed 112 0xd2fa5603a180e210aaf19b1cdcc75b3735773e125333b96df764506d3f99816fcd6f056c41f2273ffed70b6f8be49d316b4ded2096d4262cd11a18126947004261a1a46ac360f65edd61c734cd3808696011e266ba5cbf19ccc4d351aef95f56ba0a622f04a07163d0d7e763420de6).data) := by
    unfold wBody_33; rw [octets_eq_packed]; rfl
  change Exchange.parse (octets (transDig ⟨344, by decide⟩) ++ ([(0 : UInt8), (160 + 33).toUInt8] ++ ([] ++ le32 272) ++ wBody_33)) = _
  rw [hb33]; exact parse_framed_33 (transDig ⟨344, by decide⟩) wRootV ((D1Inst.T.packed 128 0x38c9452236d4e22d20bff4250c7ef4d0516b2b565bedaa5a24dad8601a73c41e001c84df2e52b249773bdc9e6892bbb9133cc791793b28f418b46f88065d004f32b88dc36753699022ff81da08e848f96c67f31620ed828e0d573fc76a2296516cc34fd30723d8916845c609458e6d4f4ca8c15642501b530ed9cb7211cae693).data ++ (D1Inst.T.packed 112 0xd2fa5603a180e210aaf19b1cdcc75b3735773e125333b96df764506d3f99816fcd6f056c41f2273ffed70b6f8be49d316b4ded2096d4262cd11a18126947004261a1a46ac360f65edd61c734cd3808696011e266ba5cbf19ccc4d351aef95f56ba0a622f04a07163d0d7e763420de6).data) (by simp [D1Inst.T.Sized.size])
private theorem wProd_64 : producerAt v2EquivF_comp tr (⟨345, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨345, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨344, by decide⟩) ++ wFrame_33).length > 35
  rw [List.length_append, octets_len, wFrame_len_33]; decide
theorem wKey_65 : Strict.key tr (⟨348, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨348, by decide⟩ : Fin 2535)) (transDig ⟨345, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨348, by decide⟩]
  exact parse_short (transDig ⟨345, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_65 : producerAt v2EquivF_comp tr (⟨348, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨348, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨345, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_66 : Strict.key tr (⟨349, by decide⟩ : Fin 2535) = .ask .queries 0 (input tr (⟨349, by decide⟩ : Fin 2535)) (transDig ⟨348, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨349, by decide⟩]
  have hlen : (octets (transDig ⟨348, by decide⟩) ++ ([(0 : UInt8), (160 + 34).toUInt8] ++ ([] ++ le32 2560) ++ wBody_34)).length = 2598 := by
    change (octets (transDig ⟨348, by decide⟩) ++ wFrame_34).length = _
    rw [List.length_append, octets_len, wFrame_len_34]
  exact parse_framed_other (transDig ⟨348, by decide⟩) 34 [] wBody_34 2560
    (by decide) (by unfold wBody_34; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem wProd_66 : producerAt v2EquivF_comp tr (⟨349, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨349, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨348, by decide⟩) ++ wFrame_34).length > 35
  rw [List.length_append, octets_len, wFrame_len_34]; decide
theorem wKey_67 : Strict.key tr (⟨351, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨351, by decide⟩ : Fin 2535)) (transDig ⟨349, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨351, by decide⟩]
  exact parse_short (transDig ⟨349, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_67 : producerAt v2EquivF_comp tr (⟨351, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨351, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨349, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_68 : Strict.key tr (⟨353, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨353, by decide⟩ : Fin 2535)) (transDig ⟨351, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨353, by decide⟩]
  exact parse_short (transDig ⟨351, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_68 : producerAt v2EquivF_comp tr (⟨353, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨353, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨351, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_69 : Strict.key tr (⟨355, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨355, by decide⟩ : Fin 2535)) (transDig ⟨353, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨355, by decide⟩]
  exact parse_short (transDig ⟨353, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_69 : producerAt v2EquivF_comp tr (⟨355, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨355, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨353, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_70 : Strict.key tr (⟨356, by decide⟩ : Fin 2535) = .ask .residual 0 (input tr (⟨356, by decide⟩ : Fin 2535)) (transDig ⟨355, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨356, by decide⟩]
  have hlen : (octets (transDig ⟨355, by decide⟩) ++ ([(0 : UInt8), (160 + 35).toUInt8] ++ ([] ++ le32 0) ++ wBody_35)).length = 38 := by
    change (octets (transDig ⟨355, by decide⟩) ++ wFrame_35).length = _
    rw [List.length_append, octets_len, wFrame_len_35]
  exact parse_framed_other (transDig ⟨355, by decide⟩) 35 [] wBody_35 0
    (by decide) rfl (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem wProd_70 : producerAt v2EquivF_comp tr (⟨356, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨356, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨355, by decide⟩) ++ wFrame_35).length > 35
  rw [List.length_append, octets_len, wFrame_len_35]; decide
theorem wKey_71 : Strict.key tr (⟨358, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨358, by decide⟩ : Fin 2535)) (transDig ⟨356, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨358, by decide⟩]
  exact parse_short (transDig ⟨356, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_71 : producerAt v2EquivF_comp tr (⟨358, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨358, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨356, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_72 : Strict.key tr (⟨359, by decide⟩ : Fin 2535) = .ask .finalBatch 0 (input tr (⟨359, by decide⟩ : Fin 2535)) (transDig ⟨358, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨359, by decide⟩]
  have hlen : (octets (transDig ⟨358, by decide⟩) ++ ([(0 : UInt8), (160 + 49).toUInt8] ++ ([] ++ le32 80) ++ wBody_49)).length = 118 := by
    change (octets (transDig ⟨358, by decide⟩) ++ wFrame_49).length = _
    rw [List.length_append, octets_len, wFrame_len_49]
  exact parse_framed_other (transDig ⟨358, by decide⟩) 49 [] wBody_49 80
    (by decide) (D1Inst.T.packed 80 _).size (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem wProd_72 : producerAt v2EquivF_comp tr (⟨359, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨359, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨358, by decide⟩) ++ wFrame_49).length > 35
  rw [List.length_append, octets_len, wFrame_len_49]; decide
theorem wKey_73 : Strict.key tr (⟨361, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨361, by decide⟩ : Fin 2535)) (transDig ⟨359, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨361, by decide⟩]
  exact parse_short (transDig ⟨359, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_73 : producerAt v2EquivF_comp tr (⟨361, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨361, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨359, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_74 : Strict.key tr (⟨362, by decide⟩ : Fin 2535) = .ask .finalRounds 0 (input tr (⟨362, by decide⟩ : Fin 2535)) (transDig ⟨361, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨362, by decide⟩]
  have hlen : (octets (transDig ⟨361, by decide⟩) ++ ([(0 : UInt8), (160 + 50).toUInt8] ++ ([] ++ le32 80) ++ wBody_50)).length = 118 := by
    change (octets (transDig ⟨361, by decide⟩) ++ wFrame_50).length = _
    rw [List.length_append, octets_len, wFrame_len_50]
  exact parse_framed_other (transDig ⟨361, by decide⟩) 50 [] wBody_50 80
    (by decide) (by unfold wBody_50; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem wProd_74 : producerAt v2EquivF_comp tr (⟨362, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨362, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨361, by decide⟩) ++ wFrame_50).length > 35
  rw [List.length_append, octets_len, wFrame_len_50]; decide
theorem wKey_75 : Strict.key tr (⟨364, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨364, by decide⟩ : Fin 2535)) (transDig ⟨362, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨364, by decide⟩]
  exact parse_short (transDig ⟨362, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_75 : producerAt v2EquivF_comp tr (⟨364, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨364, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨362, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_76 : Strict.key tr (⟨365, by decide⟩ : Fin 2535) = .ask .finalRounds 1 (input tr (⟨365, by decide⟩ : Fin 2535)) (transDig ⟨364, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨365, by decide⟩]
  have hlen : (octets (transDig ⟨364, by decide⟩) ++ ([(0 : UInt8), (160 + 51).toUInt8] ++ ([] ++ le32 80) ++ wBody_51)).length = 118 := by
    change (octets (transDig ⟨364, by decide⟩) ++ wFrame_51).length = _
    rw [List.length_append, octets_len, wFrame_len_51]
  exact parse_framed_other (transDig ⟨364, by decide⟩) 51 [] wBody_51 80
    (by decide) (by unfold wBody_51; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem wProd_76 : producerAt v2EquivF_comp tr (⟨365, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨365, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨364, by decide⟩) ++ wFrame_51).length > 35
  rw [List.length_append, octets_len, wFrame_len_51]; decide
theorem wKey_77 : Strict.key tr (⟨367, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨367, by decide⟩ : Fin 2535)) (transDig ⟨365, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨367, by decide⟩]
  exact parse_short (transDig ⟨365, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_77 : producerAt v2EquivF_comp tr (⟨367, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨367, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨365, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_78 : Strict.key tr (⟨368, by decide⟩ : Fin 2535) = .ask .finalRounds 2 (input tr (⟨368, by decide⟩ : Fin 2535)) (transDig ⟨367, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨368, by decide⟩]
  have hlen : (octets (transDig ⟨367, by decide⟩) ++ ([(0 : UInt8), (160 + 52).toUInt8] ++ ([] ++ le32 80) ++ wBody_52)).length = 118 := by
    change (octets (transDig ⟨367, by decide⟩) ++ wFrame_52).length = _
    rw [List.length_append, octets_len, wFrame_len_52]
  exact parse_framed_other (transDig ⟨367, by decide⟩) 52 [] wBody_52 80
    (by decide) (by unfold wBody_52; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem wProd_78 : producerAt v2EquivF_comp tr (⟨368, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨368, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨367, by decide⟩) ++ wFrame_52).length > 35
  rw [List.length_append, octets_len, wFrame_len_52]; decide
theorem wKey_79 : Strict.key tr (⟨370, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨370, by decide⟩ : Fin 2535)) (transDig ⟨368, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨370, by decide⟩]
  exact parse_short (transDig ⟨368, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_79 : producerAt v2EquivF_comp tr (⟨370, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨370, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨368, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_80 : Strict.key tr (⟨371, by decide⟩ : Fin 2535) = .ask .finalRounds 3 (input tr (⟨371, by decide⟩ : Fin 2535)) (transDig ⟨370, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨371, by decide⟩]
  have hlen : (octets (transDig ⟨370, by decide⟩) ++ ([(0 : UInt8), (160 + 53).toUInt8] ++ ([] ++ le32 80) ++ wBody_53)).length = 118 := by
    change (octets (transDig ⟨370, by decide⟩) ++ wFrame_53).length = _
    rw [List.length_append, octets_len, wFrame_len_53]
  exact parse_framed_other (transDig ⟨370, by decide⟩) 53 [] wBody_53 80
    (by decide) (by unfold wBody_53; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem wProd_80 : producerAt v2EquivF_comp tr (⟨371, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨371, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨370, by decide⟩) ++ wFrame_53).length > 35
  rw [List.length_append, octets_len, wFrame_len_53]; decide
theorem wKey_81 : Strict.key tr (⟨373, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨373, by decide⟩ : Fin 2535)) (transDig ⟨371, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨373, by decide⟩]
  exact parse_short (transDig ⟨371, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_81 : producerAt v2EquivF_comp tr (⟨373, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨373, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨371, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_82 : Strict.key tr (⟨374, by decide⟩ : Fin 2535) = .ask .finalRounds 4 (input tr (⟨374, by decide⟩ : Fin 2535)) (transDig ⟨373, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨374, by decide⟩]
  have hlen : (octets (transDig ⟨373, by decide⟩) ++ ([(0 : UInt8), (160 + 54).toUInt8] ++ ([] ++ le32 80) ++ wBody_54)).length = 118 := by
    change (octets (transDig ⟨373, by decide⟩) ++ wFrame_54).length = _
    rw [List.length_append, octets_len, wFrame_len_54]
  exact parse_framed_other (transDig ⟨373, by decide⟩) 54 [] wBody_54 80
    (by decide) (by unfold wBody_54; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem wProd_82 : producerAt v2EquivF_comp tr (⟨374, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨374, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨373, by decide⟩) ++ wFrame_54).length > 35
  rw [List.length_append, octets_len, wFrame_len_54]; decide
theorem wKey_83 : Strict.key tr (⟨376, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨376, by decide⟩ : Fin 2535)) (transDig ⟨374, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨376, by decide⟩]
  exact parse_short (transDig ⟨374, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_83 : producerAt v2EquivF_comp tr (⟨376, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨376, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨374, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem wKey_84 : Strict.key tr (⟨377, by decide⟩ : Fin 2535) = .ask .finalRounds 5 (input tr (⟨377, by decide⟩ : Fin 2535)) (transDig ⟨376, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨377, by decide⟩]
  have hlen : (octets (transDig ⟨376, by decide⟩) ++ ([(0 : UInt8), (160 + 55).toUInt8] ++ ([] ++ le32 80) ++ wBody_55)).length = 118 := by
    change (octets (transDig ⟨376, by decide⟩) ++ wFrame_55).length = _
    rw [List.length_append, octets_len, wFrame_len_55]
  exact parse_framed_other (transDig ⟨376, by decide⟩) 55 [] wBody_55 80
    (by decide) (by unfold wBody_55; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem wProd_84 : producerAt v2EquivF_comp tr (⟨377, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨377, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨376, by decide⟩) ++ wFrame_55).length > 35
  rw [List.length_append, octets_len, wFrame_len_55]; decide
theorem wKey_85 : Strict.key tr (⟨379, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨379, by decide⟩ : Fin 2535)) (transDig ⟨377, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨379, by decide⟩]
  exact parse_short (transDig ⟨377, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem wProd_85 : producerAt v2EquivF_comp tr (⟨379, by decide⟩ : Fin 2535) := by
  refine wProdAt ⟨379, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨377, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide

private theorem wSteps_0 : Run.Steps v2EquivF_comp tr 0 wLog_0 := .nil
private theorem wSteps_1 : Run.Steps v2EquivF_comp tr 1 wLog_1 :=
  .push ⟨190, by decide⟩ wSteps_0 wProd_0 (by rw [wKey_0]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_0] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem wSteps_2 : Run.Steps v2EquivF_comp tr 1 wLog_2 :=
  .push ⟨191, by decide⟩ wSteps_1 wProd_1 (by rw [wKey_1]; change some (transDig ⟨190, by decide⟩) = some (output tr ⟨190, by decide⟩); rw [tr_output_trans ⟨190, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_1] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_3 : Run.Steps v2EquivF_comp tr 1 wLog_3 :=
  .push ⟨193, by decide⟩ wSteps_2 wProd_2 (by rw [wKey_2]; change some (transDig ⟨191, by decide⟩) = some (output tr ⟨191, by decide⟩); rw [tr_output_trans ⟨191, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_2] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_4 : Run.Steps v2EquivF_comp tr 1 wLog_4 :=
  .push ⟨194, by decide⟩ wSteps_3 wProd_3 (by rw [wKey_3]; change some (transDig ⟨193, by decide⟩) = some (output tr ⟨193, by decide⟩); rw [tr_output_trans ⟨193, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_3] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_5 : Run.Steps v2EquivF_comp tr 1 wLog_5 :=
  .push ⟨196, by decide⟩ wSteps_4 wProd_4 (by rw [wKey_4]; change some (transDig ⟨194, by decide⟩) = some (output tr ⟨194, by decide⟩); rw [tr_output_trans ⟨194, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_4] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_6 : Run.Steps v2EquivF_comp tr 1 wLog_6 :=
  .push ⟨197, by decide⟩ wSteps_5 wProd_5 (by rw [wKey_5]; change some (transDig ⟨196, by decide⟩) = some (output tr ⟨196, by decide⟩); rw [tr_output_trans ⟨196, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_5] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_7 : Run.Steps v2EquivF_comp tr 1 wLog_7 :=
  .push ⟨199, by decide⟩ wSteps_6 wProd_6 (by rw [wKey_6]; change some (transDig ⟨197, by decide⟩) = some (output tr ⟨197, by decide⟩); rw [tr_output_trans ⟨197, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_6] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_8 : Run.Steps v2EquivF_comp tr 1 wLog_8 :=
  .push ⟨200, by decide⟩ wSteps_7 wProd_7 (by rw [wKey_7]; change some (transDig ⟨199, by decide⟩) = some (output tr ⟨199, by decide⟩); rw [tr_output_trans ⟨199, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_7] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_9 : Run.Steps v2EquivF_comp tr 1 wLog_9 :=
  .push ⟨202, by decide⟩ wSteps_8 wProd_8 (by rw [wKey_8]; change some (transDig ⟨200, by decide⟩) = some (output tr ⟨200, by decide⟩); rw [tr_output_trans ⟨200, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_8] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_10 : Run.Steps v2EquivF_comp tr 11 wLog_10 :=
  .push ⟨203, by decide⟩ wSteps_9 wProd_9 (by rw [wKey_9]; change some (transDig ⟨202, by decide⟩) = some (output tr ⟨202, by decide⟩); rw [tr_output_trans ⟨202, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_9] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem wSteps_11 : Run.Steps v2EquivF_comp tr 11 wLog_11 :=
  .push ⟨205, by decide⟩ wSteps_10 wProd_10 (by rw [wKey_10]; change some (transDig ⟨203, by decide⟩) = some (output tr ⟨203, by decide⟩); rw [tr_output_trans ⟨203, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_10] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_12 : Run.Steps v2EquivF_comp tr 21 wLog_12 :=
  .push ⟨206, by decide⟩ wSteps_11 wProd_11 (by rw [wKey_11]; change some (transDig ⟨205, by decide⟩) = some (output tr ⟨205, by decide⟩); rw [tr_output_trans ⟨205, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_11] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem wSteps_13 : Run.Steps v2EquivF_comp tr 21 wLog_13 :=
  .push ⟨208, by decide⟩ wSteps_12 wProd_12 (by rw [wKey_12]; change some (transDig ⟨206, by decide⟩) = some (output tr ⟨206, by decide⟩); rw [tr_output_trans ⟨206, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_12] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_14 : Run.Steps v2EquivF_comp tr 21 wLog_14 :=
  .push ⟨209, by decide⟩ wSteps_13 wProd_13 (by rw [wKey_13]; change some (transDig ⟨208, by decide⟩) = some (output tr ⟨208, by decide⟩); rw [tr_output_trans ⟨208, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_13] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_15 : Run.Steps v2EquivF_comp tr 21 wLog_15 :=
  .push ⟨211, by decide⟩ wSteps_14 wProd_14 (by rw [wKey_14]; change some (transDig ⟨209, by decide⟩) = some (output tr ⟨209, by decide⟩); rw [tr_output_trans ⟨209, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_14] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_16 : Run.Steps v2EquivF_comp tr 21 wLog_16 :=
  .push ⟨212, by decide⟩ wSteps_15 wProd_15 (by rw [wKey_15]; change some (transDig ⟨211, by decide⟩) = some (output tr ⟨211, by decide⟩); rw [tr_output_trans ⟨211, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_15] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_17 : Run.Steps v2EquivF_comp tr 21 wLog_17 :=
  .push ⟨214, by decide⟩ wSteps_16 wProd_16 (by rw [wKey_16]; change some (transDig ⟨212, by decide⟩) = some (output tr ⟨212, by decide⟩); rw [tr_output_trans ⟨212, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_16] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_18 : Run.Steps v2EquivF_comp tr 21 wLog_18 :=
  .push ⟨215, by decide⟩ wSteps_17 wProd_17 (by rw [wKey_17]; change some (transDig ⟨214, by decide⟩) = some (output tr ⟨214, by decide⟩); rw [tr_output_trans ⟨214, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_17] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_19 : Run.Steps v2EquivF_comp tr 21 wLog_19 :=
  .push ⟨217, by decide⟩ wSteps_18 wProd_18 (by rw [wKey_18]; change some (transDig ⟨215, by decide⟩) = some (output tr ⟨215, by decide⟩); rw [tr_output_trans ⟨215, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_18] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_20 : Run.Steps v2EquivF_comp tr 21 wLog_20 :=
  .push ⟨218, by decide⟩ wSteps_19 wProd_19 (by rw [wKey_19]; change some (transDig ⟨217, by decide⟩) = some (output tr ⟨217, by decide⟩); rw [tr_output_trans ⟨217, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_19] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_21 : Run.Steps v2EquivF_comp tr 21 wLog_21 :=
  .push ⟨220, by decide⟩ wSteps_20 wProd_20 (by rw [wKey_20]; change some (transDig ⟨218, by decide⟩) = some (output tr ⟨218, by decide⟩); rw [tr_output_trans ⟨218, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_20] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_22 : Run.Steps v2EquivF_comp tr 21 wLog_22 :=
  .push ⟨221, by decide⟩ wSteps_21 wProd_21 (by rw [wKey_21]; change some (transDig ⟨220, by decide⟩) = some (output tr ⟨220, by decide⟩); rw [tr_output_trans ⟨220, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_21] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_23 : Run.Steps v2EquivF_comp tr 21 wLog_23 :=
  .push ⟨223, by decide⟩ wSteps_22 wProd_22 (by rw [wKey_22]; change some (transDig ⟨221, by decide⟩) = some (output tr ⟨221, by decide⟩); rw [tr_output_trans ⟨221, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_22] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_24 : Run.Steps v2EquivF_comp tr 21 wLog_24 :=
  .push ⟨224, by decide⟩ wSteps_23 wProd_23 (by rw [wKey_23]; change some (transDig ⟨223, by decide⟩) = some (output tr ⟨223, by decide⟩); rw [tr_output_trans ⟨223, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_23] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_25 : Run.Steps v2EquivF_comp tr 21 wLog_25 :=
  .push ⟨226, by decide⟩ wSteps_24 wProd_24 (by rw [wKey_24]; change some (transDig ⟨224, by decide⟩) = some (output tr ⟨224, by decide⟩); rw [tr_output_trans ⟨224, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_24] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_26 : Run.Steps v2EquivF_comp tr 21 wLog_26 :=
  .push ⟨227, by decide⟩ wSteps_25 wProd_25 (by rw [wKey_25]; change some (transDig ⟨226, by decide⟩) = some (output tr ⟨226, by decide⟩); rw [tr_output_trans ⟨226, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_25] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_27 : Run.Steps v2EquivF_comp tr 21 wLog_27 :=
  .push ⟨229, by decide⟩ wSteps_26 wProd_26 (by rw [wKey_26]; change some (transDig ⟨227, by decide⟩) = some (output tr ⟨227, by decide⟩); rw [tr_output_trans ⟨227, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_26] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_28 : Run.Steps v2EquivF_comp tr 21 wLog_28 :=
  .push ⟨230, by decide⟩ wSteps_27 wProd_27 (by rw [wKey_27]; change some (transDig ⟨229, by decide⟩) = some (output tr ⟨229, by decide⟩); rw [tr_output_trans ⟨229, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_27] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_29 : Run.Steps v2EquivF_comp tr 21 wLog_29 :=
  .push ⟨232, by decide⟩ wSteps_28 wProd_28 (by rw [wKey_28]; change some (transDig ⟨230, by decide⟩) = some (output tr ⟨230, by decide⟩); rw [tr_output_trans ⟨230, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_28] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_30 : Run.Steps v2EquivF_comp tr 21 wLog_30 :=
  .push ⟨233, by decide⟩ wSteps_29 wProd_29 (by rw [wKey_29]; change some (transDig ⟨232, by decide⟩) = some (output tr ⟨232, by decide⟩); rw [tr_output_trans ⟨232, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_29] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_31 : Run.Steps v2EquivF_comp tr 21 wLog_31 :=
  .push ⟨235, by decide⟩ wSteps_30 wProd_30 (by rw [wKey_30]; change some (transDig ⟨233, by decide⟩) = some (output tr ⟨233, by decide⟩); rw [tr_output_trans ⟨233, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_30] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_32 : Run.Steps v2EquivF_comp tr 31 wLog_32 :=
  .push ⟨236, by decide⟩ wSteps_31 wProd_31 (by rw [wKey_31]; change some (transDig ⟨235, by decide⟩) = some (output tr ⟨235, by decide⟩); rw [tr_output_trans ⟨235, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_31] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem wSteps_33 : Run.Steps v2EquivF_comp tr 31 wLog_33 :=
  .push ⟨238, by decide⟩ wSteps_32 wProd_32 (by rw [wKey_32]; change some (transDig ⟨236, by decide⟩) = some (output tr ⟨236, by decide⟩); rw [tr_output_trans ⟨236, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_32] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_34 : Run.Steps v2EquivF_comp tr 41 wLog_34 :=
  .push ⟨239, by decide⟩ wSteps_33 wProd_33 (by rw [wKey_33]; change some (transDig ⟨238, by decide⟩) = some (output tr ⟨238, by decide⟩); rw [tr_output_trans ⟨238, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_33] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem wSteps_35 : Run.Steps v2EquivF_comp tr 41 wLog_35 :=
  .push ⟨241, by decide⟩ wSteps_34 wProd_34 (by rw [wKey_34]; change some (transDig ⟨239, by decide⟩) = some (output tr ⟨239, by decide⟩); rw [tr_output_trans ⟨239, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_34] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_36 : Run.Steps v2EquivF_comp tr 51 wLog_36 :=
  .push ⟨242, by decide⟩ wSteps_35 wProd_35 (by rw [wKey_35]; change some (transDig ⟨241, by decide⟩) = some (output tr ⟨241, by decide⟩); rw [tr_output_trans ⟨241, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_35] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem wSteps_37 : Run.Steps v2EquivF_comp tr 51 wLog_37 :=
  .push ⟨244, by decide⟩ wSteps_36 wProd_36 (by rw [wKey_36]; change some (transDig ⟨242, by decide⟩) = some (output tr ⟨242, by decide⟩); rw [tr_output_trans ⟨242, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_36] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_38 : Run.Steps v2EquivF_comp tr 52 wLog_38 :=
  .push ⟨245, by decide⟩ wSteps_37 wProd_37 (by rw [wKey_37]; change some (transDig ⟨244, by decide⟩) = some (output tr ⟨244, by decide⟩); rw [tr_output_trans ⟨244, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_37] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem wSteps_39 : Run.Steps v2EquivF_comp tr 52 wLog_39 :=
  .push ⟨247, by decide⟩ wSteps_38 wProd_38 (by rw [wKey_38]; change some (transDig ⟨245, by decide⟩) = some (output tr ⟨245, by decide⟩); rw [tr_output_trans ⟨245, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_38] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_40 : Run.Steps v2EquivF_comp tr 53 wLog_40 :=
  .push ⟨248, by decide⟩ wSteps_39 wProd_39 (by rw [wKey_39]; change some (transDig ⟨247, by decide⟩) = some (output tr ⟨247, by decide⟩); rw [tr_output_trans ⟨247, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_39] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem wSteps_41 : Run.Steps v2EquivF_comp tr 53 wLog_41 :=
  .push ⟨250, by decide⟩ wSteps_40 wProd_40 (by rw [wKey_40]; change some (transDig ⟨248, by decide⟩) = some (output tr ⟨248, by decide⟩); rw [tr_output_trans ⟨248, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_40] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_42 : Run.Steps v2EquivF_comp tr 54 wLog_42 :=
  .push ⟨251, by decide⟩ wSteps_41 wProd_41 (by rw [wKey_41]; change some (transDig ⟨250, by decide⟩) = some (output tr ⟨250, by decide⟩); rw [tr_output_trans ⟨250, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_41] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem wSteps_43 : Run.Steps v2EquivF_comp tr 54 wLog_43 :=
  .push ⟨253, by decide⟩ wSteps_42 wProd_42 (by rw [wKey_42]; change some (transDig ⟨251, by decide⟩) = some (output tr ⟨251, by decide⟩); rw [tr_output_trans ⟨251, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_42] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_44 : Run.Steps v2EquivF_comp tr 55 wLog_44 :=
  .push ⟨254, by decide⟩ wSteps_43 wProd_43 (by rw [wKey_43]; change some (transDig ⟨253, by decide⟩) = some (output tr ⟨253, by decide⟩); rw [tr_output_trans ⟨253, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_43] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem wSteps_45 : Run.Steps v2EquivF_comp tr 55 wLog_45 :=
  .push ⟨256, by decide⟩ wSteps_44 wProd_44 (by rw [wKey_44]; change some (transDig ⟨254, by decide⟩) = some (output tr ⟨254, by decide⟩); rw [tr_output_trans ⟨254, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_44] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_46 : Run.Steps v2EquivF_comp tr 56 wLog_46 :=
  .push ⟨257, by decide⟩ wSteps_45 wProd_45 (by rw [wKey_45]; change some (transDig ⟨256, by decide⟩) = some (output tr ⟨256, by decide⟩); rw [tr_output_trans ⟨256, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_45] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem wSteps_47 : Run.Steps v2EquivF_comp tr 56 wLog_47 :=
  .push ⟨259, by decide⟩ wSteps_46 wProd_46 (by rw [wKey_46]; change some (transDig ⟨257, by decide⟩) = some (output tr ⟨257, by decide⟩); rw [tr_output_trans ⟨257, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_46] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_48 : Run.Steps v2EquivF_comp tr 57 wLog_48 :=
  .push ⟨260, by decide⟩ wSteps_47 wProd_47 (by rw [wKey_47]; change some (transDig ⟨259, by decide⟩) = some (output tr ⟨259, by decide⟩); rw [tr_output_trans ⟨259, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_47] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem wSteps_49 : Run.Steps v2EquivF_comp tr 57 wLog_49 :=
  .push ⟨262, by decide⟩ wSteps_48 wProd_48 (by rw [wKey_48]; change some (transDig ⟨260, by decide⟩) = some (output tr ⟨260, by decide⟩); rw [tr_output_trans ⟨260, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_48] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_50 : Run.Steps v2EquivF_comp tr 58 wLog_50 :=
  .push ⟨263, by decide⟩ wSteps_49 wProd_49 (by rw [wKey_49]; change some (transDig ⟨262, by decide⟩) = some (output tr ⟨262, by decide⟩); rw [tr_output_trans ⟨262, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_49] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem wSteps_51 : Run.Steps v2EquivF_comp tr 58 wLog_51 :=
  .push ⟨265, by decide⟩ wSteps_50 wProd_50 (by rw [wKey_50]; change some (transDig ⟨263, by decide⟩) = some (output tr ⟨263, by decide⟩); rw [tr_output_trans ⟨263, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_50] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_52 : Run.Steps v2EquivF_comp tr 59 wLog_52 :=
  .push ⟨266, by decide⟩ wSteps_51 wProd_51 (by rw [wKey_51]; change some (transDig ⟨265, by decide⟩) = some (output tr ⟨265, by decide⟩); rw [tr_output_trans ⟨265, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_51] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem wSteps_53 : Run.Steps v2EquivF_comp tr 59 wLog_53 :=
  .push ⟨268, by decide⟩ wSteps_52 wProd_52 (by rw [wKey_52]; change some (transDig ⟨266, by decide⟩) = some (output tr ⟨266, by decide⟩); rw [tr_output_trans ⟨266, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_52] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_54 : Run.Steps v2EquivF_comp tr 60 wLog_54 :=
  .push ⟨269, by decide⟩ wSteps_53 wProd_53 (by rw [wKey_53]; change some (transDig ⟨268, by decide⟩) = some (output tr ⟨268, by decide⟩); rw [tr_output_trans ⟨268, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_53] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem wSteps_55 : Run.Steps v2EquivF_comp tr 60 wLog_55 :=
  .push ⟨271, by decide⟩ wSteps_54 wProd_54 (by rw [wKey_54]; change some (transDig ⟨269, by decide⟩) = some (output tr ⟨269, by decide⟩); rw [tr_output_trans ⟨269, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_54] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_56 : Run.Steps v2EquivF_comp tr 61 wLog_56 :=
  .push ⟨272, by decide⟩ wSteps_55 wProd_55 (by rw [wKey_55]; change some (transDig ⟨271, by decide⟩) = some (output tr ⟨271, by decide⟩); rw [tr_output_trans ⟨271, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_55] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem wSteps_57 : Run.Steps v2EquivF_comp tr 61 wLog_57 :=
  .push ⟨276, by decide⟩ wSteps_56 wProd_56 (by rw [wKey_56]; change some (transDig ⟨272, by decide⟩) = some (output tr ⟨272, by decide⟩); rw [tr_output_trans ⟨272, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_56] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_58 : Run.Steps v2EquivF_comp tr 61 wLog_58 :=
  .push ⟨277, by decide⟩ wSteps_57 wProd_57 (by rw [wKey_57]; change some (transDig ⟨276, by decide⟩) = some (output tr ⟨276, by decide⟩); rw [tr_output_trans ⟨276, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_57] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_59 : Run.Steps v2EquivF_comp tr 71 wLog_59 :=
  .push ⟨278, by decide⟩ wSteps_58 wProd_58 (by rw [wKey_58]; change some (transDig ⟨277, by decide⟩) = some (output tr ⟨277, by decide⟩); rw [tr_output_trans ⟨277, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_58] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem wSteps_60 : Run.Steps v2EquivF_comp tr 71 wLog_60 :=
  .push ⟨337, by decide⟩ wSteps_59 wProd_59 (by rw [wKey_59]; change some (transDig ⟨278, by decide⟩) = some (output tr ⟨278, by decide⟩); rw [tr_output_trans ⟨278, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_59] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_61 : Run.Steps v2EquivF_comp tr 81 wLog_61 :=
  .push ⟨338, by decide⟩ wSteps_60 wProd_60 (by rw [wKey_60]; change some (transDig ⟨337, by decide⟩) = some (output tr ⟨337, by decide⟩); rw [tr_output_trans ⟨337, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_60] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem wSteps_62 : Run.Steps v2EquivF_comp tr 81 wLog_62 :=
  .push ⟨340, by decide⟩ wSteps_61 wProd_61 (by rw [wKey_61]; change some (transDig ⟨338, by decide⟩) = some (output tr ⟨338, by decide⟩); rw [tr_output_trans ⟨338, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_61] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_63 : Run.Steps v2EquivF_comp tr 91 wLog_63 :=
  .push ⟨341, by decide⟩ wSteps_62 wProd_62 (by rw [wKey_62]; change some (transDig ⟨340, by decide⟩) = some (output tr ⟨340, by decide⟩); rw [tr_output_trans ⟨340, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_62] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem wSteps_64 : Run.Steps v2EquivF_comp tr 91 wLog_64 :=
  .push ⟨344, by decide⟩ wSteps_63 wProd_63 (by rw [wKey_63]; change some (transDig ⟨341, by decide⟩) = some (output tr ⟨341, by decide⟩); rw [tr_output_trans ⟨341, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_63] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_65 : Run.Steps v2EquivF_comp tr 101 wLog_65 :=
  .push ⟨345, by decide⟩ wSteps_64 wProd_64 (by rw [wKey_64]; change some (transDig ⟨344, by decide⟩) = some (output tr ⟨344, by decide⟩); rw [tr_output_trans ⟨344, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_64] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem wSteps_66 : Run.Steps v2EquivF_comp tr 101 wLog_66 :=
  .push ⟨348, by decide⟩ wSteps_65 wProd_65 (by rw [wKey_65]; change some (transDig ⟨345, by decide⟩) = some (output tr ⟨345, by decide⟩); rw [tr_output_trans ⟨345, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_65] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_67 : Run.Steps v2EquivF_comp tr 111 wLog_67 :=
  .push ⟨349, by decide⟩ wSteps_66 wProd_66 (by rw [wKey_66]; change some (transDig ⟨348, by decide⟩) = some (output tr ⟨348, by decide⟩); rw [tr_output_trans ⟨348, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_66] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem wSteps_68 : Run.Steps v2EquivF_comp tr 111 wLog_68 :=
  .push ⟨351, by decide⟩ wSteps_67 wProd_67 (by rw [wKey_67]; change some (transDig ⟨349, by decide⟩) = some (output tr ⟨349, by decide⟩); rw [tr_output_trans ⟨349, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_67] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_69 : Run.Steps v2EquivF_comp tr 111 wLog_69 :=
  .push ⟨353, by decide⟩ wSteps_68 wProd_68 (by rw [wKey_68]; change some (transDig ⟨351, by decide⟩) = some (output tr ⟨351, by decide⟩); rw [tr_output_trans ⟨351, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_68] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_70 : Run.Steps v2EquivF_comp tr 111 wLog_70 :=
  .push ⟨355, by decide⟩ wSteps_69 wProd_69 (by rw [wKey_69]; change some (transDig ⟨353, by decide⟩) = some (output tr ⟨353, by decide⟩); rw [tr_output_trans ⟨353, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_69] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_71 : Run.Steps v2EquivF_comp tr 121 wLog_71 :=
  .push ⟨356, by decide⟩ wSteps_70 wProd_70 (by rw [wKey_70]; change some (transDig ⟨355, by decide⟩) = some (output tr ⟨355, by decide⟩); rw [tr_output_trans ⟨355, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_70] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem wSteps_72 : Run.Steps v2EquivF_comp tr 121 wLog_72 :=
  .push ⟨358, by decide⟩ wSteps_71 wProd_71 (by rw [wKey_71]; change some (transDig ⟨356, by decide⟩) = some (output tr ⟨356, by decide⟩); rw [tr_output_trans ⟨356, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_71] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_73 : Run.Steps v2EquivF_comp tr 131 wLog_73 :=
  .push ⟨359, by decide⟩ wSteps_72 wProd_72 (by rw [wKey_72]; change some (transDig ⟨358, by decide⟩) = some (output tr ⟨358, by decide⟩); rw [tr_output_trans ⟨358, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_72] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem wSteps_74 : Run.Steps v2EquivF_comp tr 131 wLog_74 :=
  .push ⟨361, by decide⟩ wSteps_73 wProd_73 (by rw [wKey_73]; change some (transDig ⟨359, by decide⟩) = some (output tr ⟨359, by decide⟩); rw [tr_output_trans ⟨359, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_73] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_75 : Run.Steps v2EquivF_comp tr 141 wLog_75 :=
  .push ⟨362, by decide⟩ wSteps_74 wProd_74 (by rw [wKey_74]; change some (transDig ⟨361, by decide⟩) = some (output tr ⟨361, by decide⟩); rw [tr_output_trans ⟨361, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_74] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem wSteps_76 : Run.Steps v2EquivF_comp tr 141 wLog_76 :=
  .push ⟨364, by decide⟩ wSteps_75 wProd_75 (by rw [wKey_75]; change some (transDig ⟨362, by decide⟩) = some (output tr ⟨362, by decide⟩); rw [tr_output_trans ⟨362, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_75] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_77 : Run.Steps v2EquivF_comp tr 142 wLog_77 :=
  .push ⟨365, by decide⟩ wSteps_76 wProd_76 (by rw [wKey_76]; change some (transDig ⟨364, by decide⟩) = some (output tr ⟨364, by decide⟩); rw [tr_output_trans ⟨364, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_76] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem wSteps_78 : Run.Steps v2EquivF_comp tr 142 wLog_78 :=
  .push ⟨367, by decide⟩ wSteps_77 wProd_77 (by rw [wKey_77]; change some (transDig ⟨365, by decide⟩) = some (output tr ⟨365, by decide⟩); rw [tr_output_trans ⟨365, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_77] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_79 : Run.Steps v2EquivF_comp tr 143 wLog_79 :=
  .push ⟨368, by decide⟩ wSteps_78 wProd_78 (by rw [wKey_78]; change some (transDig ⟨367, by decide⟩) = some (output tr ⟨367, by decide⟩); rw [tr_output_trans ⟨367, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_78] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem wSteps_80 : Run.Steps v2EquivF_comp tr 143 wLog_80 :=
  .push ⟨370, by decide⟩ wSteps_79 wProd_79 (by rw [wKey_79]; change some (transDig ⟨368, by decide⟩) = some (output tr ⟨368, by decide⟩); rw [tr_output_trans ⟨368, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_79] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_81 : Run.Steps v2EquivF_comp tr 144 wLog_81 :=
  .push ⟨371, by decide⟩ wSteps_80 wProd_80 (by rw [wKey_80]; change some (transDig ⟨370, by decide⟩) = some (output tr ⟨370, by decide⟩); rw [tr_output_trans ⟨370, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_80] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem wSteps_82 : Run.Steps v2EquivF_comp tr 144 wLog_82 :=
  .push ⟨373, by decide⟩ wSteps_81 wProd_81 (by rw [wKey_81]; change some (transDig ⟨371, by decide⟩) = some (output tr ⟨371, by decide⟩); rw [tr_output_trans ⟨371, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_81] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_83 : Run.Steps v2EquivF_comp tr 145 wLog_83 :=
  .push ⟨374, by decide⟩ wSteps_82 wProd_82 (by rw [wKey_82]; change some (transDig ⟨373, by decide⟩) = some (output tr ⟨373, by decide⟩); rw [tr_output_trans ⟨373, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_82] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem wSteps_84 : Run.Steps v2EquivF_comp tr 145 wLog_84 :=
  .push ⟨376, by decide⟩ wSteps_83 wProd_83 (by rw [wKey_83]; change some (transDig ⟨374, by decide⟩) = some (output tr ⟨374, by decide⟩); rw [tr_output_trans ⟨374, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_83] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem wSteps_85 : Run.Steps v2EquivF_comp tr 146 wLog_85 :=
  .push ⟨377, by decide⟩ wSteps_84 wProd_84 (by rw [wKey_84]; change some (transDig ⟨376, by decide⟩) = some (output tr ⟨376, by decide⟩); rw [tr_output_trans ⟨376, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_84] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem wSteps_86 : Run.Steps v2EquivF_comp tr 146 wLog_86 :=
  .push ⟨379, by decide⟩ wSteps_85 wProd_85 (by rw [wKey_85]; change some (transDig ⟨377, by decide⟩) = some (output tr ⟨377, by decide⟩); rw [tr_output_trans ⟨377, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [wKey_85] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))

theorem wFindSlot_copy_0 :
    findSlot tr .copy 0 wLog = some ⟨⟨190, by decide⟩, 0, wRoot1, wLog_0⟩ := by
  change findSlot tr .copy 0 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_85 (Or.inr (by decide))]
  rw [wLog_85, wFindSlot_ne .copy .finalRounds 0 5 _ _ _ _ wKey_84 (Or.inl (by decide))]
  rw [wLog_84, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_83 (Or.inr (by decide))]
  rw [wLog_83, wFindSlot_ne .copy .finalRounds 0 4 _ _ _ _ wKey_82 (Or.inl (by decide))]
  rw [wLog_82, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_81 (Or.inr (by decide))]
  rw [wLog_81, wFindSlot_ne .copy .finalRounds 0 3 _ _ _ _ wKey_80 (Or.inl (by decide))]
  rw [wLog_80, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_79 (Or.inr (by decide))]
  rw [wLog_79, wFindSlot_ne .copy .finalRounds 0 2 _ _ _ _ wKey_78 (Or.inl (by decide))]
  rw [wLog_78, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_77 (Or.inr (by decide))]
  rw [wLog_77, wFindSlot_ne .copy .finalRounds 0 1 _ _ _ _ wKey_76 (Or.inl (by decide))]
  rw [wLog_76, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_75 (Or.inr (by decide))]
  rw [wLog_75, wFindSlot_ne .copy .finalRounds 0 0 _ _ _ _ wKey_74 (Or.inl (by decide))]
  rw [wLog_74, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_73 (Or.inr (by decide))]
  rw [wLog_73, wFindSlot_ne .copy .finalBatch 0 0 _ _ _ _ wKey_72 (Or.inl (by decide))]
  rw [wLog_72, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_71 (Or.inr (by decide))]
  rw [wLog_71, wFindSlot_ne .copy .residual 0 0 _ _ _ _ wKey_70 (Or.inl (by decide))]
  rw [wLog_70, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_69 (Or.inr (by decide))]
  rw [wLog_69, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_68 (Or.inr (by decide))]
  rw [wLog_68, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_67 (Or.inr (by decide))]
  rw [wLog_67, wFindSlot_ne .copy .queries 0 0 _ _ _ _ wKey_66 (Or.inl (by decide))]
  rw [wLog_66, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_65 (Or.inr (by decide))]
  rw [wLog_65, wFindSlot_ne .copy .fold₁ 0 0 _ _ _ _ wKey_64 (Or.inl (by decide))]
  rw [wLog_64, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_63 (Or.inr (by decide))]
  rw [wLog_63, wFindSlot_ne .copy .fold₀ 0 0 _ _ _ _ wKey_62 (Or.inl (by decide))]
  rw [wLog_62, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_61 (Or.inr (by decide))]
  rw [wLog_61, wFindSlot_ne .copy .kappa 0 0 _ _ _ _ wKey_60 (Or.inl (by decide))]
  rw [wLog_60, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_59 (Or.inr (by decide))]
  rw [wLog_59, wFindSlot_ne .copy .affineBatch 0 0 _ _ _ _ wKey_58 (Or.inl (by decide))]
  rw [wLog_58, wFindSlot_ne .copy .copy 0 5 _ _ _ _ wKey_57 (Or.inr (by decide))]
  rw [wLog_57, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_56 (Or.inr (by decide))]
  rw [wLog_56, wFindSlot_ne .copy .ood 0 0 _ _ _ _ wKey_55 (Or.inl (by decide))]
  rw [wLog_55, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_54 (Or.inr (by decide))]
  rw [wLog_54, wFindSlot_ne .copy .masked 0 9 _ _ _ _ wKey_53 (Or.inl (by decide))]
  rw [wLog_53, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_52 (Or.inr (by decide))]
  rw [wLog_52, wFindSlot_ne .copy .masked 0 8 _ _ _ _ wKey_51 (Or.inl (by decide))]
  rw [wLog_51, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_50 (Or.inr (by decide))]
  rw [wLog_50, wFindSlot_ne .copy .masked 0 7 _ _ _ _ wKey_49 (Or.inl (by decide))]
  rw [wLog_49, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_48 (Or.inr (by decide))]
  rw [wLog_48, wFindSlot_ne .copy .masked 0 6 _ _ _ _ wKey_47 (Or.inl (by decide))]
  rw [wLog_47, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_46 (Or.inr (by decide))]
  rw [wLog_46, wFindSlot_ne .copy .masked 0 5 _ _ _ _ wKey_45 (Or.inl (by decide))]
  rw [wLog_45, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_44 (Or.inr (by decide))]
  rw [wLog_44, wFindSlot_ne .copy .masked 0 4 _ _ _ _ wKey_43 (Or.inl (by decide))]
  rw [wLog_43, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_42 (Or.inr (by decide))]
  rw [wLog_42, wFindSlot_ne .copy .masked 0 3 _ _ _ _ wKey_41 (Or.inl (by decide))]
  rw [wLog_41, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_40 (Or.inr (by decide))]
  rw [wLog_40, wFindSlot_ne .copy .masked 0 2 _ _ _ _ wKey_39 (Or.inl (by decide))]
  rw [wLog_39, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_38 (Or.inr (by decide))]
  rw [wLog_38, wFindSlot_ne .copy .masked 0 1 _ _ _ _ wKey_37 (Or.inl (by decide))]
  rw [wLog_37, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_36 (Or.inr (by decide))]
  rw [wLog_36, wFindSlot_ne .copy .masked 0 0 _ _ _ _ wKey_35 (Or.inl (by decide))]
  rw [wLog_35, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_34 (Or.inr (by decide))]
  rw [wLog_34, wFindSlot_ne .copy .eta 0 0 _ _ _ _ wKey_33 (Or.inl (by decide))]
  rw [wLog_33, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_32 (Or.inr (by decide))]
  rw [wLog_32, wFindSlot_ne .copy .mu 0 0 _ _ _ _ wKey_31 (Or.inl (by decide))]
  rw [wLog_31, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_30 (Or.inr (by decide))]
  rw [wLog_30, wFindSlot_ne .copy .equality 0 9 _ _ _ _ wKey_29 (Or.inl (by decide))]
  rw [wLog_29, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_28 (Or.inr (by decide))]
  rw [wLog_28, wFindSlot_ne .copy .equality 0 8 _ _ _ _ wKey_27 (Or.inl (by decide))]
  rw [wLog_27, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_26 (Or.inr (by decide))]
  rw [wLog_26, wFindSlot_ne .copy .equality 0 7 _ _ _ _ wKey_25 (Or.inl (by decide))]
  rw [wLog_25, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_24 (Or.inr (by decide))]
  rw [wLog_24, wFindSlot_ne .copy .equality 0 6 _ _ _ _ wKey_23 (Or.inl (by decide))]
  rw [wLog_23, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_22 (Or.inr (by decide))]
  rw [wLog_22, wFindSlot_ne .copy .equality 0 5 _ _ _ _ wKey_21 (Or.inl (by decide))]
  rw [wLog_21, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_20 (Or.inr (by decide))]
  rw [wLog_20, wFindSlot_ne .copy .equality 0 4 _ _ _ _ wKey_19 (Or.inl (by decide))]
  rw [wLog_19, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_18 (Or.inr (by decide))]
  rw [wLog_18, wFindSlot_ne .copy .equality 0 3 _ _ _ _ wKey_17 (Or.inl (by decide))]
  rw [wLog_17, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_16 (Or.inr (by decide))]
  rw [wLog_16, wFindSlot_ne .copy .equality 0 2 _ _ _ _ wKey_15 (Or.inl (by decide))]
  rw [wLog_15, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_14 (Or.inr (by decide))]
  rw [wLog_14, wFindSlot_ne .copy .equality 0 1 _ _ _ _ wKey_13 (Or.inl (by decide))]
  rw [wLog_13, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_12 (Or.inr (by decide))]
  rw [wLog_12, wFindSlot_ne .copy .equality 0 0 _ _ _ _ wKey_11 (Or.inl (by decide))]
  rw [wLog_11, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_10 (Or.inr (by decide))]
  rw [wLog_10, wFindSlot_ne .copy .theta 0 0 _ _ _ _ wKey_9 (Or.inl (by decide))]
  rw [wLog_9, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_8 (Or.inr (by decide))]
  rw [wLog_8, wFindSlot_ne .copy .copy 0 4 _ _ _ _ wKey_7 (Or.inr (by decide))]
  rw [wLog_7, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_6 (Or.inr (by decide))]
  rw [wLog_6, wFindSlot_ne .copy .copy 0 3 _ _ _ _ wKey_5 (Or.inr (by decide))]
  rw [wLog_5, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_4 (Or.inr (by decide))]
  rw [wLog_4, wFindSlot_ne .copy .copy 0 2 _ _ _ _ wKey_3 (Or.inr (by decide))]
  rw [wLog_3, wFindSlot_ne .copy .copy 0 6 _ _ _ _ wKey_2 (Or.inr (by decide))]
  rw [wLog_2, wFindSlot_ne .copy .copy 0 1 _ _ _ _ wKey_1 (Or.inr (by decide))]
  rw [wLog_1, wFindSlot_eq .copy 0 _ _ _ _ wKey_0]
theorem wFindSlot_copy_1 :
    findSlot tr .copy 1 wLog = some ⟨⟨191, by decide⟩, (transDig ⟨190, by decide⟩), 0, wLog_1⟩ := by
  change findSlot tr .copy 1 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_85 (Or.inr (by decide))]
  rw [wLog_85, wFindSlot_ne .copy .finalRounds 1 5 _ _ _ _ wKey_84 (Or.inl (by decide))]
  rw [wLog_84, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_83 (Or.inr (by decide))]
  rw [wLog_83, wFindSlot_ne .copy .finalRounds 1 4 _ _ _ _ wKey_82 (Or.inl (by decide))]
  rw [wLog_82, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_81 (Or.inr (by decide))]
  rw [wLog_81, wFindSlot_ne .copy .finalRounds 1 3 _ _ _ _ wKey_80 (Or.inl (by decide))]
  rw [wLog_80, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_79 (Or.inr (by decide))]
  rw [wLog_79, wFindSlot_ne .copy .finalRounds 1 2 _ _ _ _ wKey_78 (Or.inl (by decide))]
  rw [wLog_78, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_77 (Or.inr (by decide))]
  rw [wLog_77, wFindSlot_ne .copy .finalRounds 1 1 _ _ _ _ wKey_76 (Or.inl (by decide))]
  rw [wLog_76, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_75 (Or.inr (by decide))]
  rw [wLog_75, wFindSlot_ne .copy .finalRounds 1 0 _ _ _ _ wKey_74 (Or.inl (by decide))]
  rw [wLog_74, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_73 (Or.inr (by decide))]
  rw [wLog_73, wFindSlot_ne .copy .finalBatch 1 0 _ _ _ _ wKey_72 (Or.inl (by decide))]
  rw [wLog_72, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_71 (Or.inr (by decide))]
  rw [wLog_71, wFindSlot_ne .copy .residual 1 0 _ _ _ _ wKey_70 (Or.inl (by decide))]
  rw [wLog_70, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_69 (Or.inr (by decide))]
  rw [wLog_69, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_68 (Or.inr (by decide))]
  rw [wLog_68, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_67 (Or.inr (by decide))]
  rw [wLog_67, wFindSlot_ne .copy .queries 1 0 _ _ _ _ wKey_66 (Or.inl (by decide))]
  rw [wLog_66, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_65 (Or.inr (by decide))]
  rw [wLog_65, wFindSlot_ne .copy .fold₁ 1 0 _ _ _ _ wKey_64 (Or.inl (by decide))]
  rw [wLog_64, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_63 (Or.inr (by decide))]
  rw [wLog_63, wFindSlot_ne .copy .fold₀ 1 0 _ _ _ _ wKey_62 (Or.inl (by decide))]
  rw [wLog_62, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_61 (Or.inr (by decide))]
  rw [wLog_61, wFindSlot_ne .copy .kappa 1 0 _ _ _ _ wKey_60 (Or.inl (by decide))]
  rw [wLog_60, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_59 (Or.inr (by decide))]
  rw [wLog_59, wFindSlot_ne .copy .affineBatch 1 0 _ _ _ _ wKey_58 (Or.inl (by decide))]
  rw [wLog_58, wFindSlot_ne .copy .copy 1 5 _ _ _ _ wKey_57 (Or.inr (by decide))]
  rw [wLog_57, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_56 (Or.inr (by decide))]
  rw [wLog_56, wFindSlot_ne .copy .ood 1 0 _ _ _ _ wKey_55 (Or.inl (by decide))]
  rw [wLog_55, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_54 (Or.inr (by decide))]
  rw [wLog_54, wFindSlot_ne .copy .masked 1 9 _ _ _ _ wKey_53 (Or.inl (by decide))]
  rw [wLog_53, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_52 (Or.inr (by decide))]
  rw [wLog_52, wFindSlot_ne .copy .masked 1 8 _ _ _ _ wKey_51 (Or.inl (by decide))]
  rw [wLog_51, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_50 (Or.inr (by decide))]
  rw [wLog_50, wFindSlot_ne .copy .masked 1 7 _ _ _ _ wKey_49 (Or.inl (by decide))]
  rw [wLog_49, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_48 (Or.inr (by decide))]
  rw [wLog_48, wFindSlot_ne .copy .masked 1 6 _ _ _ _ wKey_47 (Or.inl (by decide))]
  rw [wLog_47, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_46 (Or.inr (by decide))]
  rw [wLog_46, wFindSlot_ne .copy .masked 1 5 _ _ _ _ wKey_45 (Or.inl (by decide))]
  rw [wLog_45, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_44 (Or.inr (by decide))]
  rw [wLog_44, wFindSlot_ne .copy .masked 1 4 _ _ _ _ wKey_43 (Or.inl (by decide))]
  rw [wLog_43, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_42 (Or.inr (by decide))]
  rw [wLog_42, wFindSlot_ne .copy .masked 1 3 _ _ _ _ wKey_41 (Or.inl (by decide))]
  rw [wLog_41, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_40 (Or.inr (by decide))]
  rw [wLog_40, wFindSlot_ne .copy .masked 1 2 _ _ _ _ wKey_39 (Or.inl (by decide))]
  rw [wLog_39, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_38 (Or.inr (by decide))]
  rw [wLog_38, wFindSlot_ne .copy .masked 1 1 _ _ _ _ wKey_37 (Or.inl (by decide))]
  rw [wLog_37, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_36 (Or.inr (by decide))]
  rw [wLog_36, wFindSlot_ne .copy .masked 1 0 _ _ _ _ wKey_35 (Or.inl (by decide))]
  rw [wLog_35, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_34 (Or.inr (by decide))]
  rw [wLog_34, wFindSlot_ne .copy .eta 1 0 _ _ _ _ wKey_33 (Or.inl (by decide))]
  rw [wLog_33, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_32 (Or.inr (by decide))]
  rw [wLog_32, wFindSlot_ne .copy .mu 1 0 _ _ _ _ wKey_31 (Or.inl (by decide))]
  rw [wLog_31, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_30 (Or.inr (by decide))]
  rw [wLog_30, wFindSlot_ne .copy .equality 1 9 _ _ _ _ wKey_29 (Or.inl (by decide))]
  rw [wLog_29, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_28 (Or.inr (by decide))]
  rw [wLog_28, wFindSlot_ne .copy .equality 1 8 _ _ _ _ wKey_27 (Or.inl (by decide))]
  rw [wLog_27, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_26 (Or.inr (by decide))]
  rw [wLog_26, wFindSlot_ne .copy .equality 1 7 _ _ _ _ wKey_25 (Or.inl (by decide))]
  rw [wLog_25, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_24 (Or.inr (by decide))]
  rw [wLog_24, wFindSlot_ne .copy .equality 1 6 _ _ _ _ wKey_23 (Or.inl (by decide))]
  rw [wLog_23, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_22 (Or.inr (by decide))]
  rw [wLog_22, wFindSlot_ne .copy .equality 1 5 _ _ _ _ wKey_21 (Or.inl (by decide))]
  rw [wLog_21, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_20 (Or.inr (by decide))]
  rw [wLog_20, wFindSlot_ne .copy .equality 1 4 _ _ _ _ wKey_19 (Or.inl (by decide))]
  rw [wLog_19, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_18 (Or.inr (by decide))]
  rw [wLog_18, wFindSlot_ne .copy .equality 1 3 _ _ _ _ wKey_17 (Or.inl (by decide))]
  rw [wLog_17, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_16 (Or.inr (by decide))]
  rw [wLog_16, wFindSlot_ne .copy .equality 1 2 _ _ _ _ wKey_15 (Or.inl (by decide))]
  rw [wLog_15, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_14 (Or.inr (by decide))]
  rw [wLog_14, wFindSlot_ne .copy .equality 1 1 _ _ _ _ wKey_13 (Or.inl (by decide))]
  rw [wLog_13, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_12 (Or.inr (by decide))]
  rw [wLog_12, wFindSlot_ne .copy .equality 1 0 _ _ _ _ wKey_11 (Or.inl (by decide))]
  rw [wLog_11, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_10 (Or.inr (by decide))]
  rw [wLog_10, wFindSlot_ne .copy .theta 1 0 _ _ _ _ wKey_9 (Or.inl (by decide))]
  rw [wLog_9, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_8 (Or.inr (by decide))]
  rw [wLog_8, wFindSlot_ne .copy .copy 1 4 _ _ _ _ wKey_7 (Or.inr (by decide))]
  rw [wLog_7, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_6 (Or.inr (by decide))]
  rw [wLog_6, wFindSlot_ne .copy .copy 1 3 _ _ _ _ wKey_5 (Or.inr (by decide))]
  rw [wLog_5, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_4 (Or.inr (by decide))]
  rw [wLog_4, wFindSlot_ne .copy .copy 1 2 _ _ _ _ wKey_3 (Or.inr (by decide))]
  rw [wLog_3, wFindSlot_ne .copy .copy 1 6 _ _ _ _ wKey_2 (Or.inr (by decide))]
  rw [wLog_2, wFindSlot_eq .copy 1 _ _ _ _ wKey_1]
theorem wFindSlot_copy_2 :
    findSlot tr .copy 2 wLog = some ⟨⟨194, by decide⟩, (transDig ⟨193, by decide⟩), 0, wLog_3⟩ := by
  change findSlot tr .copy 2 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_85 (Or.inr (by decide))]
  rw [wLog_85, wFindSlot_ne .copy .finalRounds 2 5 _ _ _ _ wKey_84 (Or.inl (by decide))]
  rw [wLog_84, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_83 (Or.inr (by decide))]
  rw [wLog_83, wFindSlot_ne .copy .finalRounds 2 4 _ _ _ _ wKey_82 (Or.inl (by decide))]
  rw [wLog_82, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_81 (Or.inr (by decide))]
  rw [wLog_81, wFindSlot_ne .copy .finalRounds 2 3 _ _ _ _ wKey_80 (Or.inl (by decide))]
  rw [wLog_80, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_79 (Or.inr (by decide))]
  rw [wLog_79, wFindSlot_ne .copy .finalRounds 2 2 _ _ _ _ wKey_78 (Or.inl (by decide))]
  rw [wLog_78, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_77 (Or.inr (by decide))]
  rw [wLog_77, wFindSlot_ne .copy .finalRounds 2 1 _ _ _ _ wKey_76 (Or.inl (by decide))]
  rw [wLog_76, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_75 (Or.inr (by decide))]
  rw [wLog_75, wFindSlot_ne .copy .finalRounds 2 0 _ _ _ _ wKey_74 (Or.inl (by decide))]
  rw [wLog_74, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_73 (Or.inr (by decide))]
  rw [wLog_73, wFindSlot_ne .copy .finalBatch 2 0 _ _ _ _ wKey_72 (Or.inl (by decide))]
  rw [wLog_72, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_71 (Or.inr (by decide))]
  rw [wLog_71, wFindSlot_ne .copy .residual 2 0 _ _ _ _ wKey_70 (Or.inl (by decide))]
  rw [wLog_70, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_69 (Or.inr (by decide))]
  rw [wLog_69, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_68 (Or.inr (by decide))]
  rw [wLog_68, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_67 (Or.inr (by decide))]
  rw [wLog_67, wFindSlot_ne .copy .queries 2 0 _ _ _ _ wKey_66 (Or.inl (by decide))]
  rw [wLog_66, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_65 (Or.inr (by decide))]
  rw [wLog_65, wFindSlot_ne .copy .fold₁ 2 0 _ _ _ _ wKey_64 (Or.inl (by decide))]
  rw [wLog_64, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_63 (Or.inr (by decide))]
  rw [wLog_63, wFindSlot_ne .copy .fold₀ 2 0 _ _ _ _ wKey_62 (Or.inl (by decide))]
  rw [wLog_62, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_61 (Or.inr (by decide))]
  rw [wLog_61, wFindSlot_ne .copy .kappa 2 0 _ _ _ _ wKey_60 (Or.inl (by decide))]
  rw [wLog_60, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_59 (Or.inr (by decide))]
  rw [wLog_59, wFindSlot_ne .copy .affineBatch 2 0 _ _ _ _ wKey_58 (Or.inl (by decide))]
  rw [wLog_58, wFindSlot_ne .copy .copy 2 5 _ _ _ _ wKey_57 (Or.inr (by decide))]
  rw [wLog_57, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_56 (Or.inr (by decide))]
  rw [wLog_56, wFindSlot_ne .copy .ood 2 0 _ _ _ _ wKey_55 (Or.inl (by decide))]
  rw [wLog_55, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_54 (Or.inr (by decide))]
  rw [wLog_54, wFindSlot_ne .copy .masked 2 9 _ _ _ _ wKey_53 (Or.inl (by decide))]
  rw [wLog_53, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_52 (Or.inr (by decide))]
  rw [wLog_52, wFindSlot_ne .copy .masked 2 8 _ _ _ _ wKey_51 (Or.inl (by decide))]
  rw [wLog_51, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_50 (Or.inr (by decide))]
  rw [wLog_50, wFindSlot_ne .copy .masked 2 7 _ _ _ _ wKey_49 (Or.inl (by decide))]
  rw [wLog_49, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_48 (Or.inr (by decide))]
  rw [wLog_48, wFindSlot_ne .copy .masked 2 6 _ _ _ _ wKey_47 (Or.inl (by decide))]
  rw [wLog_47, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_46 (Or.inr (by decide))]
  rw [wLog_46, wFindSlot_ne .copy .masked 2 5 _ _ _ _ wKey_45 (Or.inl (by decide))]
  rw [wLog_45, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_44 (Or.inr (by decide))]
  rw [wLog_44, wFindSlot_ne .copy .masked 2 4 _ _ _ _ wKey_43 (Or.inl (by decide))]
  rw [wLog_43, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_42 (Or.inr (by decide))]
  rw [wLog_42, wFindSlot_ne .copy .masked 2 3 _ _ _ _ wKey_41 (Or.inl (by decide))]
  rw [wLog_41, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_40 (Or.inr (by decide))]
  rw [wLog_40, wFindSlot_ne .copy .masked 2 2 _ _ _ _ wKey_39 (Or.inl (by decide))]
  rw [wLog_39, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_38 (Or.inr (by decide))]
  rw [wLog_38, wFindSlot_ne .copy .masked 2 1 _ _ _ _ wKey_37 (Or.inl (by decide))]
  rw [wLog_37, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_36 (Or.inr (by decide))]
  rw [wLog_36, wFindSlot_ne .copy .masked 2 0 _ _ _ _ wKey_35 (Or.inl (by decide))]
  rw [wLog_35, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_34 (Or.inr (by decide))]
  rw [wLog_34, wFindSlot_ne .copy .eta 2 0 _ _ _ _ wKey_33 (Or.inl (by decide))]
  rw [wLog_33, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_32 (Or.inr (by decide))]
  rw [wLog_32, wFindSlot_ne .copy .mu 2 0 _ _ _ _ wKey_31 (Or.inl (by decide))]
  rw [wLog_31, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_30 (Or.inr (by decide))]
  rw [wLog_30, wFindSlot_ne .copy .equality 2 9 _ _ _ _ wKey_29 (Or.inl (by decide))]
  rw [wLog_29, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_28 (Or.inr (by decide))]
  rw [wLog_28, wFindSlot_ne .copy .equality 2 8 _ _ _ _ wKey_27 (Or.inl (by decide))]
  rw [wLog_27, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_26 (Or.inr (by decide))]
  rw [wLog_26, wFindSlot_ne .copy .equality 2 7 _ _ _ _ wKey_25 (Or.inl (by decide))]
  rw [wLog_25, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_24 (Or.inr (by decide))]
  rw [wLog_24, wFindSlot_ne .copy .equality 2 6 _ _ _ _ wKey_23 (Or.inl (by decide))]
  rw [wLog_23, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_22 (Or.inr (by decide))]
  rw [wLog_22, wFindSlot_ne .copy .equality 2 5 _ _ _ _ wKey_21 (Or.inl (by decide))]
  rw [wLog_21, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_20 (Or.inr (by decide))]
  rw [wLog_20, wFindSlot_ne .copy .equality 2 4 _ _ _ _ wKey_19 (Or.inl (by decide))]
  rw [wLog_19, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_18 (Or.inr (by decide))]
  rw [wLog_18, wFindSlot_ne .copy .equality 2 3 _ _ _ _ wKey_17 (Or.inl (by decide))]
  rw [wLog_17, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_16 (Or.inr (by decide))]
  rw [wLog_16, wFindSlot_ne .copy .equality 2 2 _ _ _ _ wKey_15 (Or.inl (by decide))]
  rw [wLog_15, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_14 (Or.inr (by decide))]
  rw [wLog_14, wFindSlot_ne .copy .equality 2 1 _ _ _ _ wKey_13 (Or.inl (by decide))]
  rw [wLog_13, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_12 (Or.inr (by decide))]
  rw [wLog_12, wFindSlot_ne .copy .equality 2 0 _ _ _ _ wKey_11 (Or.inl (by decide))]
  rw [wLog_11, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_10 (Or.inr (by decide))]
  rw [wLog_10, wFindSlot_ne .copy .theta 2 0 _ _ _ _ wKey_9 (Or.inl (by decide))]
  rw [wLog_9, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_8 (Or.inr (by decide))]
  rw [wLog_8, wFindSlot_ne .copy .copy 2 4 _ _ _ _ wKey_7 (Or.inr (by decide))]
  rw [wLog_7, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_6 (Or.inr (by decide))]
  rw [wLog_6, wFindSlot_ne .copy .copy 2 3 _ _ _ _ wKey_5 (Or.inr (by decide))]
  rw [wLog_5, wFindSlot_ne .copy .copy 2 6 _ _ _ _ wKey_4 (Or.inr (by decide))]
  rw [wLog_4, wFindSlot_eq .copy 2 _ _ _ _ wKey_3]
theorem wFindSlot_copy_3 :
    findSlot tr .copy 3 wLog = some ⟨⟨197, by decide⟩, (transDig ⟨196, by decide⟩), 0, wLog_5⟩ := by
  change findSlot tr .copy 3 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_85 (Or.inr (by decide))]
  rw [wLog_85, wFindSlot_ne .copy .finalRounds 3 5 _ _ _ _ wKey_84 (Or.inl (by decide))]
  rw [wLog_84, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_83 (Or.inr (by decide))]
  rw [wLog_83, wFindSlot_ne .copy .finalRounds 3 4 _ _ _ _ wKey_82 (Or.inl (by decide))]
  rw [wLog_82, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_81 (Or.inr (by decide))]
  rw [wLog_81, wFindSlot_ne .copy .finalRounds 3 3 _ _ _ _ wKey_80 (Or.inl (by decide))]
  rw [wLog_80, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_79 (Or.inr (by decide))]
  rw [wLog_79, wFindSlot_ne .copy .finalRounds 3 2 _ _ _ _ wKey_78 (Or.inl (by decide))]
  rw [wLog_78, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_77 (Or.inr (by decide))]
  rw [wLog_77, wFindSlot_ne .copy .finalRounds 3 1 _ _ _ _ wKey_76 (Or.inl (by decide))]
  rw [wLog_76, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_75 (Or.inr (by decide))]
  rw [wLog_75, wFindSlot_ne .copy .finalRounds 3 0 _ _ _ _ wKey_74 (Or.inl (by decide))]
  rw [wLog_74, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_73 (Or.inr (by decide))]
  rw [wLog_73, wFindSlot_ne .copy .finalBatch 3 0 _ _ _ _ wKey_72 (Or.inl (by decide))]
  rw [wLog_72, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_71 (Or.inr (by decide))]
  rw [wLog_71, wFindSlot_ne .copy .residual 3 0 _ _ _ _ wKey_70 (Or.inl (by decide))]
  rw [wLog_70, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_69 (Or.inr (by decide))]
  rw [wLog_69, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_68 (Or.inr (by decide))]
  rw [wLog_68, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_67 (Or.inr (by decide))]
  rw [wLog_67, wFindSlot_ne .copy .queries 3 0 _ _ _ _ wKey_66 (Or.inl (by decide))]
  rw [wLog_66, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_65 (Or.inr (by decide))]
  rw [wLog_65, wFindSlot_ne .copy .fold₁ 3 0 _ _ _ _ wKey_64 (Or.inl (by decide))]
  rw [wLog_64, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_63 (Or.inr (by decide))]
  rw [wLog_63, wFindSlot_ne .copy .fold₀ 3 0 _ _ _ _ wKey_62 (Or.inl (by decide))]
  rw [wLog_62, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_61 (Or.inr (by decide))]
  rw [wLog_61, wFindSlot_ne .copy .kappa 3 0 _ _ _ _ wKey_60 (Or.inl (by decide))]
  rw [wLog_60, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_59 (Or.inr (by decide))]
  rw [wLog_59, wFindSlot_ne .copy .affineBatch 3 0 _ _ _ _ wKey_58 (Or.inl (by decide))]
  rw [wLog_58, wFindSlot_ne .copy .copy 3 5 _ _ _ _ wKey_57 (Or.inr (by decide))]
  rw [wLog_57, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_56 (Or.inr (by decide))]
  rw [wLog_56, wFindSlot_ne .copy .ood 3 0 _ _ _ _ wKey_55 (Or.inl (by decide))]
  rw [wLog_55, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_54 (Or.inr (by decide))]
  rw [wLog_54, wFindSlot_ne .copy .masked 3 9 _ _ _ _ wKey_53 (Or.inl (by decide))]
  rw [wLog_53, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_52 (Or.inr (by decide))]
  rw [wLog_52, wFindSlot_ne .copy .masked 3 8 _ _ _ _ wKey_51 (Or.inl (by decide))]
  rw [wLog_51, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_50 (Or.inr (by decide))]
  rw [wLog_50, wFindSlot_ne .copy .masked 3 7 _ _ _ _ wKey_49 (Or.inl (by decide))]
  rw [wLog_49, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_48 (Or.inr (by decide))]
  rw [wLog_48, wFindSlot_ne .copy .masked 3 6 _ _ _ _ wKey_47 (Or.inl (by decide))]
  rw [wLog_47, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_46 (Or.inr (by decide))]
  rw [wLog_46, wFindSlot_ne .copy .masked 3 5 _ _ _ _ wKey_45 (Or.inl (by decide))]
  rw [wLog_45, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_44 (Or.inr (by decide))]
  rw [wLog_44, wFindSlot_ne .copy .masked 3 4 _ _ _ _ wKey_43 (Or.inl (by decide))]
  rw [wLog_43, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_42 (Or.inr (by decide))]
  rw [wLog_42, wFindSlot_ne .copy .masked 3 3 _ _ _ _ wKey_41 (Or.inl (by decide))]
  rw [wLog_41, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_40 (Or.inr (by decide))]
  rw [wLog_40, wFindSlot_ne .copy .masked 3 2 _ _ _ _ wKey_39 (Or.inl (by decide))]
  rw [wLog_39, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_38 (Or.inr (by decide))]
  rw [wLog_38, wFindSlot_ne .copy .masked 3 1 _ _ _ _ wKey_37 (Or.inl (by decide))]
  rw [wLog_37, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_36 (Or.inr (by decide))]
  rw [wLog_36, wFindSlot_ne .copy .masked 3 0 _ _ _ _ wKey_35 (Or.inl (by decide))]
  rw [wLog_35, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_34 (Or.inr (by decide))]
  rw [wLog_34, wFindSlot_ne .copy .eta 3 0 _ _ _ _ wKey_33 (Or.inl (by decide))]
  rw [wLog_33, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_32 (Or.inr (by decide))]
  rw [wLog_32, wFindSlot_ne .copy .mu 3 0 _ _ _ _ wKey_31 (Or.inl (by decide))]
  rw [wLog_31, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_30 (Or.inr (by decide))]
  rw [wLog_30, wFindSlot_ne .copy .equality 3 9 _ _ _ _ wKey_29 (Or.inl (by decide))]
  rw [wLog_29, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_28 (Or.inr (by decide))]
  rw [wLog_28, wFindSlot_ne .copy .equality 3 8 _ _ _ _ wKey_27 (Or.inl (by decide))]
  rw [wLog_27, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_26 (Or.inr (by decide))]
  rw [wLog_26, wFindSlot_ne .copy .equality 3 7 _ _ _ _ wKey_25 (Or.inl (by decide))]
  rw [wLog_25, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_24 (Or.inr (by decide))]
  rw [wLog_24, wFindSlot_ne .copy .equality 3 6 _ _ _ _ wKey_23 (Or.inl (by decide))]
  rw [wLog_23, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_22 (Or.inr (by decide))]
  rw [wLog_22, wFindSlot_ne .copy .equality 3 5 _ _ _ _ wKey_21 (Or.inl (by decide))]
  rw [wLog_21, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_20 (Or.inr (by decide))]
  rw [wLog_20, wFindSlot_ne .copy .equality 3 4 _ _ _ _ wKey_19 (Or.inl (by decide))]
  rw [wLog_19, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_18 (Or.inr (by decide))]
  rw [wLog_18, wFindSlot_ne .copy .equality 3 3 _ _ _ _ wKey_17 (Or.inl (by decide))]
  rw [wLog_17, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_16 (Or.inr (by decide))]
  rw [wLog_16, wFindSlot_ne .copy .equality 3 2 _ _ _ _ wKey_15 (Or.inl (by decide))]
  rw [wLog_15, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_14 (Or.inr (by decide))]
  rw [wLog_14, wFindSlot_ne .copy .equality 3 1 _ _ _ _ wKey_13 (Or.inl (by decide))]
  rw [wLog_13, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_12 (Or.inr (by decide))]
  rw [wLog_12, wFindSlot_ne .copy .equality 3 0 _ _ _ _ wKey_11 (Or.inl (by decide))]
  rw [wLog_11, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_10 (Or.inr (by decide))]
  rw [wLog_10, wFindSlot_ne .copy .theta 3 0 _ _ _ _ wKey_9 (Or.inl (by decide))]
  rw [wLog_9, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_8 (Or.inr (by decide))]
  rw [wLog_8, wFindSlot_ne .copy .copy 3 4 _ _ _ _ wKey_7 (Or.inr (by decide))]
  rw [wLog_7, wFindSlot_ne .copy .copy 3 6 _ _ _ _ wKey_6 (Or.inr (by decide))]
  rw [wLog_6, wFindSlot_eq .copy 3 _ _ _ _ wKey_5]
theorem wFindSlot_copy_4 :
    findSlot tr .copy 4 wLog = some ⟨⟨200, by decide⟩, (transDig ⟨199, by decide⟩), 0, wLog_7⟩ := by
  change findSlot tr .copy 4 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_85 (Or.inr (by decide))]
  rw [wLog_85, wFindSlot_ne .copy .finalRounds 4 5 _ _ _ _ wKey_84 (Or.inl (by decide))]
  rw [wLog_84, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_83 (Or.inr (by decide))]
  rw [wLog_83, wFindSlot_ne .copy .finalRounds 4 4 _ _ _ _ wKey_82 (Or.inl (by decide))]
  rw [wLog_82, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_81 (Or.inr (by decide))]
  rw [wLog_81, wFindSlot_ne .copy .finalRounds 4 3 _ _ _ _ wKey_80 (Or.inl (by decide))]
  rw [wLog_80, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_79 (Or.inr (by decide))]
  rw [wLog_79, wFindSlot_ne .copy .finalRounds 4 2 _ _ _ _ wKey_78 (Or.inl (by decide))]
  rw [wLog_78, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_77 (Or.inr (by decide))]
  rw [wLog_77, wFindSlot_ne .copy .finalRounds 4 1 _ _ _ _ wKey_76 (Or.inl (by decide))]
  rw [wLog_76, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_75 (Or.inr (by decide))]
  rw [wLog_75, wFindSlot_ne .copy .finalRounds 4 0 _ _ _ _ wKey_74 (Or.inl (by decide))]
  rw [wLog_74, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_73 (Or.inr (by decide))]
  rw [wLog_73, wFindSlot_ne .copy .finalBatch 4 0 _ _ _ _ wKey_72 (Or.inl (by decide))]
  rw [wLog_72, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_71 (Or.inr (by decide))]
  rw [wLog_71, wFindSlot_ne .copy .residual 4 0 _ _ _ _ wKey_70 (Or.inl (by decide))]
  rw [wLog_70, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_69 (Or.inr (by decide))]
  rw [wLog_69, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_68 (Or.inr (by decide))]
  rw [wLog_68, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_67 (Or.inr (by decide))]
  rw [wLog_67, wFindSlot_ne .copy .queries 4 0 _ _ _ _ wKey_66 (Or.inl (by decide))]
  rw [wLog_66, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_65 (Or.inr (by decide))]
  rw [wLog_65, wFindSlot_ne .copy .fold₁ 4 0 _ _ _ _ wKey_64 (Or.inl (by decide))]
  rw [wLog_64, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_63 (Or.inr (by decide))]
  rw [wLog_63, wFindSlot_ne .copy .fold₀ 4 0 _ _ _ _ wKey_62 (Or.inl (by decide))]
  rw [wLog_62, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_61 (Or.inr (by decide))]
  rw [wLog_61, wFindSlot_ne .copy .kappa 4 0 _ _ _ _ wKey_60 (Or.inl (by decide))]
  rw [wLog_60, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_59 (Or.inr (by decide))]
  rw [wLog_59, wFindSlot_ne .copy .affineBatch 4 0 _ _ _ _ wKey_58 (Or.inl (by decide))]
  rw [wLog_58, wFindSlot_ne .copy .copy 4 5 _ _ _ _ wKey_57 (Or.inr (by decide))]
  rw [wLog_57, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_56 (Or.inr (by decide))]
  rw [wLog_56, wFindSlot_ne .copy .ood 4 0 _ _ _ _ wKey_55 (Or.inl (by decide))]
  rw [wLog_55, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_54 (Or.inr (by decide))]
  rw [wLog_54, wFindSlot_ne .copy .masked 4 9 _ _ _ _ wKey_53 (Or.inl (by decide))]
  rw [wLog_53, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_52 (Or.inr (by decide))]
  rw [wLog_52, wFindSlot_ne .copy .masked 4 8 _ _ _ _ wKey_51 (Or.inl (by decide))]
  rw [wLog_51, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_50 (Or.inr (by decide))]
  rw [wLog_50, wFindSlot_ne .copy .masked 4 7 _ _ _ _ wKey_49 (Or.inl (by decide))]
  rw [wLog_49, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_48 (Or.inr (by decide))]
  rw [wLog_48, wFindSlot_ne .copy .masked 4 6 _ _ _ _ wKey_47 (Or.inl (by decide))]
  rw [wLog_47, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_46 (Or.inr (by decide))]
  rw [wLog_46, wFindSlot_ne .copy .masked 4 5 _ _ _ _ wKey_45 (Or.inl (by decide))]
  rw [wLog_45, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_44 (Or.inr (by decide))]
  rw [wLog_44, wFindSlot_ne .copy .masked 4 4 _ _ _ _ wKey_43 (Or.inl (by decide))]
  rw [wLog_43, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_42 (Or.inr (by decide))]
  rw [wLog_42, wFindSlot_ne .copy .masked 4 3 _ _ _ _ wKey_41 (Or.inl (by decide))]
  rw [wLog_41, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_40 (Or.inr (by decide))]
  rw [wLog_40, wFindSlot_ne .copy .masked 4 2 _ _ _ _ wKey_39 (Or.inl (by decide))]
  rw [wLog_39, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_38 (Or.inr (by decide))]
  rw [wLog_38, wFindSlot_ne .copy .masked 4 1 _ _ _ _ wKey_37 (Or.inl (by decide))]
  rw [wLog_37, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_36 (Or.inr (by decide))]
  rw [wLog_36, wFindSlot_ne .copy .masked 4 0 _ _ _ _ wKey_35 (Or.inl (by decide))]
  rw [wLog_35, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_34 (Or.inr (by decide))]
  rw [wLog_34, wFindSlot_ne .copy .eta 4 0 _ _ _ _ wKey_33 (Or.inl (by decide))]
  rw [wLog_33, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_32 (Or.inr (by decide))]
  rw [wLog_32, wFindSlot_ne .copy .mu 4 0 _ _ _ _ wKey_31 (Or.inl (by decide))]
  rw [wLog_31, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_30 (Or.inr (by decide))]
  rw [wLog_30, wFindSlot_ne .copy .equality 4 9 _ _ _ _ wKey_29 (Or.inl (by decide))]
  rw [wLog_29, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_28 (Or.inr (by decide))]
  rw [wLog_28, wFindSlot_ne .copy .equality 4 8 _ _ _ _ wKey_27 (Or.inl (by decide))]
  rw [wLog_27, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_26 (Or.inr (by decide))]
  rw [wLog_26, wFindSlot_ne .copy .equality 4 7 _ _ _ _ wKey_25 (Or.inl (by decide))]
  rw [wLog_25, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_24 (Or.inr (by decide))]
  rw [wLog_24, wFindSlot_ne .copy .equality 4 6 _ _ _ _ wKey_23 (Or.inl (by decide))]
  rw [wLog_23, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_22 (Or.inr (by decide))]
  rw [wLog_22, wFindSlot_ne .copy .equality 4 5 _ _ _ _ wKey_21 (Or.inl (by decide))]
  rw [wLog_21, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_20 (Or.inr (by decide))]
  rw [wLog_20, wFindSlot_ne .copy .equality 4 4 _ _ _ _ wKey_19 (Or.inl (by decide))]
  rw [wLog_19, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_18 (Or.inr (by decide))]
  rw [wLog_18, wFindSlot_ne .copy .equality 4 3 _ _ _ _ wKey_17 (Or.inl (by decide))]
  rw [wLog_17, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_16 (Or.inr (by decide))]
  rw [wLog_16, wFindSlot_ne .copy .equality 4 2 _ _ _ _ wKey_15 (Or.inl (by decide))]
  rw [wLog_15, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_14 (Or.inr (by decide))]
  rw [wLog_14, wFindSlot_ne .copy .equality 4 1 _ _ _ _ wKey_13 (Or.inl (by decide))]
  rw [wLog_13, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_12 (Or.inr (by decide))]
  rw [wLog_12, wFindSlot_ne .copy .equality 4 0 _ _ _ _ wKey_11 (Or.inl (by decide))]
  rw [wLog_11, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_10 (Or.inr (by decide))]
  rw [wLog_10, wFindSlot_ne .copy .theta 4 0 _ _ _ _ wKey_9 (Or.inl (by decide))]
  rw [wLog_9, wFindSlot_ne .copy .copy 4 6 _ _ _ _ wKey_8 (Or.inr (by decide))]
  rw [wLog_8, wFindSlot_eq .copy 4 _ _ _ _ wKey_7]
theorem wFindSlot_theta_0 :
    findSlot tr .theta 0 wLog = some ⟨⟨203, by decide⟩, (transDig ⟨202, by decide⟩), wRoot2, wLog_9⟩ := by
  change findSlot tr .theta 0 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .theta .copy 0 6 _ _ _ _ wKey_85 (Or.inl (by decide))]
  rw [wLog_85, wFindSlot_ne .theta .finalRounds 0 5 _ _ _ _ wKey_84 (Or.inl (by decide))]
  rw [wLog_84, wFindSlot_ne .theta .copy 0 6 _ _ _ _ wKey_83 (Or.inl (by decide))]
  rw [wLog_83, wFindSlot_ne .theta .finalRounds 0 4 _ _ _ _ wKey_82 (Or.inl (by decide))]
  rw [wLog_82, wFindSlot_ne .theta .copy 0 6 _ _ _ _ wKey_81 (Or.inl (by decide))]
  rw [wLog_81, wFindSlot_ne .theta .finalRounds 0 3 _ _ _ _ wKey_80 (Or.inl (by decide))]
  rw [wLog_80, wFindSlot_ne .theta .copy 0 6 _ _ _ _ wKey_79 (Or.inl (by decide))]
  rw [wLog_79, wFindSlot_ne .theta .finalRounds 0 2 _ _ _ _ wKey_78 (Or.inl (by decide))]
  rw [wLog_78, wFindSlot_ne .theta .copy 0 6 _ _ _ _ wKey_77 (Or.inl (by decide))]
  rw [wLog_77, wFindSlot_ne .theta .finalRounds 0 1 _ _ _ _ wKey_76 (Or.inl (by decide))]
  rw [wLog_76, wFindSlot_ne .theta .copy 0 6 _ _ _ _ wKey_75 (Or.inl (by decide))]
  rw [wLog_75, wFindSlot_ne .theta .finalRounds 0 0 _ _ _ _ wKey_74 (Or.inl (by decide))]
  rw [wLog_74, wFindSlot_ne .theta .copy 0 6 _ _ _ _ wKey_73 (Or.inl (by decide))]
  rw [wLog_73, wFindSlot_ne .theta .finalBatch 0 0 _ _ _ _ wKey_72 (Or.inl (by decide))]
  rw [wLog_72, wFindSlot_ne .theta .copy 0 6 _ _ _ _ wKey_71 (Or.inl (by decide))]
  rw [wLog_71, wFindSlot_ne .theta .residual 0 0 _ _ _ _ wKey_70 (Or.inl (by decide))]
  rw [wLog_70, wFindSlot_ne .theta .copy 0 6 _ _ _ _ wKey_69 (Or.inl (by decide))]
  rw [wLog_69, wFindSlot_ne .theta .copy 0 6 _ _ _ _ wKey_68 (Or.inl (by decide))]
  rw [wLog_68, wFindSlot_ne .theta .copy 0 6 _ _ _ _ wKey_67 (Or.inl (by decide))]
  rw [wLog_67, wFindSlot_ne .theta .queries 0 0 _ _ _ _ wKey_66 (Or.inl (by decide))]
  rw [wLog_66, wFindSlot_ne .theta .copy 0 6 _ _ _ _ wKey_65 (Or.inl (by decide))]
  rw [wLog_65, wFindSlot_ne .theta .fold₁ 0 0 _ _ _ _ wKey_64 (Or.inl (by decide))]
  rw [wLog_64, wFindSlot_ne .theta .copy 0 6 _ _ _ _ wKey_63 (Or.inl (by decide))]
  rw [wLog_63, wFindSlot_ne .theta .fold₀ 0 0 _ _ _ _ wKey_62 (Or.inl (by decide))]
  rw [wLog_62, wFindSlot_ne .theta .copy 0 6 _ _ _ _ wKey_61 (Or.inl (by decide))]
  rw [wLog_61, wFindSlot_ne .theta .kappa 0 0 _ _ _ _ wKey_60 (Or.inl (by decide))]
  rw [wLog_60, wFindSlot_ne .theta .copy 0 6 _ _ _ _ wKey_59 (Or.inl (by decide))]
  rw [wLog_59, wFindSlot_ne .theta .affineBatch 0 0 _ _ _ _ wKey_58 (Or.inl (by decide))]
  rw [wLog_58, wFindSlot_ne .theta .copy 0 5 _ _ _ _ wKey_57 (Or.inl (by decide))]
  rw [wLog_57, wFindSlot_ne .theta .copy 0 6 _ _ _ _ wKey_56 (Or.inl (by decide))]
  rw [wLog_56, wFindSlot_ne .theta .ood 0 0 _ _ _ _ wKey_55 (Or.inl (by decide))]
  rw [wLog_55, wFindSlot_ne .theta .copy 0 6 _ _ _ _ wKey_54 (Or.inl (by decide))]
  rw [wLog_54, wFindSlot_ne .theta .masked 0 9 _ _ _ _ wKey_53 (Or.inl (by decide))]
  rw [wLog_53, wFindSlot_ne .theta .copy 0 6 _ _ _ _ wKey_52 (Or.inl (by decide))]
  rw [wLog_52, wFindSlot_ne .theta .masked 0 8 _ _ _ _ wKey_51 (Or.inl (by decide))]
  rw [wLog_51, wFindSlot_ne .theta .copy 0 6 _ _ _ _ wKey_50 (Or.inl (by decide))]
  rw [wLog_50, wFindSlot_ne .theta .masked 0 7 _ _ _ _ wKey_49 (Or.inl (by decide))]
  rw [wLog_49, wFindSlot_ne .theta .copy 0 6 _ _ _ _ wKey_48 (Or.inl (by decide))]
  rw [wLog_48, wFindSlot_ne .theta .masked 0 6 _ _ _ _ wKey_47 (Or.inl (by decide))]
  rw [wLog_47, wFindSlot_ne .theta .copy 0 6 _ _ _ _ wKey_46 (Or.inl (by decide))]
  rw [wLog_46, wFindSlot_ne .theta .masked 0 5 _ _ _ _ wKey_45 (Or.inl (by decide))]
  rw [wLog_45, wFindSlot_ne .theta .copy 0 6 _ _ _ _ wKey_44 (Or.inl (by decide))]
  rw [wLog_44, wFindSlot_ne .theta .masked 0 4 _ _ _ _ wKey_43 (Or.inl (by decide))]
  rw [wLog_43, wFindSlot_ne .theta .copy 0 6 _ _ _ _ wKey_42 (Or.inl (by decide))]
  rw [wLog_42, wFindSlot_ne .theta .masked 0 3 _ _ _ _ wKey_41 (Or.inl (by decide))]
  rw [wLog_41, wFindSlot_ne .theta .copy 0 6 _ _ _ _ wKey_40 (Or.inl (by decide))]
  rw [wLog_40, wFindSlot_ne .theta .masked 0 2 _ _ _ _ wKey_39 (Or.inl (by decide))]
  rw [wLog_39, wFindSlot_ne .theta .copy 0 6 _ _ _ _ wKey_38 (Or.inl (by decide))]
  rw [wLog_38, wFindSlot_ne .theta .masked 0 1 _ _ _ _ wKey_37 (Or.inl (by decide))]
  rw [wLog_37, wFindSlot_ne .theta .copy 0 6 _ _ _ _ wKey_36 (Or.inl (by decide))]
  rw [wLog_36, wFindSlot_ne .theta .masked 0 0 _ _ _ _ wKey_35 (Or.inl (by decide))]
  rw [wLog_35, wFindSlot_ne .theta .copy 0 6 _ _ _ _ wKey_34 (Or.inl (by decide))]
  rw [wLog_34, wFindSlot_ne .theta .eta 0 0 _ _ _ _ wKey_33 (Or.inl (by decide))]
  rw [wLog_33, wFindSlot_ne .theta .copy 0 6 _ _ _ _ wKey_32 (Or.inl (by decide))]
  rw [wLog_32, wFindSlot_ne .theta .mu 0 0 _ _ _ _ wKey_31 (Or.inl (by decide))]
  rw [wLog_31, wFindSlot_ne .theta .copy 0 6 _ _ _ _ wKey_30 (Or.inl (by decide))]
  rw [wLog_30, wFindSlot_ne .theta .equality 0 9 _ _ _ _ wKey_29 (Or.inl (by decide))]
  rw [wLog_29, wFindSlot_ne .theta .copy 0 6 _ _ _ _ wKey_28 (Or.inl (by decide))]
  rw [wLog_28, wFindSlot_ne .theta .equality 0 8 _ _ _ _ wKey_27 (Or.inl (by decide))]
  rw [wLog_27, wFindSlot_ne .theta .copy 0 6 _ _ _ _ wKey_26 (Or.inl (by decide))]
  rw [wLog_26, wFindSlot_ne .theta .equality 0 7 _ _ _ _ wKey_25 (Or.inl (by decide))]
  rw [wLog_25, wFindSlot_ne .theta .copy 0 6 _ _ _ _ wKey_24 (Or.inl (by decide))]
  rw [wLog_24, wFindSlot_ne .theta .equality 0 6 _ _ _ _ wKey_23 (Or.inl (by decide))]
  rw [wLog_23, wFindSlot_ne .theta .copy 0 6 _ _ _ _ wKey_22 (Or.inl (by decide))]
  rw [wLog_22, wFindSlot_ne .theta .equality 0 5 _ _ _ _ wKey_21 (Or.inl (by decide))]
  rw [wLog_21, wFindSlot_ne .theta .copy 0 6 _ _ _ _ wKey_20 (Or.inl (by decide))]
  rw [wLog_20, wFindSlot_ne .theta .equality 0 4 _ _ _ _ wKey_19 (Or.inl (by decide))]
  rw [wLog_19, wFindSlot_ne .theta .copy 0 6 _ _ _ _ wKey_18 (Or.inl (by decide))]
  rw [wLog_18, wFindSlot_ne .theta .equality 0 3 _ _ _ _ wKey_17 (Or.inl (by decide))]
  rw [wLog_17, wFindSlot_ne .theta .copy 0 6 _ _ _ _ wKey_16 (Or.inl (by decide))]
  rw [wLog_16, wFindSlot_ne .theta .equality 0 2 _ _ _ _ wKey_15 (Or.inl (by decide))]
  rw [wLog_15, wFindSlot_ne .theta .copy 0 6 _ _ _ _ wKey_14 (Or.inl (by decide))]
  rw [wLog_14, wFindSlot_ne .theta .equality 0 1 _ _ _ _ wKey_13 (Or.inl (by decide))]
  rw [wLog_13, wFindSlot_ne .theta .copy 0 6 _ _ _ _ wKey_12 (Or.inl (by decide))]
  rw [wLog_12, wFindSlot_ne .theta .equality 0 0 _ _ _ _ wKey_11 (Or.inl (by decide))]
  rw [wLog_11, wFindSlot_ne .theta .copy 0 6 _ _ _ _ wKey_10 (Or.inl (by decide))]
  rw [wLog_10, wFindSlot_eq .theta 0 _ _ _ _ wKey_9]
theorem wFindSlot_equality_0 :
    findSlot tr .equality 0 wLog = some ⟨⟨206, by decide⟩, (transDig ⟨205, by decide⟩), 0, wLog_11⟩ := by
  change findSlot tr .equality 0 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .equality .copy 0 6 _ _ _ _ wKey_85 (Or.inl (by decide))]
  rw [wLog_85, wFindSlot_ne .equality .finalRounds 0 5 _ _ _ _ wKey_84 (Or.inl (by decide))]
  rw [wLog_84, wFindSlot_ne .equality .copy 0 6 _ _ _ _ wKey_83 (Or.inl (by decide))]
  rw [wLog_83, wFindSlot_ne .equality .finalRounds 0 4 _ _ _ _ wKey_82 (Or.inl (by decide))]
  rw [wLog_82, wFindSlot_ne .equality .copy 0 6 _ _ _ _ wKey_81 (Or.inl (by decide))]
  rw [wLog_81, wFindSlot_ne .equality .finalRounds 0 3 _ _ _ _ wKey_80 (Or.inl (by decide))]
  rw [wLog_80, wFindSlot_ne .equality .copy 0 6 _ _ _ _ wKey_79 (Or.inl (by decide))]
  rw [wLog_79, wFindSlot_ne .equality .finalRounds 0 2 _ _ _ _ wKey_78 (Or.inl (by decide))]
  rw [wLog_78, wFindSlot_ne .equality .copy 0 6 _ _ _ _ wKey_77 (Or.inl (by decide))]
  rw [wLog_77, wFindSlot_ne .equality .finalRounds 0 1 _ _ _ _ wKey_76 (Or.inl (by decide))]
  rw [wLog_76, wFindSlot_ne .equality .copy 0 6 _ _ _ _ wKey_75 (Or.inl (by decide))]
  rw [wLog_75, wFindSlot_ne .equality .finalRounds 0 0 _ _ _ _ wKey_74 (Or.inl (by decide))]
  rw [wLog_74, wFindSlot_ne .equality .copy 0 6 _ _ _ _ wKey_73 (Or.inl (by decide))]
  rw [wLog_73, wFindSlot_ne .equality .finalBatch 0 0 _ _ _ _ wKey_72 (Or.inl (by decide))]
  rw [wLog_72, wFindSlot_ne .equality .copy 0 6 _ _ _ _ wKey_71 (Or.inl (by decide))]
  rw [wLog_71, wFindSlot_ne .equality .residual 0 0 _ _ _ _ wKey_70 (Or.inl (by decide))]
  rw [wLog_70, wFindSlot_ne .equality .copy 0 6 _ _ _ _ wKey_69 (Or.inl (by decide))]
  rw [wLog_69, wFindSlot_ne .equality .copy 0 6 _ _ _ _ wKey_68 (Or.inl (by decide))]
  rw [wLog_68, wFindSlot_ne .equality .copy 0 6 _ _ _ _ wKey_67 (Or.inl (by decide))]
  rw [wLog_67, wFindSlot_ne .equality .queries 0 0 _ _ _ _ wKey_66 (Or.inl (by decide))]
  rw [wLog_66, wFindSlot_ne .equality .copy 0 6 _ _ _ _ wKey_65 (Or.inl (by decide))]
  rw [wLog_65, wFindSlot_ne .equality .fold₁ 0 0 _ _ _ _ wKey_64 (Or.inl (by decide))]
  rw [wLog_64, wFindSlot_ne .equality .copy 0 6 _ _ _ _ wKey_63 (Or.inl (by decide))]
  rw [wLog_63, wFindSlot_ne .equality .fold₀ 0 0 _ _ _ _ wKey_62 (Or.inl (by decide))]
  rw [wLog_62, wFindSlot_ne .equality .copy 0 6 _ _ _ _ wKey_61 (Or.inl (by decide))]
  rw [wLog_61, wFindSlot_ne .equality .kappa 0 0 _ _ _ _ wKey_60 (Or.inl (by decide))]
  rw [wLog_60, wFindSlot_ne .equality .copy 0 6 _ _ _ _ wKey_59 (Or.inl (by decide))]
  rw [wLog_59, wFindSlot_ne .equality .affineBatch 0 0 _ _ _ _ wKey_58 (Or.inl (by decide))]
  rw [wLog_58, wFindSlot_ne .equality .copy 0 5 _ _ _ _ wKey_57 (Or.inl (by decide))]
  rw [wLog_57, wFindSlot_ne .equality .copy 0 6 _ _ _ _ wKey_56 (Or.inl (by decide))]
  rw [wLog_56, wFindSlot_ne .equality .ood 0 0 _ _ _ _ wKey_55 (Or.inl (by decide))]
  rw [wLog_55, wFindSlot_ne .equality .copy 0 6 _ _ _ _ wKey_54 (Or.inl (by decide))]
  rw [wLog_54, wFindSlot_ne .equality .masked 0 9 _ _ _ _ wKey_53 (Or.inl (by decide))]
  rw [wLog_53, wFindSlot_ne .equality .copy 0 6 _ _ _ _ wKey_52 (Or.inl (by decide))]
  rw [wLog_52, wFindSlot_ne .equality .masked 0 8 _ _ _ _ wKey_51 (Or.inl (by decide))]
  rw [wLog_51, wFindSlot_ne .equality .copy 0 6 _ _ _ _ wKey_50 (Or.inl (by decide))]
  rw [wLog_50, wFindSlot_ne .equality .masked 0 7 _ _ _ _ wKey_49 (Or.inl (by decide))]
  rw [wLog_49, wFindSlot_ne .equality .copy 0 6 _ _ _ _ wKey_48 (Or.inl (by decide))]
  rw [wLog_48, wFindSlot_ne .equality .masked 0 6 _ _ _ _ wKey_47 (Or.inl (by decide))]
  rw [wLog_47, wFindSlot_ne .equality .copy 0 6 _ _ _ _ wKey_46 (Or.inl (by decide))]
  rw [wLog_46, wFindSlot_ne .equality .masked 0 5 _ _ _ _ wKey_45 (Or.inl (by decide))]
  rw [wLog_45, wFindSlot_ne .equality .copy 0 6 _ _ _ _ wKey_44 (Or.inl (by decide))]
  rw [wLog_44, wFindSlot_ne .equality .masked 0 4 _ _ _ _ wKey_43 (Or.inl (by decide))]
  rw [wLog_43, wFindSlot_ne .equality .copy 0 6 _ _ _ _ wKey_42 (Or.inl (by decide))]
  rw [wLog_42, wFindSlot_ne .equality .masked 0 3 _ _ _ _ wKey_41 (Or.inl (by decide))]
  rw [wLog_41, wFindSlot_ne .equality .copy 0 6 _ _ _ _ wKey_40 (Or.inl (by decide))]
  rw [wLog_40, wFindSlot_ne .equality .masked 0 2 _ _ _ _ wKey_39 (Or.inl (by decide))]
  rw [wLog_39, wFindSlot_ne .equality .copy 0 6 _ _ _ _ wKey_38 (Or.inl (by decide))]
  rw [wLog_38, wFindSlot_ne .equality .masked 0 1 _ _ _ _ wKey_37 (Or.inl (by decide))]
  rw [wLog_37, wFindSlot_ne .equality .copy 0 6 _ _ _ _ wKey_36 (Or.inl (by decide))]
  rw [wLog_36, wFindSlot_ne .equality .masked 0 0 _ _ _ _ wKey_35 (Or.inl (by decide))]
  rw [wLog_35, wFindSlot_ne .equality .copy 0 6 _ _ _ _ wKey_34 (Or.inl (by decide))]
  rw [wLog_34, wFindSlot_ne .equality .eta 0 0 _ _ _ _ wKey_33 (Or.inl (by decide))]
  rw [wLog_33, wFindSlot_ne .equality .copy 0 6 _ _ _ _ wKey_32 (Or.inl (by decide))]
  rw [wLog_32, wFindSlot_ne .equality .mu 0 0 _ _ _ _ wKey_31 (Or.inl (by decide))]
  rw [wLog_31, wFindSlot_ne .equality .copy 0 6 _ _ _ _ wKey_30 (Or.inl (by decide))]
  rw [wLog_30, wFindSlot_ne .equality .equality 0 9 _ _ _ _ wKey_29 (Or.inr (by decide))]
  rw [wLog_29, wFindSlot_ne .equality .copy 0 6 _ _ _ _ wKey_28 (Or.inl (by decide))]
  rw [wLog_28, wFindSlot_ne .equality .equality 0 8 _ _ _ _ wKey_27 (Or.inr (by decide))]
  rw [wLog_27, wFindSlot_ne .equality .copy 0 6 _ _ _ _ wKey_26 (Or.inl (by decide))]
  rw [wLog_26, wFindSlot_ne .equality .equality 0 7 _ _ _ _ wKey_25 (Or.inr (by decide))]
  rw [wLog_25, wFindSlot_ne .equality .copy 0 6 _ _ _ _ wKey_24 (Or.inl (by decide))]
  rw [wLog_24, wFindSlot_ne .equality .equality 0 6 _ _ _ _ wKey_23 (Or.inr (by decide))]
  rw [wLog_23, wFindSlot_ne .equality .copy 0 6 _ _ _ _ wKey_22 (Or.inl (by decide))]
  rw [wLog_22, wFindSlot_ne .equality .equality 0 5 _ _ _ _ wKey_21 (Or.inr (by decide))]
  rw [wLog_21, wFindSlot_ne .equality .copy 0 6 _ _ _ _ wKey_20 (Or.inl (by decide))]
  rw [wLog_20, wFindSlot_ne .equality .equality 0 4 _ _ _ _ wKey_19 (Or.inr (by decide))]
  rw [wLog_19, wFindSlot_ne .equality .copy 0 6 _ _ _ _ wKey_18 (Or.inl (by decide))]
  rw [wLog_18, wFindSlot_ne .equality .equality 0 3 _ _ _ _ wKey_17 (Or.inr (by decide))]
  rw [wLog_17, wFindSlot_ne .equality .copy 0 6 _ _ _ _ wKey_16 (Or.inl (by decide))]
  rw [wLog_16, wFindSlot_ne .equality .equality 0 2 _ _ _ _ wKey_15 (Or.inr (by decide))]
  rw [wLog_15, wFindSlot_ne .equality .copy 0 6 _ _ _ _ wKey_14 (Or.inl (by decide))]
  rw [wLog_14, wFindSlot_ne .equality .equality 0 1 _ _ _ _ wKey_13 (Or.inr (by decide))]
  rw [wLog_13, wFindSlot_ne .equality .copy 0 6 _ _ _ _ wKey_12 (Or.inl (by decide))]
  rw [wLog_12, wFindSlot_eq .equality 0 _ _ _ _ wKey_11]
theorem wFindSlot_equality_1 :
    findSlot tr .equality 1 wLog = some ⟨⟨209, by decide⟩, (transDig ⟨208, by decide⟩), 0, wLog_13⟩ := by
  change findSlot tr .equality 1 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .equality .copy 1 6 _ _ _ _ wKey_85 (Or.inl (by decide))]
  rw [wLog_85, wFindSlot_ne .equality .finalRounds 1 5 _ _ _ _ wKey_84 (Or.inl (by decide))]
  rw [wLog_84, wFindSlot_ne .equality .copy 1 6 _ _ _ _ wKey_83 (Or.inl (by decide))]
  rw [wLog_83, wFindSlot_ne .equality .finalRounds 1 4 _ _ _ _ wKey_82 (Or.inl (by decide))]
  rw [wLog_82, wFindSlot_ne .equality .copy 1 6 _ _ _ _ wKey_81 (Or.inl (by decide))]
  rw [wLog_81, wFindSlot_ne .equality .finalRounds 1 3 _ _ _ _ wKey_80 (Or.inl (by decide))]
  rw [wLog_80, wFindSlot_ne .equality .copy 1 6 _ _ _ _ wKey_79 (Or.inl (by decide))]
  rw [wLog_79, wFindSlot_ne .equality .finalRounds 1 2 _ _ _ _ wKey_78 (Or.inl (by decide))]
  rw [wLog_78, wFindSlot_ne .equality .copy 1 6 _ _ _ _ wKey_77 (Or.inl (by decide))]
  rw [wLog_77, wFindSlot_ne .equality .finalRounds 1 1 _ _ _ _ wKey_76 (Or.inl (by decide))]
  rw [wLog_76, wFindSlot_ne .equality .copy 1 6 _ _ _ _ wKey_75 (Or.inl (by decide))]
  rw [wLog_75, wFindSlot_ne .equality .finalRounds 1 0 _ _ _ _ wKey_74 (Or.inl (by decide))]
  rw [wLog_74, wFindSlot_ne .equality .copy 1 6 _ _ _ _ wKey_73 (Or.inl (by decide))]
  rw [wLog_73, wFindSlot_ne .equality .finalBatch 1 0 _ _ _ _ wKey_72 (Or.inl (by decide))]
  rw [wLog_72, wFindSlot_ne .equality .copy 1 6 _ _ _ _ wKey_71 (Or.inl (by decide))]
  rw [wLog_71, wFindSlot_ne .equality .residual 1 0 _ _ _ _ wKey_70 (Or.inl (by decide))]
  rw [wLog_70, wFindSlot_ne .equality .copy 1 6 _ _ _ _ wKey_69 (Or.inl (by decide))]
  rw [wLog_69, wFindSlot_ne .equality .copy 1 6 _ _ _ _ wKey_68 (Or.inl (by decide))]
  rw [wLog_68, wFindSlot_ne .equality .copy 1 6 _ _ _ _ wKey_67 (Or.inl (by decide))]
  rw [wLog_67, wFindSlot_ne .equality .queries 1 0 _ _ _ _ wKey_66 (Or.inl (by decide))]
  rw [wLog_66, wFindSlot_ne .equality .copy 1 6 _ _ _ _ wKey_65 (Or.inl (by decide))]
  rw [wLog_65, wFindSlot_ne .equality .fold₁ 1 0 _ _ _ _ wKey_64 (Or.inl (by decide))]
  rw [wLog_64, wFindSlot_ne .equality .copy 1 6 _ _ _ _ wKey_63 (Or.inl (by decide))]
  rw [wLog_63, wFindSlot_ne .equality .fold₀ 1 0 _ _ _ _ wKey_62 (Or.inl (by decide))]
  rw [wLog_62, wFindSlot_ne .equality .copy 1 6 _ _ _ _ wKey_61 (Or.inl (by decide))]
  rw [wLog_61, wFindSlot_ne .equality .kappa 1 0 _ _ _ _ wKey_60 (Or.inl (by decide))]
  rw [wLog_60, wFindSlot_ne .equality .copy 1 6 _ _ _ _ wKey_59 (Or.inl (by decide))]
  rw [wLog_59, wFindSlot_ne .equality .affineBatch 1 0 _ _ _ _ wKey_58 (Or.inl (by decide))]
  rw [wLog_58, wFindSlot_ne .equality .copy 1 5 _ _ _ _ wKey_57 (Or.inl (by decide))]
  rw [wLog_57, wFindSlot_ne .equality .copy 1 6 _ _ _ _ wKey_56 (Or.inl (by decide))]
  rw [wLog_56, wFindSlot_ne .equality .ood 1 0 _ _ _ _ wKey_55 (Or.inl (by decide))]
  rw [wLog_55, wFindSlot_ne .equality .copy 1 6 _ _ _ _ wKey_54 (Or.inl (by decide))]
  rw [wLog_54, wFindSlot_ne .equality .masked 1 9 _ _ _ _ wKey_53 (Or.inl (by decide))]
  rw [wLog_53, wFindSlot_ne .equality .copy 1 6 _ _ _ _ wKey_52 (Or.inl (by decide))]
  rw [wLog_52, wFindSlot_ne .equality .masked 1 8 _ _ _ _ wKey_51 (Or.inl (by decide))]
  rw [wLog_51, wFindSlot_ne .equality .copy 1 6 _ _ _ _ wKey_50 (Or.inl (by decide))]
  rw [wLog_50, wFindSlot_ne .equality .masked 1 7 _ _ _ _ wKey_49 (Or.inl (by decide))]
  rw [wLog_49, wFindSlot_ne .equality .copy 1 6 _ _ _ _ wKey_48 (Or.inl (by decide))]
  rw [wLog_48, wFindSlot_ne .equality .masked 1 6 _ _ _ _ wKey_47 (Or.inl (by decide))]
  rw [wLog_47, wFindSlot_ne .equality .copy 1 6 _ _ _ _ wKey_46 (Or.inl (by decide))]
  rw [wLog_46, wFindSlot_ne .equality .masked 1 5 _ _ _ _ wKey_45 (Or.inl (by decide))]
  rw [wLog_45, wFindSlot_ne .equality .copy 1 6 _ _ _ _ wKey_44 (Or.inl (by decide))]
  rw [wLog_44, wFindSlot_ne .equality .masked 1 4 _ _ _ _ wKey_43 (Or.inl (by decide))]
  rw [wLog_43, wFindSlot_ne .equality .copy 1 6 _ _ _ _ wKey_42 (Or.inl (by decide))]
  rw [wLog_42, wFindSlot_ne .equality .masked 1 3 _ _ _ _ wKey_41 (Or.inl (by decide))]
  rw [wLog_41, wFindSlot_ne .equality .copy 1 6 _ _ _ _ wKey_40 (Or.inl (by decide))]
  rw [wLog_40, wFindSlot_ne .equality .masked 1 2 _ _ _ _ wKey_39 (Or.inl (by decide))]
  rw [wLog_39, wFindSlot_ne .equality .copy 1 6 _ _ _ _ wKey_38 (Or.inl (by decide))]
  rw [wLog_38, wFindSlot_ne .equality .masked 1 1 _ _ _ _ wKey_37 (Or.inl (by decide))]
  rw [wLog_37, wFindSlot_ne .equality .copy 1 6 _ _ _ _ wKey_36 (Or.inl (by decide))]
  rw [wLog_36, wFindSlot_ne .equality .masked 1 0 _ _ _ _ wKey_35 (Or.inl (by decide))]
  rw [wLog_35, wFindSlot_ne .equality .copy 1 6 _ _ _ _ wKey_34 (Or.inl (by decide))]
  rw [wLog_34, wFindSlot_ne .equality .eta 1 0 _ _ _ _ wKey_33 (Or.inl (by decide))]
  rw [wLog_33, wFindSlot_ne .equality .copy 1 6 _ _ _ _ wKey_32 (Or.inl (by decide))]
  rw [wLog_32, wFindSlot_ne .equality .mu 1 0 _ _ _ _ wKey_31 (Or.inl (by decide))]
  rw [wLog_31, wFindSlot_ne .equality .copy 1 6 _ _ _ _ wKey_30 (Or.inl (by decide))]
  rw [wLog_30, wFindSlot_ne .equality .equality 1 9 _ _ _ _ wKey_29 (Or.inr (by decide))]
  rw [wLog_29, wFindSlot_ne .equality .copy 1 6 _ _ _ _ wKey_28 (Or.inl (by decide))]
  rw [wLog_28, wFindSlot_ne .equality .equality 1 8 _ _ _ _ wKey_27 (Or.inr (by decide))]
  rw [wLog_27, wFindSlot_ne .equality .copy 1 6 _ _ _ _ wKey_26 (Or.inl (by decide))]
  rw [wLog_26, wFindSlot_ne .equality .equality 1 7 _ _ _ _ wKey_25 (Or.inr (by decide))]
  rw [wLog_25, wFindSlot_ne .equality .copy 1 6 _ _ _ _ wKey_24 (Or.inl (by decide))]
  rw [wLog_24, wFindSlot_ne .equality .equality 1 6 _ _ _ _ wKey_23 (Or.inr (by decide))]
  rw [wLog_23, wFindSlot_ne .equality .copy 1 6 _ _ _ _ wKey_22 (Or.inl (by decide))]
  rw [wLog_22, wFindSlot_ne .equality .equality 1 5 _ _ _ _ wKey_21 (Or.inr (by decide))]
  rw [wLog_21, wFindSlot_ne .equality .copy 1 6 _ _ _ _ wKey_20 (Or.inl (by decide))]
  rw [wLog_20, wFindSlot_ne .equality .equality 1 4 _ _ _ _ wKey_19 (Or.inr (by decide))]
  rw [wLog_19, wFindSlot_ne .equality .copy 1 6 _ _ _ _ wKey_18 (Or.inl (by decide))]
  rw [wLog_18, wFindSlot_ne .equality .equality 1 3 _ _ _ _ wKey_17 (Or.inr (by decide))]
  rw [wLog_17, wFindSlot_ne .equality .copy 1 6 _ _ _ _ wKey_16 (Or.inl (by decide))]
  rw [wLog_16, wFindSlot_ne .equality .equality 1 2 _ _ _ _ wKey_15 (Or.inr (by decide))]
  rw [wLog_15, wFindSlot_ne .equality .copy 1 6 _ _ _ _ wKey_14 (Or.inl (by decide))]
  rw [wLog_14, wFindSlot_eq .equality 1 _ _ _ _ wKey_13]
theorem wFindSlot_equality_2 :
    findSlot tr .equality 2 wLog = some ⟨⟨212, by decide⟩, (transDig ⟨211, by decide⟩), 0, wLog_15⟩ := by
  change findSlot tr .equality 2 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .equality .copy 2 6 _ _ _ _ wKey_85 (Or.inl (by decide))]
  rw [wLog_85, wFindSlot_ne .equality .finalRounds 2 5 _ _ _ _ wKey_84 (Or.inl (by decide))]
  rw [wLog_84, wFindSlot_ne .equality .copy 2 6 _ _ _ _ wKey_83 (Or.inl (by decide))]
  rw [wLog_83, wFindSlot_ne .equality .finalRounds 2 4 _ _ _ _ wKey_82 (Or.inl (by decide))]
  rw [wLog_82, wFindSlot_ne .equality .copy 2 6 _ _ _ _ wKey_81 (Or.inl (by decide))]
  rw [wLog_81, wFindSlot_ne .equality .finalRounds 2 3 _ _ _ _ wKey_80 (Or.inl (by decide))]
  rw [wLog_80, wFindSlot_ne .equality .copy 2 6 _ _ _ _ wKey_79 (Or.inl (by decide))]
  rw [wLog_79, wFindSlot_ne .equality .finalRounds 2 2 _ _ _ _ wKey_78 (Or.inl (by decide))]
  rw [wLog_78, wFindSlot_ne .equality .copy 2 6 _ _ _ _ wKey_77 (Or.inl (by decide))]
  rw [wLog_77, wFindSlot_ne .equality .finalRounds 2 1 _ _ _ _ wKey_76 (Or.inl (by decide))]
  rw [wLog_76, wFindSlot_ne .equality .copy 2 6 _ _ _ _ wKey_75 (Or.inl (by decide))]
  rw [wLog_75, wFindSlot_ne .equality .finalRounds 2 0 _ _ _ _ wKey_74 (Or.inl (by decide))]
  rw [wLog_74, wFindSlot_ne .equality .copy 2 6 _ _ _ _ wKey_73 (Or.inl (by decide))]
  rw [wLog_73, wFindSlot_ne .equality .finalBatch 2 0 _ _ _ _ wKey_72 (Or.inl (by decide))]
  rw [wLog_72, wFindSlot_ne .equality .copy 2 6 _ _ _ _ wKey_71 (Or.inl (by decide))]
  rw [wLog_71, wFindSlot_ne .equality .residual 2 0 _ _ _ _ wKey_70 (Or.inl (by decide))]
  rw [wLog_70, wFindSlot_ne .equality .copy 2 6 _ _ _ _ wKey_69 (Or.inl (by decide))]
  rw [wLog_69, wFindSlot_ne .equality .copy 2 6 _ _ _ _ wKey_68 (Or.inl (by decide))]
  rw [wLog_68, wFindSlot_ne .equality .copy 2 6 _ _ _ _ wKey_67 (Or.inl (by decide))]
  rw [wLog_67, wFindSlot_ne .equality .queries 2 0 _ _ _ _ wKey_66 (Or.inl (by decide))]
  rw [wLog_66, wFindSlot_ne .equality .copy 2 6 _ _ _ _ wKey_65 (Or.inl (by decide))]
  rw [wLog_65, wFindSlot_ne .equality .fold₁ 2 0 _ _ _ _ wKey_64 (Or.inl (by decide))]
  rw [wLog_64, wFindSlot_ne .equality .copy 2 6 _ _ _ _ wKey_63 (Or.inl (by decide))]
  rw [wLog_63, wFindSlot_ne .equality .fold₀ 2 0 _ _ _ _ wKey_62 (Or.inl (by decide))]
  rw [wLog_62, wFindSlot_ne .equality .copy 2 6 _ _ _ _ wKey_61 (Or.inl (by decide))]
  rw [wLog_61, wFindSlot_ne .equality .kappa 2 0 _ _ _ _ wKey_60 (Or.inl (by decide))]
  rw [wLog_60, wFindSlot_ne .equality .copy 2 6 _ _ _ _ wKey_59 (Or.inl (by decide))]
  rw [wLog_59, wFindSlot_ne .equality .affineBatch 2 0 _ _ _ _ wKey_58 (Or.inl (by decide))]
  rw [wLog_58, wFindSlot_ne .equality .copy 2 5 _ _ _ _ wKey_57 (Or.inl (by decide))]
  rw [wLog_57, wFindSlot_ne .equality .copy 2 6 _ _ _ _ wKey_56 (Or.inl (by decide))]
  rw [wLog_56, wFindSlot_ne .equality .ood 2 0 _ _ _ _ wKey_55 (Or.inl (by decide))]
  rw [wLog_55, wFindSlot_ne .equality .copy 2 6 _ _ _ _ wKey_54 (Or.inl (by decide))]
  rw [wLog_54, wFindSlot_ne .equality .masked 2 9 _ _ _ _ wKey_53 (Or.inl (by decide))]
  rw [wLog_53, wFindSlot_ne .equality .copy 2 6 _ _ _ _ wKey_52 (Or.inl (by decide))]
  rw [wLog_52, wFindSlot_ne .equality .masked 2 8 _ _ _ _ wKey_51 (Or.inl (by decide))]
  rw [wLog_51, wFindSlot_ne .equality .copy 2 6 _ _ _ _ wKey_50 (Or.inl (by decide))]
  rw [wLog_50, wFindSlot_ne .equality .masked 2 7 _ _ _ _ wKey_49 (Or.inl (by decide))]
  rw [wLog_49, wFindSlot_ne .equality .copy 2 6 _ _ _ _ wKey_48 (Or.inl (by decide))]
  rw [wLog_48, wFindSlot_ne .equality .masked 2 6 _ _ _ _ wKey_47 (Or.inl (by decide))]
  rw [wLog_47, wFindSlot_ne .equality .copy 2 6 _ _ _ _ wKey_46 (Or.inl (by decide))]
  rw [wLog_46, wFindSlot_ne .equality .masked 2 5 _ _ _ _ wKey_45 (Or.inl (by decide))]
  rw [wLog_45, wFindSlot_ne .equality .copy 2 6 _ _ _ _ wKey_44 (Or.inl (by decide))]
  rw [wLog_44, wFindSlot_ne .equality .masked 2 4 _ _ _ _ wKey_43 (Or.inl (by decide))]
  rw [wLog_43, wFindSlot_ne .equality .copy 2 6 _ _ _ _ wKey_42 (Or.inl (by decide))]
  rw [wLog_42, wFindSlot_ne .equality .masked 2 3 _ _ _ _ wKey_41 (Or.inl (by decide))]
  rw [wLog_41, wFindSlot_ne .equality .copy 2 6 _ _ _ _ wKey_40 (Or.inl (by decide))]
  rw [wLog_40, wFindSlot_ne .equality .masked 2 2 _ _ _ _ wKey_39 (Or.inl (by decide))]
  rw [wLog_39, wFindSlot_ne .equality .copy 2 6 _ _ _ _ wKey_38 (Or.inl (by decide))]
  rw [wLog_38, wFindSlot_ne .equality .masked 2 1 _ _ _ _ wKey_37 (Or.inl (by decide))]
  rw [wLog_37, wFindSlot_ne .equality .copy 2 6 _ _ _ _ wKey_36 (Or.inl (by decide))]
  rw [wLog_36, wFindSlot_ne .equality .masked 2 0 _ _ _ _ wKey_35 (Or.inl (by decide))]
  rw [wLog_35, wFindSlot_ne .equality .copy 2 6 _ _ _ _ wKey_34 (Or.inl (by decide))]
  rw [wLog_34, wFindSlot_ne .equality .eta 2 0 _ _ _ _ wKey_33 (Or.inl (by decide))]
  rw [wLog_33, wFindSlot_ne .equality .copy 2 6 _ _ _ _ wKey_32 (Or.inl (by decide))]
  rw [wLog_32, wFindSlot_ne .equality .mu 2 0 _ _ _ _ wKey_31 (Or.inl (by decide))]
  rw [wLog_31, wFindSlot_ne .equality .copy 2 6 _ _ _ _ wKey_30 (Or.inl (by decide))]
  rw [wLog_30, wFindSlot_ne .equality .equality 2 9 _ _ _ _ wKey_29 (Or.inr (by decide))]
  rw [wLog_29, wFindSlot_ne .equality .copy 2 6 _ _ _ _ wKey_28 (Or.inl (by decide))]
  rw [wLog_28, wFindSlot_ne .equality .equality 2 8 _ _ _ _ wKey_27 (Or.inr (by decide))]
  rw [wLog_27, wFindSlot_ne .equality .copy 2 6 _ _ _ _ wKey_26 (Or.inl (by decide))]
  rw [wLog_26, wFindSlot_ne .equality .equality 2 7 _ _ _ _ wKey_25 (Or.inr (by decide))]
  rw [wLog_25, wFindSlot_ne .equality .copy 2 6 _ _ _ _ wKey_24 (Or.inl (by decide))]
  rw [wLog_24, wFindSlot_ne .equality .equality 2 6 _ _ _ _ wKey_23 (Or.inr (by decide))]
  rw [wLog_23, wFindSlot_ne .equality .copy 2 6 _ _ _ _ wKey_22 (Or.inl (by decide))]
  rw [wLog_22, wFindSlot_ne .equality .equality 2 5 _ _ _ _ wKey_21 (Or.inr (by decide))]
  rw [wLog_21, wFindSlot_ne .equality .copy 2 6 _ _ _ _ wKey_20 (Or.inl (by decide))]
  rw [wLog_20, wFindSlot_ne .equality .equality 2 4 _ _ _ _ wKey_19 (Or.inr (by decide))]
  rw [wLog_19, wFindSlot_ne .equality .copy 2 6 _ _ _ _ wKey_18 (Or.inl (by decide))]
  rw [wLog_18, wFindSlot_ne .equality .equality 2 3 _ _ _ _ wKey_17 (Or.inr (by decide))]
  rw [wLog_17, wFindSlot_ne .equality .copy 2 6 _ _ _ _ wKey_16 (Or.inl (by decide))]
  rw [wLog_16, wFindSlot_eq .equality 2 _ _ _ _ wKey_15]
theorem wFindSlot_equality_3 :
    findSlot tr .equality 3 wLog = some ⟨⟨215, by decide⟩, (transDig ⟨214, by decide⟩), 0, wLog_17⟩ := by
  change findSlot tr .equality 3 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .equality .copy 3 6 _ _ _ _ wKey_85 (Or.inl (by decide))]
  rw [wLog_85, wFindSlot_ne .equality .finalRounds 3 5 _ _ _ _ wKey_84 (Or.inl (by decide))]
  rw [wLog_84, wFindSlot_ne .equality .copy 3 6 _ _ _ _ wKey_83 (Or.inl (by decide))]
  rw [wLog_83, wFindSlot_ne .equality .finalRounds 3 4 _ _ _ _ wKey_82 (Or.inl (by decide))]
  rw [wLog_82, wFindSlot_ne .equality .copy 3 6 _ _ _ _ wKey_81 (Or.inl (by decide))]
  rw [wLog_81, wFindSlot_ne .equality .finalRounds 3 3 _ _ _ _ wKey_80 (Or.inl (by decide))]
  rw [wLog_80, wFindSlot_ne .equality .copy 3 6 _ _ _ _ wKey_79 (Or.inl (by decide))]
  rw [wLog_79, wFindSlot_ne .equality .finalRounds 3 2 _ _ _ _ wKey_78 (Or.inl (by decide))]
  rw [wLog_78, wFindSlot_ne .equality .copy 3 6 _ _ _ _ wKey_77 (Or.inl (by decide))]
  rw [wLog_77, wFindSlot_ne .equality .finalRounds 3 1 _ _ _ _ wKey_76 (Or.inl (by decide))]
  rw [wLog_76, wFindSlot_ne .equality .copy 3 6 _ _ _ _ wKey_75 (Or.inl (by decide))]
  rw [wLog_75, wFindSlot_ne .equality .finalRounds 3 0 _ _ _ _ wKey_74 (Or.inl (by decide))]
  rw [wLog_74, wFindSlot_ne .equality .copy 3 6 _ _ _ _ wKey_73 (Or.inl (by decide))]
  rw [wLog_73, wFindSlot_ne .equality .finalBatch 3 0 _ _ _ _ wKey_72 (Or.inl (by decide))]
  rw [wLog_72, wFindSlot_ne .equality .copy 3 6 _ _ _ _ wKey_71 (Or.inl (by decide))]
  rw [wLog_71, wFindSlot_ne .equality .residual 3 0 _ _ _ _ wKey_70 (Or.inl (by decide))]
  rw [wLog_70, wFindSlot_ne .equality .copy 3 6 _ _ _ _ wKey_69 (Or.inl (by decide))]
  rw [wLog_69, wFindSlot_ne .equality .copy 3 6 _ _ _ _ wKey_68 (Or.inl (by decide))]
  rw [wLog_68, wFindSlot_ne .equality .copy 3 6 _ _ _ _ wKey_67 (Or.inl (by decide))]
  rw [wLog_67, wFindSlot_ne .equality .queries 3 0 _ _ _ _ wKey_66 (Or.inl (by decide))]
  rw [wLog_66, wFindSlot_ne .equality .copy 3 6 _ _ _ _ wKey_65 (Or.inl (by decide))]
  rw [wLog_65, wFindSlot_ne .equality .fold₁ 3 0 _ _ _ _ wKey_64 (Or.inl (by decide))]
  rw [wLog_64, wFindSlot_ne .equality .copy 3 6 _ _ _ _ wKey_63 (Or.inl (by decide))]
  rw [wLog_63, wFindSlot_ne .equality .fold₀ 3 0 _ _ _ _ wKey_62 (Or.inl (by decide))]
  rw [wLog_62, wFindSlot_ne .equality .copy 3 6 _ _ _ _ wKey_61 (Or.inl (by decide))]
  rw [wLog_61, wFindSlot_ne .equality .kappa 3 0 _ _ _ _ wKey_60 (Or.inl (by decide))]
  rw [wLog_60, wFindSlot_ne .equality .copy 3 6 _ _ _ _ wKey_59 (Or.inl (by decide))]
  rw [wLog_59, wFindSlot_ne .equality .affineBatch 3 0 _ _ _ _ wKey_58 (Or.inl (by decide))]
  rw [wLog_58, wFindSlot_ne .equality .copy 3 5 _ _ _ _ wKey_57 (Or.inl (by decide))]
  rw [wLog_57, wFindSlot_ne .equality .copy 3 6 _ _ _ _ wKey_56 (Or.inl (by decide))]
  rw [wLog_56, wFindSlot_ne .equality .ood 3 0 _ _ _ _ wKey_55 (Or.inl (by decide))]
  rw [wLog_55, wFindSlot_ne .equality .copy 3 6 _ _ _ _ wKey_54 (Or.inl (by decide))]
  rw [wLog_54, wFindSlot_ne .equality .masked 3 9 _ _ _ _ wKey_53 (Or.inl (by decide))]
  rw [wLog_53, wFindSlot_ne .equality .copy 3 6 _ _ _ _ wKey_52 (Or.inl (by decide))]
  rw [wLog_52, wFindSlot_ne .equality .masked 3 8 _ _ _ _ wKey_51 (Or.inl (by decide))]
  rw [wLog_51, wFindSlot_ne .equality .copy 3 6 _ _ _ _ wKey_50 (Or.inl (by decide))]
  rw [wLog_50, wFindSlot_ne .equality .masked 3 7 _ _ _ _ wKey_49 (Or.inl (by decide))]
  rw [wLog_49, wFindSlot_ne .equality .copy 3 6 _ _ _ _ wKey_48 (Or.inl (by decide))]
  rw [wLog_48, wFindSlot_ne .equality .masked 3 6 _ _ _ _ wKey_47 (Or.inl (by decide))]
  rw [wLog_47, wFindSlot_ne .equality .copy 3 6 _ _ _ _ wKey_46 (Or.inl (by decide))]
  rw [wLog_46, wFindSlot_ne .equality .masked 3 5 _ _ _ _ wKey_45 (Or.inl (by decide))]
  rw [wLog_45, wFindSlot_ne .equality .copy 3 6 _ _ _ _ wKey_44 (Or.inl (by decide))]
  rw [wLog_44, wFindSlot_ne .equality .masked 3 4 _ _ _ _ wKey_43 (Or.inl (by decide))]
  rw [wLog_43, wFindSlot_ne .equality .copy 3 6 _ _ _ _ wKey_42 (Or.inl (by decide))]
  rw [wLog_42, wFindSlot_ne .equality .masked 3 3 _ _ _ _ wKey_41 (Or.inl (by decide))]
  rw [wLog_41, wFindSlot_ne .equality .copy 3 6 _ _ _ _ wKey_40 (Or.inl (by decide))]
  rw [wLog_40, wFindSlot_ne .equality .masked 3 2 _ _ _ _ wKey_39 (Or.inl (by decide))]
  rw [wLog_39, wFindSlot_ne .equality .copy 3 6 _ _ _ _ wKey_38 (Or.inl (by decide))]
  rw [wLog_38, wFindSlot_ne .equality .masked 3 1 _ _ _ _ wKey_37 (Or.inl (by decide))]
  rw [wLog_37, wFindSlot_ne .equality .copy 3 6 _ _ _ _ wKey_36 (Or.inl (by decide))]
  rw [wLog_36, wFindSlot_ne .equality .masked 3 0 _ _ _ _ wKey_35 (Or.inl (by decide))]
  rw [wLog_35, wFindSlot_ne .equality .copy 3 6 _ _ _ _ wKey_34 (Or.inl (by decide))]
  rw [wLog_34, wFindSlot_ne .equality .eta 3 0 _ _ _ _ wKey_33 (Or.inl (by decide))]
  rw [wLog_33, wFindSlot_ne .equality .copy 3 6 _ _ _ _ wKey_32 (Or.inl (by decide))]
  rw [wLog_32, wFindSlot_ne .equality .mu 3 0 _ _ _ _ wKey_31 (Or.inl (by decide))]
  rw [wLog_31, wFindSlot_ne .equality .copy 3 6 _ _ _ _ wKey_30 (Or.inl (by decide))]
  rw [wLog_30, wFindSlot_ne .equality .equality 3 9 _ _ _ _ wKey_29 (Or.inr (by decide))]
  rw [wLog_29, wFindSlot_ne .equality .copy 3 6 _ _ _ _ wKey_28 (Or.inl (by decide))]
  rw [wLog_28, wFindSlot_ne .equality .equality 3 8 _ _ _ _ wKey_27 (Or.inr (by decide))]
  rw [wLog_27, wFindSlot_ne .equality .copy 3 6 _ _ _ _ wKey_26 (Or.inl (by decide))]
  rw [wLog_26, wFindSlot_ne .equality .equality 3 7 _ _ _ _ wKey_25 (Or.inr (by decide))]
  rw [wLog_25, wFindSlot_ne .equality .copy 3 6 _ _ _ _ wKey_24 (Or.inl (by decide))]
  rw [wLog_24, wFindSlot_ne .equality .equality 3 6 _ _ _ _ wKey_23 (Or.inr (by decide))]
  rw [wLog_23, wFindSlot_ne .equality .copy 3 6 _ _ _ _ wKey_22 (Or.inl (by decide))]
  rw [wLog_22, wFindSlot_ne .equality .equality 3 5 _ _ _ _ wKey_21 (Or.inr (by decide))]
  rw [wLog_21, wFindSlot_ne .equality .copy 3 6 _ _ _ _ wKey_20 (Or.inl (by decide))]
  rw [wLog_20, wFindSlot_ne .equality .equality 3 4 _ _ _ _ wKey_19 (Or.inr (by decide))]
  rw [wLog_19, wFindSlot_ne .equality .copy 3 6 _ _ _ _ wKey_18 (Or.inl (by decide))]
  rw [wLog_18, wFindSlot_eq .equality 3 _ _ _ _ wKey_17]
theorem wFindSlot_equality_4 :
    findSlot tr .equality 4 wLog = some ⟨⟨218, by decide⟩, (transDig ⟨217, by decide⟩), 0, wLog_19⟩ := by
  change findSlot tr .equality 4 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .equality .copy 4 6 _ _ _ _ wKey_85 (Or.inl (by decide))]
  rw [wLog_85, wFindSlot_ne .equality .finalRounds 4 5 _ _ _ _ wKey_84 (Or.inl (by decide))]
  rw [wLog_84, wFindSlot_ne .equality .copy 4 6 _ _ _ _ wKey_83 (Or.inl (by decide))]
  rw [wLog_83, wFindSlot_ne .equality .finalRounds 4 4 _ _ _ _ wKey_82 (Or.inl (by decide))]
  rw [wLog_82, wFindSlot_ne .equality .copy 4 6 _ _ _ _ wKey_81 (Or.inl (by decide))]
  rw [wLog_81, wFindSlot_ne .equality .finalRounds 4 3 _ _ _ _ wKey_80 (Or.inl (by decide))]
  rw [wLog_80, wFindSlot_ne .equality .copy 4 6 _ _ _ _ wKey_79 (Or.inl (by decide))]
  rw [wLog_79, wFindSlot_ne .equality .finalRounds 4 2 _ _ _ _ wKey_78 (Or.inl (by decide))]
  rw [wLog_78, wFindSlot_ne .equality .copy 4 6 _ _ _ _ wKey_77 (Or.inl (by decide))]
  rw [wLog_77, wFindSlot_ne .equality .finalRounds 4 1 _ _ _ _ wKey_76 (Or.inl (by decide))]
  rw [wLog_76, wFindSlot_ne .equality .copy 4 6 _ _ _ _ wKey_75 (Or.inl (by decide))]
  rw [wLog_75, wFindSlot_ne .equality .finalRounds 4 0 _ _ _ _ wKey_74 (Or.inl (by decide))]
  rw [wLog_74, wFindSlot_ne .equality .copy 4 6 _ _ _ _ wKey_73 (Or.inl (by decide))]
  rw [wLog_73, wFindSlot_ne .equality .finalBatch 4 0 _ _ _ _ wKey_72 (Or.inl (by decide))]
  rw [wLog_72, wFindSlot_ne .equality .copy 4 6 _ _ _ _ wKey_71 (Or.inl (by decide))]
  rw [wLog_71, wFindSlot_ne .equality .residual 4 0 _ _ _ _ wKey_70 (Or.inl (by decide))]
  rw [wLog_70, wFindSlot_ne .equality .copy 4 6 _ _ _ _ wKey_69 (Or.inl (by decide))]
  rw [wLog_69, wFindSlot_ne .equality .copy 4 6 _ _ _ _ wKey_68 (Or.inl (by decide))]
  rw [wLog_68, wFindSlot_ne .equality .copy 4 6 _ _ _ _ wKey_67 (Or.inl (by decide))]
  rw [wLog_67, wFindSlot_ne .equality .queries 4 0 _ _ _ _ wKey_66 (Or.inl (by decide))]
  rw [wLog_66, wFindSlot_ne .equality .copy 4 6 _ _ _ _ wKey_65 (Or.inl (by decide))]
  rw [wLog_65, wFindSlot_ne .equality .fold₁ 4 0 _ _ _ _ wKey_64 (Or.inl (by decide))]
  rw [wLog_64, wFindSlot_ne .equality .copy 4 6 _ _ _ _ wKey_63 (Or.inl (by decide))]
  rw [wLog_63, wFindSlot_ne .equality .fold₀ 4 0 _ _ _ _ wKey_62 (Or.inl (by decide))]
  rw [wLog_62, wFindSlot_ne .equality .copy 4 6 _ _ _ _ wKey_61 (Or.inl (by decide))]
  rw [wLog_61, wFindSlot_ne .equality .kappa 4 0 _ _ _ _ wKey_60 (Or.inl (by decide))]
  rw [wLog_60, wFindSlot_ne .equality .copy 4 6 _ _ _ _ wKey_59 (Or.inl (by decide))]
  rw [wLog_59, wFindSlot_ne .equality .affineBatch 4 0 _ _ _ _ wKey_58 (Or.inl (by decide))]
  rw [wLog_58, wFindSlot_ne .equality .copy 4 5 _ _ _ _ wKey_57 (Or.inl (by decide))]
  rw [wLog_57, wFindSlot_ne .equality .copy 4 6 _ _ _ _ wKey_56 (Or.inl (by decide))]
  rw [wLog_56, wFindSlot_ne .equality .ood 4 0 _ _ _ _ wKey_55 (Or.inl (by decide))]
  rw [wLog_55, wFindSlot_ne .equality .copy 4 6 _ _ _ _ wKey_54 (Or.inl (by decide))]
  rw [wLog_54, wFindSlot_ne .equality .masked 4 9 _ _ _ _ wKey_53 (Or.inl (by decide))]
  rw [wLog_53, wFindSlot_ne .equality .copy 4 6 _ _ _ _ wKey_52 (Or.inl (by decide))]
  rw [wLog_52, wFindSlot_ne .equality .masked 4 8 _ _ _ _ wKey_51 (Or.inl (by decide))]
  rw [wLog_51, wFindSlot_ne .equality .copy 4 6 _ _ _ _ wKey_50 (Or.inl (by decide))]
  rw [wLog_50, wFindSlot_ne .equality .masked 4 7 _ _ _ _ wKey_49 (Or.inl (by decide))]
  rw [wLog_49, wFindSlot_ne .equality .copy 4 6 _ _ _ _ wKey_48 (Or.inl (by decide))]
  rw [wLog_48, wFindSlot_ne .equality .masked 4 6 _ _ _ _ wKey_47 (Or.inl (by decide))]
  rw [wLog_47, wFindSlot_ne .equality .copy 4 6 _ _ _ _ wKey_46 (Or.inl (by decide))]
  rw [wLog_46, wFindSlot_ne .equality .masked 4 5 _ _ _ _ wKey_45 (Or.inl (by decide))]
  rw [wLog_45, wFindSlot_ne .equality .copy 4 6 _ _ _ _ wKey_44 (Or.inl (by decide))]
  rw [wLog_44, wFindSlot_ne .equality .masked 4 4 _ _ _ _ wKey_43 (Or.inl (by decide))]
  rw [wLog_43, wFindSlot_ne .equality .copy 4 6 _ _ _ _ wKey_42 (Or.inl (by decide))]
  rw [wLog_42, wFindSlot_ne .equality .masked 4 3 _ _ _ _ wKey_41 (Or.inl (by decide))]
  rw [wLog_41, wFindSlot_ne .equality .copy 4 6 _ _ _ _ wKey_40 (Or.inl (by decide))]
  rw [wLog_40, wFindSlot_ne .equality .masked 4 2 _ _ _ _ wKey_39 (Or.inl (by decide))]
  rw [wLog_39, wFindSlot_ne .equality .copy 4 6 _ _ _ _ wKey_38 (Or.inl (by decide))]
  rw [wLog_38, wFindSlot_ne .equality .masked 4 1 _ _ _ _ wKey_37 (Or.inl (by decide))]
  rw [wLog_37, wFindSlot_ne .equality .copy 4 6 _ _ _ _ wKey_36 (Or.inl (by decide))]
  rw [wLog_36, wFindSlot_ne .equality .masked 4 0 _ _ _ _ wKey_35 (Or.inl (by decide))]
  rw [wLog_35, wFindSlot_ne .equality .copy 4 6 _ _ _ _ wKey_34 (Or.inl (by decide))]
  rw [wLog_34, wFindSlot_ne .equality .eta 4 0 _ _ _ _ wKey_33 (Or.inl (by decide))]
  rw [wLog_33, wFindSlot_ne .equality .copy 4 6 _ _ _ _ wKey_32 (Or.inl (by decide))]
  rw [wLog_32, wFindSlot_ne .equality .mu 4 0 _ _ _ _ wKey_31 (Or.inl (by decide))]
  rw [wLog_31, wFindSlot_ne .equality .copy 4 6 _ _ _ _ wKey_30 (Or.inl (by decide))]
  rw [wLog_30, wFindSlot_ne .equality .equality 4 9 _ _ _ _ wKey_29 (Or.inr (by decide))]
  rw [wLog_29, wFindSlot_ne .equality .copy 4 6 _ _ _ _ wKey_28 (Or.inl (by decide))]
  rw [wLog_28, wFindSlot_ne .equality .equality 4 8 _ _ _ _ wKey_27 (Or.inr (by decide))]
  rw [wLog_27, wFindSlot_ne .equality .copy 4 6 _ _ _ _ wKey_26 (Or.inl (by decide))]
  rw [wLog_26, wFindSlot_ne .equality .equality 4 7 _ _ _ _ wKey_25 (Or.inr (by decide))]
  rw [wLog_25, wFindSlot_ne .equality .copy 4 6 _ _ _ _ wKey_24 (Or.inl (by decide))]
  rw [wLog_24, wFindSlot_ne .equality .equality 4 6 _ _ _ _ wKey_23 (Or.inr (by decide))]
  rw [wLog_23, wFindSlot_ne .equality .copy 4 6 _ _ _ _ wKey_22 (Or.inl (by decide))]
  rw [wLog_22, wFindSlot_ne .equality .equality 4 5 _ _ _ _ wKey_21 (Or.inr (by decide))]
  rw [wLog_21, wFindSlot_ne .equality .copy 4 6 _ _ _ _ wKey_20 (Or.inl (by decide))]
  rw [wLog_20, wFindSlot_eq .equality 4 _ _ _ _ wKey_19]
theorem wFindSlot_equality_5 :
    findSlot tr .equality 5 wLog = some ⟨⟨221, by decide⟩, (transDig ⟨220, by decide⟩), 0, wLog_21⟩ := by
  change findSlot tr .equality 5 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .equality .copy 5 6 _ _ _ _ wKey_85 (Or.inl (by decide))]
  rw [wLog_85, wFindSlot_ne .equality .finalRounds 5 5 _ _ _ _ wKey_84 (Or.inl (by decide))]
  rw [wLog_84, wFindSlot_ne .equality .copy 5 6 _ _ _ _ wKey_83 (Or.inl (by decide))]
  rw [wLog_83, wFindSlot_ne .equality .finalRounds 5 4 _ _ _ _ wKey_82 (Or.inl (by decide))]
  rw [wLog_82, wFindSlot_ne .equality .copy 5 6 _ _ _ _ wKey_81 (Or.inl (by decide))]
  rw [wLog_81, wFindSlot_ne .equality .finalRounds 5 3 _ _ _ _ wKey_80 (Or.inl (by decide))]
  rw [wLog_80, wFindSlot_ne .equality .copy 5 6 _ _ _ _ wKey_79 (Or.inl (by decide))]
  rw [wLog_79, wFindSlot_ne .equality .finalRounds 5 2 _ _ _ _ wKey_78 (Or.inl (by decide))]
  rw [wLog_78, wFindSlot_ne .equality .copy 5 6 _ _ _ _ wKey_77 (Or.inl (by decide))]
  rw [wLog_77, wFindSlot_ne .equality .finalRounds 5 1 _ _ _ _ wKey_76 (Or.inl (by decide))]
  rw [wLog_76, wFindSlot_ne .equality .copy 5 6 _ _ _ _ wKey_75 (Or.inl (by decide))]
  rw [wLog_75, wFindSlot_ne .equality .finalRounds 5 0 _ _ _ _ wKey_74 (Or.inl (by decide))]
  rw [wLog_74, wFindSlot_ne .equality .copy 5 6 _ _ _ _ wKey_73 (Or.inl (by decide))]
  rw [wLog_73, wFindSlot_ne .equality .finalBatch 5 0 _ _ _ _ wKey_72 (Or.inl (by decide))]
  rw [wLog_72, wFindSlot_ne .equality .copy 5 6 _ _ _ _ wKey_71 (Or.inl (by decide))]
  rw [wLog_71, wFindSlot_ne .equality .residual 5 0 _ _ _ _ wKey_70 (Or.inl (by decide))]
  rw [wLog_70, wFindSlot_ne .equality .copy 5 6 _ _ _ _ wKey_69 (Or.inl (by decide))]
  rw [wLog_69, wFindSlot_ne .equality .copy 5 6 _ _ _ _ wKey_68 (Or.inl (by decide))]
  rw [wLog_68, wFindSlot_ne .equality .copy 5 6 _ _ _ _ wKey_67 (Or.inl (by decide))]
  rw [wLog_67, wFindSlot_ne .equality .queries 5 0 _ _ _ _ wKey_66 (Or.inl (by decide))]
  rw [wLog_66, wFindSlot_ne .equality .copy 5 6 _ _ _ _ wKey_65 (Or.inl (by decide))]
  rw [wLog_65, wFindSlot_ne .equality .fold₁ 5 0 _ _ _ _ wKey_64 (Or.inl (by decide))]
  rw [wLog_64, wFindSlot_ne .equality .copy 5 6 _ _ _ _ wKey_63 (Or.inl (by decide))]
  rw [wLog_63, wFindSlot_ne .equality .fold₀ 5 0 _ _ _ _ wKey_62 (Or.inl (by decide))]
  rw [wLog_62, wFindSlot_ne .equality .copy 5 6 _ _ _ _ wKey_61 (Or.inl (by decide))]
  rw [wLog_61, wFindSlot_ne .equality .kappa 5 0 _ _ _ _ wKey_60 (Or.inl (by decide))]
  rw [wLog_60, wFindSlot_ne .equality .copy 5 6 _ _ _ _ wKey_59 (Or.inl (by decide))]
  rw [wLog_59, wFindSlot_ne .equality .affineBatch 5 0 _ _ _ _ wKey_58 (Or.inl (by decide))]
  rw [wLog_58, wFindSlot_ne .equality .copy 5 5 _ _ _ _ wKey_57 (Or.inl (by decide))]
  rw [wLog_57, wFindSlot_ne .equality .copy 5 6 _ _ _ _ wKey_56 (Or.inl (by decide))]
  rw [wLog_56, wFindSlot_ne .equality .ood 5 0 _ _ _ _ wKey_55 (Or.inl (by decide))]
  rw [wLog_55, wFindSlot_ne .equality .copy 5 6 _ _ _ _ wKey_54 (Or.inl (by decide))]
  rw [wLog_54, wFindSlot_ne .equality .masked 5 9 _ _ _ _ wKey_53 (Or.inl (by decide))]
  rw [wLog_53, wFindSlot_ne .equality .copy 5 6 _ _ _ _ wKey_52 (Or.inl (by decide))]
  rw [wLog_52, wFindSlot_ne .equality .masked 5 8 _ _ _ _ wKey_51 (Or.inl (by decide))]
  rw [wLog_51, wFindSlot_ne .equality .copy 5 6 _ _ _ _ wKey_50 (Or.inl (by decide))]
  rw [wLog_50, wFindSlot_ne .equality .masked 5 7 _ _ _ _ wKey_49 (Or.inl (by decide))]
  rw [wLog_49, wFindSlot_ne .equality .copy 5 6 _ _ _ _ wKey_48 (Or.inl (by decide))]
  rw [wLog_48, wFindSlot_ne .equality .masked 5 6 _ _ _ _ wKey_47 (Or.inl (by decide))]
  rw [wLog_47, wFindSlot_ne .equality .copy 5 6 _ _ _ _ wKey_46 (Or.inl (by decide))]
  rw [wLog_46, wFindSlot_ne .equality .masked 5 5 _ _ _ _ wKey_45 (Or.inl (by decide))]
  rw [wLog_45, wFindSlot_ne .equality .copy 5 6 _ _ _ _ wKey_44 (Or.inl (by decide))]
  rw [wLog_44, wFindSlot_ne .equality .masked 5 4 _ _ _ _ wKey_43 (Or.inl (by decide))]
  rw [wLog_43, wFindSlot_ne .equality .copy 5 6 _ _ _ _ wKey_42 (Or.inl (by decide))]
  rw [wLog_42, wFindSlot_ne .equality .masked 5 3 _ _ _ _ wKey_41 (Or.inl (by decide))]
  rw [wLog_41, wFindSlot_ne .equality .copy 5 6 _ _ _ _ wKey_40 (Or.inl (by decide))]
  rw [wLog_40, wFindSlot_ne .equality .masked 5 2 _ _ _ _ wKey_39 (Or.inl (by decide))]
  rw [wLog_39, wFindSlot_ne .equality .copy 5 6 _ _ _ _ wKey_38 (Or.inl (by decide))]
  rw [wLog_38, wFindSlot_ne .equality .masked 5 1 _ _ _ _ wKey_37 (Or.inl (by decide))]
  rw [wLog_37, wFindSlot_ne .equality .copy 5 6 _ _ _ _ wKey_36 (Or.inl (by decide))]
  rw [wLog_36, wFindSlot_ne .equality .masked 5 0 _ _ _ _ wKey_35 (Or.inl (by decide))]
  rw [wLog_35, wFindSlot_ne .equality .copy 5 6 _ _ _ _ wKey_34 (Or.inl (by decide))]
  rw [wLog_34, wFindSlot_ne .equality .eta 5 0 _ _ _ _ wKey_33 (Or.inl (by decide))]
  rw [wLog_33, wFindSlot_ne .equality .copy 5 6 _ _ _ _ wKey_32 (Or.inl (by decide))]
  rw [wLog_32, wFindSlot_ne .equality .mu 5 0 _ _ _ _ wKey_31 (Or.inl (by decide))]
  rw [wLog_31, wFindSlot_ne .equality .copy 5 6 _ _ _ _ wKey_30 (Or.inl (by decide))]
  rw [wLog_30, wFindSlot_ne .equality .equality 5 9 _ _ _ _ wKey_29 (Or.inr (by decide))]
  rw [wLog_29, wFindSlot_ne .equality .copy 5 6 _ _ _ _ wKey_28 (Or.inl (by decide))]
  rw [wLog_28, wFindSlot_ne .equality .equality 5 8 _ _ _ _ wKey_27 (Or.inr (by decide))]
  rw [wLog_27, wFindSlot_ne .equality .copy 5 6 _ _ _ _ wKey_26 (Or.inl (by decide))]
  rw [wLog_26, wFindSlot_ne .equality .equality 5 7 _ _ _ _ wKey_25 (Or.inr (by decide))]
  rw [wLog_25, wFindSlot_ne .equality .copy 5 6 _ _ _ _ wKey_24 (Or.inl (by decide))]
  rw [wLog_24, wFindSlot_ne .equality .equality 5 6 _ _ _ _ wKey_23 (Or.inr (by decide))]
  rw [wLog_23, wFindSlot_ne .equality .copy 5 6 _ _ _ _ wKey_22 (Or.inl (by decide))]
  rw [wLog_22, wFindSlot_eq .equality 5 _ _ _ _ wKey_21]
theorem wFindSlot_equality_6 :
    findSlot tr .equality 6 wLog = some ⟨⟨224, by decide⟩, (transDig ⟨223, by decide⟩), 0, wLog_23⟩ := by
  change findSlot tr .equality 6 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .equality .copy 6 6 _ _ _ _ wKey_85 (Or.inl (by decide))]
  rw [wLog_85, wFindSlot_ne .equality .finalRounds 6 5 _ _ _ _ wKey_84 (Or.inl (by decide))]
  rw [wLog_84, wFindSlot_ne .equality .copy 6 6 _ _ _ _ wKey_83 (Or.inl (by decide))]
  rw [wLog_83, wFindSlot_ne .equality .finalRounds 6 4 _ _ _ _ wKey_82 (Or.inl (by decide))]
  rw [wLog_82, wFindSlot_ne .equality .copy 6 6 _ _ _ _ wKey_81 (Or.inl (by decide))]
  rw [wLog_81, wFindSlot_ne .equality .finalRounds 6 3 _ _ _ _ wKey_80 (Or.inl (by decide))]
  rw [wLog_80, wFindSlot_ne .equality .copy 6 6 _ _ _ _ wKey_79 (Or.inl (by decide))]
  rw [wLog_79, wFindSlot_ne .equality .finalRounds 6 2 _ _ _ _ wKey_78 (Or.inl (by decide))]
  rw [wLog_78, wFindSlot_ne .equality .copy 6 6 _ _ _ _ wKey_77 (Or.inl (by decide))]
  rw [wLog_77, wFindSlot_ne .equality .finalRounds 6 1 _ _ _ _ wKey_76 (Or.inl (by decide))]
  rw [wLog_76, wFindSlot_ne .equality .copy 6 6 _ _ _ _ wKey_75 (Or.inl (by decide))]
  rw [wLog_75, wFindSlot_ne .equality .finalRounds 6 0 _ _ _ _ wKey_74 (Or.inl (by decide))]
  rw [wLog_74, wFindSlot_ne .equality .copy 6 6 _ _ _ _ wKey_73 (Or.inl (by decide))]
  rw [wLog_73, wFindSlot_ne .equality .finalBatch 6 0 _ _ _ _ wKey_72 (Or.inl (by decide))]
  rw [wLog_72, wFindSlot_ne .equality .copy 6 6 _ _ _ _ wKey_71 (Or.inl (by decide))]
  rw [wLog_71, wFindSlot_ne .equality .residual 6 0 _ _ _ _ wKey_70 (Or.inl (by decide))]
  rw [wLog_70, wFindSlot_ne .equality .copy 6 6 _ _ _ _ wKey_69 (Or.inl (by decide))]
  rw [wLog_69, wFindSlot_ne .equality .copy 6 6 _ _ _ _ wKey_68 (Or.inl (by decide))]
  rw [wLog_68, wFindSlot_ne .equality .copy 6 6 _ _ _ _ wKey_67 (Or.inl (by decide))]
  rw [wLog_67, wFindSlot_ne .equality .queries 6 0 _ _ _ _ wKey_66 (Or.inl (by decide))]
  rw [wLog_66, wFindSlot_ne .equality .copy 6 6 _ _ _ _ wKey_65 (Or.inl (by decide))]
  rw [wLog_65, wFindSlot_ne .equality .fold₁ 6 0 _ _ _ _ wKey_64 (Or.inl (by decide))]
  rw [wLog_64, wFindSlot_ne .equality .copy 6 6 _ _ _ _ wKey_63 (Or.inl (by decide))]
  rw [wLog_63, wFindSlot_ne .equality .fold₀ 6 0 _ _ _ _ wKey_62 (Or.inl (by decide))]
  rw [wLog_62, wFindSlot_ne .equality .copy 6 6 _ _ _ _ wKey_61 (Or.inl (by decide))]
  rw [wLog_61, wFindSlot_ne .equality .kappa 6 0 _ _ _ _ wKey_60 (Or.inl (by decide))]
  rw [wLog_60, wFindSlot_ne .equality .copy 6 6 _ _ _ _ wKey_59 (Or.inl (by decide))]
  rw [wLog_59, wFindSlot_ne .equality .affineBatch 6 0 _ _ _ _ wKey_58 (Or.inl (by decide))]
  rw [wLog_58, wFindSlot_ne .equality .copy 6 5 _ _ _ _ wKey_57 (Or.inl (by decide))]
  rw [wLog_57, wFindSlot_ne .equality .copy 6 6 _ _ _ _ wKey_56 (Or.inl (by decide))]
  rw [wLog_56, wFindSlot_ne .equality .ood 6 0 _ _ _ _ wKey_55 (Or.inl (by decide))]
  rw [wLog_55, wFindSlot_ne .equality .copy 6 6 _ _ _ _ wKey_54 (Or.inl (by decide))]
  rw [wLog_54, wFindSlot_ne .equality .masked 6 9 _ _ _ _ wKey_53 (Or.inl (by decide))]
  rw [wLog_53, wFindSlot_ne .equality .copy 6 6 _ _ _ _ wKey_52 (Or.inl (by decide))]
  rw [wLog_52, wFindSlot_ne .equality .masked 6 8 _ _ _ _ wKey_51 (Or.inl (by decide))]
  rw [wLog_51, wFindSlot_ne .equality .copy 6 6 _ _ _ _ wKey_50 (Or.inl (by decide))]
  rw [wLog_50, wFindSlot_ne .equality .masked 6 7 _ _ _ _ wKey_49 (Or.inl (by decide))]
  rw [wLog_49, wFindSlot_ne .equality .copy 6 6 _ _ _ _ wKey_48 (Or.inl (by decide))]
  rw [wLog_48, wFindSlot_ne .equality .masked 6 6 _ _ _ _ wKey_47 (Or.inl (by decide))]
  rw [wLog_47, wFindSlot_ne .equality .copy 6 6 _ _ _ _ wKey_46 (Or.inl (by decide))]
  rw [wLog_46, wFindSlot_ne .equality .masked 6 5 _ _ _ _ wKey_45 (Or.inl (by decide))]
  rw [wLog_45, wFindSlot_ne .equality .copy 6 6 _ _ _ _ wKey_44 (Or.inl (by decide))]
  rw [wLog_44, wFindSlot_ne .equality .masked 6 4 _ _ _ _ wKey_43 (Or.inl (by decide))]
  rw [wLog_43, wFindSlot_ne .equality .copy 6 6 _ _ _ _ wKey_42 (Or.inl (by decide))]
  rw [wLog_42, wFindSlot_ne .equality .masked 6 3 _ _ _ _ wKey_41 (Or.inl (by decide))]
  rw [wLog_41, wFindSlot_ne .equality .copy 6 6 _ _ _ _ wKey_40 (Or.inl (by decide))]
  rw [wLog_40, wFindSlot_ne .equality .masked 6 2 _ _ _ _ wKey_39 (Or.inl (by decide))]
  rw [wLog_39, wFindSlot_ne .equality .copy 6 6 _ _ _ _ wKey_38 (Or.inl (by decide))]
  rw [wLog_38, wFindSlot_ne .equality .masked 6 1 _ _ _ _ wKey_37 (Or.inl (by decide))]
  rw [wLog_37, wFindSlot_ne .equality .copy 6 6 _ _ _ _ wKey_36 (Or.inl (by decide))]
  rw [wLog_36, wFindSlot_ne .equality .masked 6 0 _ _ _ _ wKey_35 (Or.inl (by decide))]
  rw [wLog_35, wFindSlot_ne .equality .copy 6 6 _ _ _ _ wKey_34 (Or.inl (by decide))]
  rw [wLog_34, wFindSlot_ne .equality .eta 6 0 _ _ _ _ wKey_33 (Or.inl (by decide))]
  rw [wLog_33, wFindSlot_ne .equality .copy 6 6 _ _ _ _ wKey_32 (Or.inl (by decide))]
  rw [wLog_32, wFindSlot_ne .equality .mu 6 0 _ _ _ _ wKey_31 (Or.inl (by decide))]
  rw [wLog_31, wFindSlot_ne .equality .copy 6 6 _ _ _ _ wKey_30 (Or.inl (by decide))]
  rw [wLog_30, wFindSlot_ne .equality .equality 6 9 _ _ _ _ wKey_29 (Or.inr (by decide))]
  rw [wLog_29, wFindSlot_ne .equality .copy 6 6 _ _ _ _ wKey_28 (Or.inl (by decide))]
  rw [wLog_28, wFindSlot_ne .equality .equality 6 8 _ _ _ _ wKey_27 (Or.inr (by decide))]
  rw [wLog_27, wFindSlot_ne .equality .copy 6 6 _ _ _ _ wKey_26 (Or.inl (by decide))]
  rw [wLog_26, wFindSlot_ne .equality .equality 6 7 _ _ _ _ wKey_25 (Or.inr (by decide))]
  rw [wLog_25, wFindSlot_ne .equality .copy 6 6 _ _ _ _ wKey_24 (Or.inl (by decide))]
  rw [wLog_24, wFindSlot_eq .equality 6 _ _ _ _ wKey_23]
theorem wFindSlot_equality_7 :
    findSlot tr .equality 7 wLog = some ⟨⟨227, by decide⟩, (transDig ⟨226, by decide⟩), 0, wLog_25⟩ := by
  change findSlot tr .equality 7 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .equality .copy 7 6 _ _ _ _ wKey_85 (Or.inl (by decide))]
  rw [wLog_85, wFindSlot_ne .equality .finalRounds 7 5 _ _ _ _ wKey_84 (Or.inl (by decide))]
  rw [wLog_84, wFindSlot_ne .equality .copy 7 6 _ _ _ _ wKey_83 (Or.inl (by decide))]
  rw [wLog_83, wFindSlot_ne .equality .finalRounds 7 4 _ _ _ _ wKey_82 (Or.inl (by decide))]
  rw [wLog_82, wFindSlot_ne .equality .copy 7 6 _ _ _ _ wKey_81 (Or.inl (by decide))]
  rw [wLog_81, wFindSlot_ne .equality .finalRounds 7 3 _ _ _ _ wKey_80 (Or.inl (by decide))]
  rw [wLog_80, wFindSlot_ne .equality .copy 7 6 _ _ _ _ wKey_79 (Or.inl (by decide))]
  rw [wLog_79, wFindSlot_ne .equality .finalRounds 7 2 _ _ _ _ wKey_78 (Or.inl (by decide))]
  rw [wLog_78, wFindSlot_ne .equality .copy 7 6 _ _ _ _ wKey_77 (Or.inl (by decide))]
  rw [wLog_77, wFindSlot_ne .equality .finalRounds 7 1 _ _ _ _ wKey_76 (Or.inl (by decide))]
  rw [wLog_76, wFindSlot_ne .equality .copy 7 6 _ _ _ _ wKey_75 (Or.inl (by decide))]
  rw [wLog_75, wFindSlot_ne .equality .finalRounds 7 0 _ _ _ _ wKey_74 (Or.inl (by decide))]
  rw [wLog_74, wFindSlot_ne .equality .copy 7 6 _ _ _ _ wKey_73 (Or.inl (by decide))]
  rw [wLog_73, wFindSlot_ne .equality .finalBatch 7 0 _ _ _ _ wKey_72 (Or.inl (by decide))]
  rw [wLog_72, wFindSlot_ne .equality .copy 7 6 _ _ _ _ wKey_71 (Or.inl (by decide))]
  rw [wLog_71, wFindSlot_ne .equality .residual 7 0 _ _ _ _ wKey_70 (Or.inl (by decide))]
  rw [wLog_70, wFindSlot_ne .equality .copy 7 6 _ _ _ _ wKey_69 (Or.inl (by decide))]
  rw [wLog_69, wFindSlot_ne .equality .copy 7 6 _ _ _ _ wKey_68 (Or.inl (by decide))]
  rw [wLog_68, wFindSlot_ne .equality .copy 7 6 _ _ _ _ wKey_67 (Or.inl (by decide))]
  rw [wLog_67, wFindSlot_ne .equality .queries 7 0 _ _ _ _ wKey_66 (Or.inl (by decide))]
  rw [wLog_66, wFindSlot_ne .equality .copy 7 6 _ _ _ _ wKey_65 (Or.inl (by decide))]
  rw [wLog_65, wFindSlot_ne .equality .fold₁ 7 0 _ _ _ _ wKey_64 (Or.inl (by decide))]
  rw [wLog_64, wFindSlot_ne .equality .copy 7 6 _ _ _ _ wKey_63 (Or.inl (by decide))]
  rw [wLog_63, wFindSlot_ne .equality .fold₀ 7 0 _ _ _ _ wKey_62 (Or.inl (by decide))]
  rw [wLog_62, wFindSlot_ne .equality .copy 7 6 _ _ _ _ wKey_61 (Or.inl (by decide))]
  rw [wLog_61, wFindSlot_ne .equality .kappa 7 0 _ _ _ _ wKey_60 (Or.inl (by decide))]
  rw [wLog_60, wFindSlot_ne .equality .copy 7 6 _ _ _ _ wKey_59 (Or.inl (by decide))]
  rw [wLog_59, wFindSlot_ne .equality .affineBatch 7 0 _ _ _ _ wKey_58 (Or.inl (by decide))]
  rw [wLog_58, wFindSlot_ne .equality .copy 7 5 _ _ _ _ wKey_57 (Or.inl (by decide))]
  rw [wLog_57, wFindSlot_ne .equality .copy 7 6 _ _ _ _ wKey_56 (Or.inl (by decide))]
  rw [wLog_56, wFindSlot_ne .equality .ood 7 0 _ _ _ _ wKey_55 (Or.inl (by decide))]
  rw [wLog_55, wFindSlot_ne .equality .copy 7 6 _ _ _ _ wKey_54 (Or.inl (by decide))]
  rw [wLog_54, wFindSlot_ne .equality .masked 7 9 _ _ _ _ wKey_53 (Or.inl (by decide))]
  rw [wLog_53, wFindSlot_ne .equality .copy 7 6 _ _ _ _ wKey_52 (Or.inl (by decide))]
  rw [wLog_52, wFindSlot_ne .equality .masked 7 8 _ _ _ _ wKey_51 (Or.inl (by decide))]
  rw [wLog_51, wFindSlot_ne .equality .copy 7 6 _ _ _ _ wKey_50 (Or.inl (by decide))]
  rw [wLog_50, wFindSlot_ne .equality .masked 7 7 _ _ _ _ wKey_49 (Or.inl (by decide))]
  rw [wLog_49, wFindSlot_ne .equality .copy 7 6 _ _ _ _ wKey_48 (Or.inl (by decide))]
  rw [wLog_48, wFindSlot_ne .equality .masked 7 6 _ _ _ _ wKey_47 (Or.inl (by decide))]
  rw [wLog_47, wFindSlot_ne .equality .copy 7 6 _ _ _ _ wKey_46 (Or.inl (by decide))]
  rw [wLog_46, wFindSlot_ne .equality .masked 7 5 _ _ _ _ wKey_45 (Or.inl (by decide))]
  rw [wLog_45, wFindSlot_ne .equality .copy 7 6 _ _ _ _ wKey_44 (Or.inl (by decide))]
  rw [wLog_44, wFindSlot_ne .equality .masked 7 4 _ _ _ _ wKey_43 (Or.inl (by decide))]
  rw [wLog_43, wFindSlot_ne .equality .copy 7 6 _ _ _ _ wKey_42 (Or.inl (by decide))]
  rw [wLog_42, wFindSlot_ne .equality .masked 7 3 _ _ _ _ wKey_41 (Or.inl (by decide))]
  rw [wLog_41, wFindSlot_ne .equality .copy 7 6 _ _ _ _ wKey_40 (Or.inl (by decide))]
  rw [wLog_40, wFindSlot_ne .equality .masked 7 2 _ _ _ _ wKey_39 (Or.inl (by decide))]
  rw [wLog_39, wFindSlot_ne .equality .copy 7 6 _ _ _ _ wKey_38 (Or.inl (by decide))]
  rw [wLog_38, wFindSlot_ne .equality .masked 7 1 _ _ _ _ wKey_37 (Or.inl (by decide))]
  rw [wLog_37, wFindSlot_ne .equality .copy 7 6 _ _ _ _ wKey_36 (Or.inl (by decide))]
  rw [wLog_36, wFindSlot_ne .equality .masked 7 0 _ _ _ _ wKey_35 (Or.inl (by decide))]
  rw [wLog_35, wFindSlot_ne .equality .copy 7 6 _ _ _ _ wKey_34 (Or.inl (by decide))]
  rw [wLog_34, wFindSlot_ne .equality .eta 7 0 _ _ _ _ wKey_33 (Or.inl (by decide))]
  rw [wLog_33, wFindSlot_ne .equality .copy 7 6 _ _ _ _ wKey_32 (Or.inl (by decide))]
  rw [wLog_32, wFindSlot_ne .equality .mu 7 0 _ _ _ _ wKey_31 (Or.inl (by decide))]
  rw [wLog_31, wFindSlot_ne .equality .copy 7 6 _ _ _ _ wKey_30 (Or.inl (by decide))]
  rw [wLog_30, wFindSlot_ne .equality .equality 7 9 _ _ _ _ wKey_29 (Or.inr (by decide))]
  rw [wLog_29, wFindSlot_ne .equality .copy 7 6 _ _ _ _ wKey_28 (Or.inl (by decide))]
  rw [wLog_28, wFindSlot_ne .equality .equality 7 8 _ _ _ _ wKey_27 (Or.inr (by decide))]
  rw [wLog_27, wFindSlot_ne .equality .copy 7 6 _ _ _ _ wKey_26 (Or.inl (by decide))]
  rw [wLog_26, wFindSlot_eq .equality 7 _ _ _ _ wKey_25]
theorem wFindSlot_equality_8 :
    findSlot tr .equality 8 wLog = some ⟨⟨230, by decide⟩, (transDig ⟨229, by decide⟩), 0, wLog_27⟩ := by
  change findSlot tr .equality 8 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .equality .copy 8 6 _ _ _ _ wKey_85 (Or.inl (by decide))]
  rw [wLog_85, wFindSlot_ne .equality .finalRounds 8 5 _ _ _ _ wKey_84 (Or.inl (by decide))]
  rw [wLog_84, wFindSlot_ne .equality .copy 8 6 _ _ _ _ wKey_83 (Or.inl (by decide))]
  rw [wLog_83, wFindSlot_ne .equality .finalRounds 8 4 _ _ _ _ wKey_82 (Or.inl (by decide))]
  rw [wLog_82, wFindSlot_ne .equality .copy 8 6 _ _ _ _ wKey_81 (Or.inl (by decide))]
  rw [wLog_81, wFindSlot_ne .equality .finalRounds 8 3 _ _ _ _ wKey_80 (Or.inl (by decide))]
  rw [wLog_80, wFindSlot_ne .equality .copy 8 6 _ _ _ _ wKey_79 (Or.inl (by decide))]
  rw [wLog_79, wFindSlot_ne .equality .finalRounds 8 2 _ _ _ _ wKey_78 (Or.inl (by decide))]
  rw [wLog_78, wFindSlot_ne .equality .copy 8 6 _ _ _ _ wKey_77 (Or.inl (by decide))]
  rw [wLog_77, wFindSlot_ne .equality .finalRounds 8 1 _ _ _ _ wKey_76 (Or.inl (by decide))]
  rw [wLog_76, wFindSlot_ne .equality .copy 8 6 _ _ _ _ wKey_75 (Or.inl (by decide))]
  rw [wLog_75, wFindSlot_ne .equality .finalRounds 8 0 _ _ _ _ wKey_74 (Or.inl (by decide))]
  rw [wLog_74, wFindSlot_ne .equality .copy 8 6 _ _ _ _ wKey_73 (Or.inl (by decide))]
  rw [wLog_73, wFindSlot_ne .equality .finalBatch 8 0 _ _ _ _ wKey_72 (Or.inl (by decide))]
  rw [wLog_72, wFindSlot_ne .equality .copy 8 6 _ _ _ _ wKey_71 (Or.inl (by decide))]
  rw [wLog_71, wFindSlot_ne .equality .residual 8 0 _ _ _ _ wKey_70 (Or.inl (by decide))]
  rw [wLog_70, wFindSlot_ne .equality .copy 8 6 _ _ _ _ wKey_69 (Or.inl (by decide))]
  rw [wLog_69, wFindSlot_ne .equality .copy 8 6 _ _ _ _ wKey_68 (Or.inl (by decide))]
  rw [wLog_68, wFindSlot_ne .equality .copy 8 6 _ _ _ _ wKey_67 (Or.inl (by decide))]
  rw [wLog_67, wFindSlot_ne .equality .queries 8 0 _ _ _ _ wKey_66 (Or.inl (by decide))]
  rw [wLog_66, wFindSlot_ne .equality .copy 8 6 _ _ _ _ wKey_65 (Or.inl (by decide))]
  rw [wLog_65, wFindSlot_ne .equality .fold₁ 8 0 _ _ _ _ wKey_64 (Or.inl (by decide))]
  rw [wLog_64, wFindSlot_ne .equality .copy 8 6 _ _ _ _ wKey_63 (Or.inl (by decide))]
  rw [wLog_63, wFindSlot_ne .equality .fold₀ 8 0 _ _ _ _ wKey_62 (Or.inl (by decide))]
  rw [wLog_62, wFindSlot_ne .equality .copy 8 6 _ _ _ _ wKey_61 (Or.inl (by decide))]
  rw [wLog_61, wFindSlot_ne .equality .kappa 8 0 _ _ _ _ wKey_60 (Or.inl (by decide))]
  rw [wLog_60, wFindSlot_ne .equality .copy 8 6 _ _ _ _ wKey_59 (Or.inl (by decide))]
  rw [wLog_59, wFindSlot_ne .equality .affineBatch 8 0 _ _ _ _ wKey_58 (Or.inl (by decide))]
  rw [wLog_58, wFindSlot_ne .equality .copy 8 5 _ _ _ _ wKey_57 (Or.inl (by decide))]
  rw [wLog_57, wFindSlot_ne .equality .copy 8 6 _ _ _ _ wKey_56 (Or.inl (by decide))]
  rw [wLog_56, wFindSlot_ne .equality .ood 8 0 _ _ _ _ wKey_55 (Or.inl (by decide))]
  rw [wLog_55, wFindSlot_ne .equality .copy 8 6 _ _ _ _ wKey_54 (Or.inl (by decide))]
  rw [wLog_54, wFindSlot_ne .equality .masked 8 9 _ _ _ _ wKey_53 (Or.inl (by decide))]
  rw [wLog_53, wFindSlot_ne .equality .copy 8 6 _ _ _ _ wKey_52 (Or.inl (by decide))]
  rw [wLog_52, wFindSlot_ne .equality .masked 8 8 _ _ _ _ wKey_51 (Or.inl (by decide))]
  rw [wLog_51, wFindSlot_ne .equality .copy 8 6 _ _ _ _ wKey_50 (Or.inl (by decide))]
  rw [wLog_50, wFindSlot_ne .equality .masked 8 7 _ _ _ _ wKey_49 (Or.inl (by decide))]
  rw [wLog_49, wFindSlot_ne .equality .copy 8 6 _ _ _ _ wKey_48 (Or.inl (by decide))]
  rw [wLog_48, wFindSlot_ne .equality .masked 8 6 _ _ _ _ wKey_47 (Or.inl (by decide))]
  rw [wLog_47, wFindSlot_ne .equality .copy 8 6 _ _ _ _ wKey_46 (Or.inl (by decide))]
  rw [wLog_46, wFindSlot_ne .equality .masked 8 5 _ _ _ _ wKey_45 (Or.inl (by decide))]
  rw [wLog_45, wFindSlot_ne .equality .copy 8 6 _ _ _ _ wKey_44 (Or.inl (by decide))]
  rw [wLog_44, wFindSlot_ne .equality .masked 8 4 _ _ _ _ wKey_43 (Or.inl (by decide))]
  rw [wLog_43, wFindSlot_ne .equality .copy 8 6 _ _ _ _ wKey_42 (Or.inl (by decide))]
  rw [wLog_42, wFindSlot_ne .equality .masked 8 3 _ _ _ _ wKey_41 (Or.inl (by decide))]
  rw [wLog_41, wFindSlot_ne .equality .copy 8 6 _ _ _ _ wKey_40 (Or.inl (by decide))]
  rw [wLog_40, wFindSlot_ne .equality .masked 8 2 _ _ _ _ wKey_39 (Or.inl (by decide))]
  rw [wLog_39, wFindSlot_ne .equality .copy 8 6 _ _ _ _ wKey_38 (Or.inl (by decide))]
  rw [wLog_38, wFindSlot_ne .equality .masked 8 1 _ _ _ _ wKey_37 (Or.inl (by decide))]
  rw [wLog_37, wFindSlot_ne .equality .copy 8 6 _ _ _ _ wKey_36 (Or.inl (by decide))]
  rw [wLog_36, wFindSlot_ne .equality .masked 8 0 _ _ _ _ wKey_35 (Or.inl (by decide))]
  rw [wLog_35, wFindSlot_ne .equality .copy 8 6 _ _ _ _ wKey_34 (Or.inl (by decide))]
  rw [wLog_34, wFindSlot_ne .equality .eta 8 0 _ _ _ _ wKey_33 (Or.inl (by decide))]
  rw [wLog_33, wFindSlot_ne .equality .copy 8 6 _ _ _ _ wKey_32 (Or.inl (by decide))]
  rw [wLog_32, wFindSlot_ne .equality .mu 8 0 _ _ _ _ wKey_31 (Or.inl (by decide))]
  rw [wLog_31, wFindSlot_ne .equality .copy 8 6 _ _ _ _ wKey_30 (Or.inl (by decide))]
  rw [wLog_30, wFindSlot_ne .equality .equality 8 9 _ _ _ _ wKey_29 (Or.inr (by decide))]
  rw [wLog_29, wFindSlot_ne .equality .copy 8 6 _ _ _ _ wKey_28 (Or.inl (by decide))]
  rw [wLog_28, wFindSlot_eq .equality 8 _ _ _ _ wKey_27]
theorem wFindSlot_equality_9 :
    findSlot tr .equality 9 wLog = some ⟨⟨233, by decide⟩, (transDig ⟨232, by decide⟩), 0, wLog_29⟩ := by
  change findSlot tr .equality 9 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .equality .copy 9 6 _ _ _ _ wKey_85 (Or.inl (by decide))]
  rw [wLog_85, wFindSlot_ne .equality .finalRounds 9 5 _ _ _ _ wKey_84 (Or.inl (by decide))]
  rw [wLog_84, wFindSlot_ne .equality .copy 9 6 _ _ _ _ wKey_83 (Or.inl (by decide))]
  rw [wLog_83, wFindSlot_ne .equality .finalRounds 9 4 _ _ _ _ wKey_82 (Or.inl (by decide))]
  rw [wLog_82, wFindSlot_ne .equality .copy 9 6 _ _ _ _ wKey_81 (Or.inl (by decide))]
  rw [wLog_81, wFindSlot_ne .equality .finalRounds 9 3 _ _ _ _ wKey_80 (Or.inl (by decide))]
  rw [wLog_80, wFindSlot_ne .equality .copy 9 6 _ _ _ _ wKey_79 (Or.inl (by decide))]
  rw [wLog_79, wFindSlot_ne .equality .finalRounds 9 2 _ _ _ _ wKey_78 (Or.inl (by decide))]
  rw [wLog_78, wFindSlot_ne .equality .copy 9 6 _ _ _ _ wKey_77 (Or.inl (by decide))]
  rw [wLog_77, wFindSlot_ne .equality .finalRounds 9 1 _ _ _ _ wKey_76 (Or.inl (by decide))]
  rw [wLog_76, wFindSlot_ne .equality .copy 9 6 _ _ _ _ wKey_75 (Or.inl (by decide))]
  rw [wLog_75, wFindSlot_ne .equality .finalRounds 9 0 _ _ _ _ wKey_74 (Or.inl (by decide))]
  rw [wLog_74, wFindSlot_ne .equality .copy 9 6 _ _ _ _ wKey_73 (Or.inl (by decide))]
  rw [wLog_73, wFindSlot_ne .equality .finalBatch 9 0 _ _ _ _ wKey_72 (Or.inl (by decide))]
  rw [wLog_72, wFindSlot_ne .equality .copy 9 6 _ _ _ _ wKey_71 (Or.inl (by decide))]
  rw [wLog_71, wFindSlot_ne .equality .residual 9 0 _ _ _ _ wKey_70 (Or.inl (by decide))]
  rw [wLog_70, wFindSlot_ne .equality .copy 9 6 _ _ _ _ wKey_69 (Or.inl (by decide))]
  rw [wLog_69, wFindSlot_ne .equality .copy 9 6 _ _ _ _ wKey_68 (Or.inl (by decide))]
  rw [wLog_68, wFindSlot_ne .equality .copy 9 6 _ _ _ _ wKey_67 (Or.inl (by decide))]
  rw [wLog_67, wFindSlot_ne .equality .queries 9 0 _ _ _ _ wKey_66 (Or.inl (by decide))]
  rw [wLog_66, wFindSlot_ne .equality .copy 9 6 _ _ _ _ wKey_65 (Or.inl (by decide))]
  rw [wLog_65, wFindSlot_ne .equality .fold₁ 9 0 _ _ _ _ wKey_64 (Or.inl (by decide))]
  rw [wLog_64, wFindSlot_ne .equality .copy 9 6 _ _ _ _ wKey_63 (Or.inl (by decide))]
  rw [wLog_63, wFindSlot_ne .equality .fold₀ 9 0 _ _ _ _ wKey_62 (Or.inl (by decide))]
  rw [wLog_62, wFindSlot_ne .equality .copy 9 6 _ _ _ _ wKey_61 (Or.inl (by decide))]
  rw [wLog_61, wFindSlot_ne .equality .kappa 9 0 _ _ _ _ wKey_60 (Or.inl (by decide))]
  rw [wLog_60, wFindSlot_ne .equality .copy 9 6 _ _ _ _ wKey_59 (Or.inl (by decide))]
  rw [wLog_59, wFindSlot_ne .equality .affineBatch 9 0 _ _ _ _ wKey_58 (Or.inl (by decide))]
  rw [wLog_58, wFindSlot_ne .equality .copy 9 5 _ _ _ _ wKey_57 (Or.inl (by decide))]
  rw [wLog_57, wFindSlot_ne .equality .copy 9 6 _ _ _ _ wKey_56 (Or.inl (by decide))]
  rw [wLog_56, wFindSlot_ne .equality .ood 9 0 _ _ _ _ wKey_55 (Or.inl (by decide))]
  rw [wLog_55, wFindSlot_ne .equality .copy 9 6 _ _ _ _ wKey_54 (Or.inl (by decide))]
  rw [wLog_54, wFindSlot_ne .equality .masked 9 9 _ _ _ _ wKey_53 (Or.inl (by decide))]
  rw [wLog_53, wFindSlot_ne .equality .copy 9 6 _ _ _ _ wKey_52 (Or.inl (by decide))]
  rw [wLog_52, wFindSlot_ne .equality .masked 9 8 _ _ _ _ wKey_51 (Or.inl (by decide))]
  rw [wLog_51, wFindSlot_ne .equality .copy 9 6 _ _ _ _ wKey_50 (Or.inl (by decide))]
  rw [wLog_50, wFindSlot_ne .equality .masked 9 7 _ _ _ _ wKey_49 (Or.inl (by decide))]
  rw [wLog_49, wFindSlot_ne .equality .copy 9 6 _ _ _ _ wKey_48 (Or.inl (by decide))]
  rw [wLog_48, wFindSlot_ne .equality .masked 9 6 _ _ _ _ wKey_47 (Or.inl (by decide))]
  rw [wLog_47, wFindSlot_ne .equality .copy 9 6 _ _ _ _ wKey_46 (Or.inl (by decide))]
  rw [wLog_46, wFindSlot_ne .equality .masked 9 5 _ _ _ _ wKey_45 (Or.inl (by decide))]
  rw [wLog_45, wFindSlot_ne .equality .copy 9 6 _ _ _ _ wKey_44 (Or.inl (by decide))]
  rw [wLog_44, wFindSlot_ne .equality .masked 9 4 _ _ _ _ wKey_43 (Or.inl (by decide))]
  rw [wLog_43, wFindSlot_ne .equality .copy 9 6 _ _ _ _ wKey_42 (Or.inl (by decide))]
  rw [wLog_42, wFindSlot_ne .equality .masked 9 3 _ _ _ _ wKey_41 (Or.inl (by decide))]
  rw [wLog_41, wFindSlot_ne .equality .copy 9 6 _ _ _ _ wKey_40 (Or.inl (by decide))]
  rw [wLog_40, wFindSlot_ne .equality .masked 9 2 _ _ _ _ wKey_39 (Or.inl (by decide))]
  rw [wLog_39, wFindSlot_ne .equality .copy 9 6 _ _ _ _ wKey_38 (Or.inl (by decide))]
  rw [wLog_38, wFindSlot_ne .equality .masked 9 1 _ _ _ _ wKey_37 (Or.inl (by decide))]
  rw [wLog_37, wFindSlot_ne .equality .copy 9 6 _ _ _ _ wKey_36 (Or.inl (by decide))]
  rw [wLog_36, wFindSlot_ne .equality .masked 9 0 _ _ _ _ wKey_35 (Or.inl (by decide))]
  rw [wLog_35, wFindSlot_ne .equality .copy 9 6 _ _ _ _ wKey_34 (Or.inl (by decide))]
  rw [wLog_34, wFindSlot_ne .equality .eta 9 0 _ _ _ _ wKey_33 (Or.inl (by decide))]
  rw [wLog_33, wFindSlot_ne .equality .copy 9 6 _ _ _ _ wKey_32 (Or.inl (by decide))]
  rw [wLog_32, wFindSlot_ne .equality .mu 9 0 _ _ _ _ wKey_31 (Or.inl (by decide))]
  rw [wLog_31, wFindSlot_ne .equality .copy 9 6 _ _ _ _ wKey_30 (Or.inl (by decide))]
  rw [wLog_30, wFindSlot_eq .equality 9 _ _ _ _ wKey_29]
theorem wFindSlot_mu_0 :
    findSlot tr .mu 0 wLog = some ⟨⟨236, by decide⟩, (transDig ⟨235, by decide⟩), 0, wLog_31⟩ := by
  change findSlot tr .mu 0 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .mu .copy 0 6 _ _ _ _ wKey_85 (Or.inl (by decide))]
  rw [wLog_85, wFindSlot_ne .mu .finalRounds 0 5 _ _ _ _ wKey_84 (Or.inl (by decide))]
  rw [wLog_84, wFindSlot_ne .mu .copy 0 6 _ _ _ _ wKey_83 (Or.inl (by decide))]
  rw [wLog_83, wFindSlot_ne .mu .finalRounds 0 4 _ _ _ _ wKey_82 (Or.inl (by decide))]
  rw [wLog_82, wFindSlot_ne .mu .copy 0 6 _ _ _ _ wKey_81 (Or.inl (by decide))]
  rw [wLog_81, wFindSlot_ne .mu .finalRounds 0 3 _ _ _ _ wKey_80 (Or.inl (by decide))]
  rw [wLog_80, wFindSlot_ne .mu .copy 0 6 _ _ _ _ wKey_79 (Or.inl (by decide))]
  rw [wLog_79, wFindSlot_ne .mu .finalRounds 0 2 _ _ _ _ wKey_78 (Or.inl (by decide))]
  rw [wLog_78, wFindSlot_ne .mu .copy 0 6 _ _ _ _ wKey_77 (Or.inl (by decide))]
  rw [wLog_77, wFindSlot_ne .mu .finalRounds 0 1 _ _ _ _ wKey_76 (Or.inl (by decide))]
  rw [wLog_76, wFindSlot_ne .mu .copy 0 6 _ _ _ _ wKey_75 (Or.inl (by decide))]
  rw [wLog_75, wFindSlot_ne .mu .finalRounds 0 0 _ _ _ _ wKey_74 (Or.inl (by decide))]
  rw [wLog_74, wFindSlot_ne .mu .copy 0 6 _ _ _ _ wKey_73 (Or.inl (by decide))]
  rw [wLog_73, wFindSlot_ne .mu .finalBatch 0 0 _ _ _ _ wKey_72 (Or.inl (by decide))]
  rw [wLog_72, wFindSlot_ne .mu .copy 0 6 _ _ _ _ wKey_71 (Or.inl (by decide))]
  rw [wLog_71, wFindSlot_ne .mu .residual 0 0 _ _ _ _ wKey_70 (Or.inl (by decide))]
  rw [wLog_70, wFindSlot_ne .mu .copy 0 6 _ _ _ _ wKey_69 (Or.inl (by decide))]
  rw [wLog_69, wFindSlot_ne .mu .copy 0 6 _ _ _ _ wKey_68 (Or.inl (by decide))]
  rw [wLog_68, wFindSlot_ne .mu .copy 0 6 _ _ _ _ wKey_67 (Or.inl (by decide))]
  rw [wLog_67, wFindSlot_ne .mu .queries 0 0 _ _ _ _ wKey_66 (Or.inl (by decide))]
  rw [wLog_66, wFindSlot_ne .mu .copy 0 6 _ _ _ _ wKey_65 (Or.inl (by decide))]
  rw [wLog_65, wFindSlot_ne .mu .fold₁ 0 0 _ _ _ _ wKey_64 (Or.inl (by decide))]
  rw [wLog_64, wFindSlot_ne .mu .copy 0 6 _ _ _ _ wKey_63 (Or.inl (by decide))]
  rw [wLog_63, wFindSlot_ne .mu .fold₀ 0 0 _ _ _ _ wKey_62 (Or.inl (by decide))]
  rw [wLog_62, wFindSlot_ne .mu .copy 0 6 _ _ _ _ wKey_61 (Or.inl (by decide))]
  rw [wLog_61, wFindSlot_ne .mu .kappa 0 0 _ _ _ _ wKey_60 (Or.inl (by decide))]
  rw [wLog_60, wFindSlot_ne .mu .copy 0 6 _ _ _ _ wKey_59 (Or.inl (by decide))]
  rw [wLog_59, wFindSlot_ne .mu .affineBatch 0 0 _ _ _ _ wKey_58 (Or.inl (by decide))]
  rw [wLog_58, wFindSlot_ne .mu .copy 0 5 _ _ _ _ wKey_57 (Or.inl (by decide))]
  rw [wLog_57, wFindSlot_ne .mu .copy 0 6 _ _ _ _ wKey_56 (Or.inl (by decide))]
  rw [wLog_56, wFindSlot_ne .mu .ood 0 0 _ _ _ _ wKey_55 (Or.inl (by decide))]
  rw [wLog_55, wFindSlot_ne .mu .copy 0 6 _ _ _ _ wKey_54 (Or.inl (by decide))]
  rw [wLog_54, wFindSlot_ne .mu .masked 0 9 _ _ _ _ wKey_53 (Or.inl (by decide))]
  rw [wLog_53, wFindSlot_ne .mu .copy 0 6 _ _ _ _ wKey_52 (Or.inl (by decide))]
  rw [wLog_52, wFindSlot_ne .mu .masked 0 8 _ _ _ _ wKey_51 (Or.inl (by decide))]
  rw [wLog_51, wFindSlot_ne .mu .copy 0 6 _ _ _ _ wKey_50 (Or.inl (by decide))]
  rw [wLog_50, wFindSlot_ne .mu .masked 0 7 _ _ _ _ wKey_49 (Or.inl (by decide))]
  rw [wLog_49, wFindSlot_ne .mu .copy 0 6 _ _ _ _ wKey_48 (Or.inl (by decide))]
  rw [wLog_48, wFindSlot_ne .mu .masked 0 6 _ _ _ _ wKey_47 (Or.inl (by decide))]
  rw [wLog_47, wFindSlot_ne .mu .copy 0 6 _ _ _ _ wKey_46 (Or.inl (by decide))]
  rw [wLog_46, wFindSlot_ne .mu .masked 0 5 _ _ _ _ wKey_45 (Or.inl (by decide))]
  rw [wLog_45, wFindSlot_ne .mu .copy 0 6 _ _ _ _ wKey_44 (Or.inl (by decide))]
  rw [wLog_44, wFindSlot_ne .mu .masked 0 4 _ _ _ _ wKey_43 (Or.inl (by decide))]
  rw [wLog_43, wFindSlot_ne .mu .copy 0 6 _ _ _ _ wKey_42 (Or.inl (by decide))]
  rw [wLog_42, wFindSlot_ne .mu .masked 0 3 _ _ _ _ wKey_41 (Or.inl (by decide))]
  rw [wLog_41, wFindSlot_ne .mu .copy 0 6 _ _ _ _ wKey_40 (Or.inl (by decide))]
  rw [wLog_40, wFindSlot_ne .mu .masked 0 2 _ _ _ _ wKey_39 (Or.inl (by decide))]
  rw [wLog_39, wFindSlot_ne .mu .copy 0 6 _ _ _ _ wKey_38 (Or.inl (by decide))]
  rw [wLog_38, wFindSlot_ne .mu .masked 0 1 _ _ _ _ wKey_37 (Or.inl (by decide))]
  rw [wLog_37, wFindSlot_ne .mu .copy 0 6 _ _ _ _ wKey_36 (Or.inl (by decide))]
  rw [wLog_36, wFindSlot_ne .mu .masked 0 0 _ _ _ _ wKey_35 (Or.inl (by decide))]
  rw [wLog_35, wFindSlot_ne .mu .copy 0 6 _ _ _ _ wKey_34 (Or.inl (by decide))]
  rw [wLog_34, wFindSlot_ne .mu .eta 0 0 _ _ _ _ wKey_33 (Or.inl (by decide))]
  rw [wLog_33, wFindSlot_ne .mu .copy 0 6 _ _ _ _ wKey_32 (Or.inl (by decide))]
  rw [wLog_32, wFindSlot_eq .mu 0 _ _ _ _ wKey_31]
theorem wFindSlot_eta_0 :
    findSlot tr .eta 0 wLog = some ⟨⟨239, by decide⟩, (transDig ⟨238, by decide⟩), 0, wLog_33⟩ := by
  change findSlot tr .eta 0 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .eta .copy 0 6 _ _ _ _ wKey_85 (Or.inl (by decide))]
  rw [wLog_85, wFindSlot_ne .eta .finalRounds 0 5 _ _ _ _ wKey_84 (Or.inl (by decide))]
  rw [wLog_84, wFindSlot_ne .eta .copy 0 6 _ _ _ _ wKey_83 (Or.inl (by decide))]
  rw [wLog_83, wFindSlot_ne .eta .finalRounds 0 4 _ _ _ _ wKey_82 (Or.inl (by decide))]
  rw [wLog_82, wFindSlot_ne .eta .copy 0 6 _ _ _ _ wKey_81 (Or.inl (by decide))]
  rw [wLog_81, wFindSlot_ne .eta .finalRounds 0 3 _ _ _ _ wKey_80 (Or.inl (by decide))]
  rw [wLog_80, wFindSlot_ne .eta .copy 0 6 _ _ _ _ wKey_79 (Or.inl (by decide))]
  rw [wLog_79, wFindSlot_ne .eta .finalRounds 0 2 _ _ _ _ wKey_78 (Or.inl (by decide))]
  rw [wLog_78, wFindSlot_ne .eta .copy 0 6 _ _ _ _ wKey_77 (Or.inl (by decide))]
  rw [wLog_77, wFindSlot_ne .eta .finalRounds 0 1 _ _ _ _ wKey_76 (Or.inl (by decide))]
  rw [wLog_76, wFindSlot_ne .eta .copy 0 6 _ _ _ _ wKey_75 (Or.inl (by decide))]
  rw [wLog_75, wFindSlot_ne .eta .finalRounds 0 0 _ _ _ _ wKey_74 (Or.inl (by decide))]
  rw [wLog_74, wFindSlot_ne .eta .copy 0 6 _ _ _ _ wKey_73 (Or.inl (by decide))]
  rw [wLog_73, wFindSlot_ne .eta .finalBatch 0 0 _ _ _ _ wKey_72 (Or.inl (by decide))]
  rw [wLog_72, wFindSlot_ne .eta .copy 0 6 _ _ _ _ wKey_71 (Or.inl (by decide))]
  rw [wLog_71, wFindSlot_ne .eta .residual 0 0 _ _ _ _ wKey_70 (Or.inl (by decide))]
  rw [wLog_70, wFindSlot_ne .eta .copy 0 6 _ _ _ _ wKey_69 (Or.inl (by decide))]
  rw [wLog_69, wFindSlot_ne .eta .copy 0 6 _ _ _ _ wKey_68 (Or.inl (by decide))]
  rw [wLog_68, wFindSlot_ne .eta .copy 0 6 _ _ _ _ wKey_67 (Or.inl (by decide))]
  rw [wLog_67, wFindSlot_ne .eta .queries 0 0 _ _ _ _ wKey_66 (Or.inl (by decide))]
  rw [wLog_66, wFindSlot_ne .eta .copy 0 6 _ _ _ _ wKey_65 (Or.inl (by decide))]
  rw [wLog_65, wFindSlot_ne .eta .fold₁ 0 0 _ _ _ _ wKey_64 (Or.inl (by decide))]
  rw [wLog_64, wFindSlot_ne .eta .copy 0 6 _ _ _ _ wKey_63 (Or.inl (by decide))]
  rw [wLog_63, wFindSlot_ne .eta .fold₀ 0 0 _ _ _ _ wKey_62 (Or.inl (by decide))]
  rw [wLog_62, wFindSlot_ne .eta .copy 0 6 _ _ _ _ wKey_61 (Or.inl (by decide))]
  rw [wLog_61, wFindSlot_ne .eta .kappa 0 0 _ _ _ _ wKey_60 (Or.inl (by decide))]
  rw [wLog_60, wFindSlot_ne .eta .copy 0 6 _ _ _ _ wKey_59 (Or.inl (by decide))]
  rw [wLog_59, wFindSlot_ne .eta .affineBatch 0 0 _ _ _ _ wKey_58 (Or.inl (by decide))]
  rw [wLog_58, wFindSlot_ne .eta .copy 0 5 _ _ _ _ wKey_57 (Or.inl (by decide))]
  rw [wLog_57, wFindSlot_ne .eta .copy 0 6 _ _ _ _ wKey_56 (Or.inl (by decide))]
  rw [wLog_56, wFindSlot_ne .eta .ood 0 0 _ _ _ _ wKey_55 (Or.inl (by decide))]
  rw [wLog_55, wFindSlot_ne .eta .copy 0 6 _ _ _ _ wKey_54 (Or.inl (by decide))]
  rw [wLog_54, wFindSlot_ne .eta .masked 0 9 _ _ _ _ wKey_53 (Or.inl (by decide))]
  rw [wLog_53, wFindSlot_ne .eta .copy 0 6 _ _ _ _ wKey_52 (Or.inl (by decide))]
  rw [wLog_52, wFindSlot_ne .eta .masked 0 8 _ _ _ _ wKey_51 (Or.inl (by decide))]
  rw [wLog_51, wFindSlot_ne .eta .copy 0 6 _ _ _ _ wKey_50 (Or.inl (by decide))]
  rw [wLog_50, wFindSlot_ne .eta .masked 0 7 _ _ _ _ wKey_49 (Or.inl (by decide))]
  rw [wLog_49, wFindSlot_ne .eta .copy 0 6 _ _ _ _ wKey_48 (Or.inl (by decide))]
  rw [wLog_48, wFindSlot_ne .eta .masked 0 6 _ _ _ _ wKey_47 (Or.inl (by decide))]
  rw [wLog_47, wFindSlot_ne .eta .copy 0 6 _ _ _ _ wKey_46 (Or.inl (by decide))]
  rw [wLog_46, wFindSlot_ne .eta .masked 0 5 _ _ _ _ wKey_45 (Or.inl (by decide))]
  rw [wLog_45, wFindSlot_ne .eta .copy 0 6 _ _ _ _ wKey_44 (Or.inl (by decide))]
  rw [wLog_44, wFindSlot_ne .eta .masked 0 4 _ _ _ _ wKey_43 (Or.inl (by decide))]
  rw [wLog_43, wFindSlot_ne .eta .copy 0 6 _ _ _ _ wKey_42 (Or.inl (by decide))]
  rw [wLog_42, wFindSlot_ne .eta .masked 0 3 _ _ _ _ wKey_41 (Or.inl (by decide))]
  rw [wLog_41, wFindSlot_ne .eta .copy 0 6 _ _ _ _ wKey_40 (Or.inl (by decide))]
  rw [wLog_40, wFindSlot_ne .eta .masked 0 2 _ _ _ _ wKey_39 (Or.inl (by decide))]
  rw [wLog_39, wFindSlot_ne .eta .copy 0 6 _ _ _ _ wKey_38 (Or.inl (by decide))]
  rw [wLog_38, wFindSlot_ne .eta .masked 0 1 _ _ _ _ wKey_37 (Or.inl (by decide))]
  rw [wLog_37, wFindSlot_ne .eta .copy 0 6 _ _ _ _ wKey_36 (Or.inl (by decide))]
  rw [wLog_36, wFindSlot_ne .eta .masked 0 0 _ _ _ _ wKey_35 (Or.inl (by decide))]
  rw [wLog_35, wFindSlot_ne .eta .copy 0 6 _ _ _ _ wKey_34 (Or.inl (by decide))]
  rw [wLog_34, wFindSlot_eq .eta 0 _ _ _ _ wKey_33]
theorem wFindSlot_masked_0 :
    findSlot tr .masked 0 wLog = some ⟨⟨242, by decide⟩, (transDig ⟨241, by decide⟩), 0, wLog_35⟩ := by
  change findSlot tr .masked 0 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .masked .copy 0 6 _ _ _ _ wKey_85 (Or.inl (by decide))]
  rw [wLog_85, wFindSlot_ne .masked .finalRounds 0 5 _ _ _ _ wKey_84 (Or.inl (by decide))]
  rw [wLog_84, wFindSlot_ne .masked .copy 0 6 _ _ _ _ wKey_83 (Or.inl (by decide))]
  rw [wLog_83, wFindSlot_ne .masked .finalRounds 0 4 _ _ _ _ wKey_82 (Or.inl (by decide))]
  rw [wLog_82, wFindSlot_ne .masked .copy 0 6 _ _ _ _ wKey_81 (Or.inl (by decide))]
  rw [wLog_81, wFindSlot_ne .masked .finalRounds 0 3 _ _ _ _ wKey_80 (Or.inl (by decide))]
  rw [wLog_80, wFindSlot_ne .masked .copy 0 6 _ _ _ _ wKey_79 (Or.inl (by decide))]
  rw [wLog_79, wFindSlot_ne .masked .finalRounds 0 2 _ _ _ _ wKey_78 (Or.inl (by decide))]
  rw [wLog_78, wFindSlot_ne .masked .copy 0 6 _ _ _ _ wKey_77 (Or.inl (by decide))]
  rw [wLog_77, wFindSlot_ne .masked .finalRounds 0 1 _ _ _ _ wKey_76 (Or.inl (by decide))]
  rw [wLog_76, wFindSlot_ne .masked .copy 0 6 _ _ _ _ wKey_75 (Or.inl (by decide))]
  rw [wLog_75, wFindSlot_ne .masked .finalRounds 0 0 _ _ _ _ wKey_74 (Or.inl (by decide))]
  rw [wLog_74, wFindSlot_ne .masked .copy 0 6 _ _ _ _ wKey_73 (Or.inl (by decide))]
  rw [wLog_73, wFindSlot_ne .masked .finalBatch 0 0 _ _ _ _ wKey_72 (Or.inl (by decide))]
  rw [wLog_72, wFindSlot_ne .masked .copy 0 6 _ _ _ _ wKey_71 (Or.inl (by decide))]
  rw [wLog_71, wFindSlot_ne .masked .residual 0 0 _ _ _ _ wKey_70 (Or.inl (by decide))]
  rw [wLog_70, wFindSlot_ne .masked .copy 0 6 _ _ _ _ wKey_69 (Or.inl (by decide))]
  rw [wLog_69, wFindSlot_ne .masked .copy 0 6 _ _ _ _ wKey_68 (Or.inl (by decide))]
  rw [wLog_68, wFindSlot_ne .masked .copy 0 6 _ _ _ _ wKey_67 (Or.inl (by decide))]
  rw [wLog_67, wFindSlot_ne .masked .queries 0 0 _ _ _ _ wKey_66 (Or.inl (by decide))]
  rw [wLog_66, wFindSlot_ne .masked .copy 0 6 _ _ _ _ wKey_65 (Or.inl (by decide))]
  rw [wLog_65, wFindSlot_ne .masked .fold₁ 0 0 _ _ _ _ wKey_64 (Or.inl (by decide))]
  rw [wLog_64, wFindSlot_ne .masked .copy 0 6 _ _ _ _ wKey_63 (Or.inl (by decide))]
  rw [wLog_63, wFindSlot_ne .masked .fold₀ 0 0 _ _ _ _ wKey_62 (Or.inl (by decide))]
  rw [wLog_62, wFindSlot_ne .masked .copy 0 6 _ _ _ _ wKey_61 (Or.inl (by decide))]
  rw [wLog_61, wFindSlot_ne .masked .kappa 0 0 _ _ _ _ wKey_60 (Or.inl (by decide))]
  rw [wLog_60, wFindSlot_ne .masked .copy 0 6 _ _ _ _ wKey_59 (Or.inl (by decide))]
  rw [wLog_59, wFindSlot_ne .masked .affineBatch 0 0 _ _ _ _ wKey_58 (Or.inl (by decide))]
  rw [wLog_58, wFindSlot_ne .masked .copy 0 5 _ _ _ _ wKey_57 (Or.inl (by decide))]
  rw [wLog_57, wFindSlot_ne .masked .copy 0 6 _ _ _ _ wKey_56 (Or.inl (by decide))]
  rw [wLog_56, wFindSlot_ne .masked .ood 0 0 _ _ _ _ wKey_55 (Or.inl (by decide))]
  rw [wLog_55, wFindSlot_ne .masked .copy 0 6 _ _ _ _ wKey_54 (Or.inl (by decide))]
  rw [wLog_54, wFindSlot_ne .masked .masked 0 9 _ _ _ _ wKey_53 (Or.inr (by decide))]
  rw [wLog_53, wFindSlot_ne .masked .copy 0 6 _ _ _ _ wKey_52 (Or.inl (by decide))]
  rw [wLog_52, wFindSlot_ne .masked .masked 0 8 _ _ _ _ wKey_51 (Or.inr (by decide))]
  rw [wLog_51, wFindSlot_ne .masked .copy 0 6 _ _ _ _ wKey_50 (Or.inl (by decide))]
  rw [wLog_50, wFindSlot_ne .masked .masked 0 7 _ _ _ _ wKey_49 (Or.inr (by decide))]
  rw [wLog_49, wFindSlot_ne .masked .copy 0 6 _ _ _ _ wKey_48 (Or.inl (by decide))]
  rw [wLog_48, wFindSlot_ne .masked .masked 0 6 _ _ _ _ wKey_47 (Or.inr (by decide))]
  rw [wLog_47, wFindSlot_ne .masked .copy 0 6 _ _ _ _ wKey_46 (Or.inl (by decide))]
  rw [wLog_46, wFindSlot_ne .masked .masked 0 5 _ _ _ _ wKey_45 (Or.inr (by decide))]
  rw [wLog_45, wFindSlot_ne .masked .copy 0 6 _ _ _ _ wKey_44 (Or.inl (by decide))]
  rw [wLog_44, wFindSlot_ne .masked .masked 0 4 _ _ _ _ wKey_43 (Or.inr (by decide))]
  rw [wLog_43, wFindSlot_ne .masked .copy 0 6 _ _ _ _ wKey_42 (Or.inl (by decide))]
  rw [wLog_42, wFindSlot_ne .masked .masked 0 3 _ _ _ _ wKey_41 (Or.inr (by decide))]
  rw [wLog_41, wFindSlot_ne .masked .copy 0 6 _ _ _ _ wKey_40 (Or.inl (by decide))]
  rw [wLog_40, wFindSlot_ne .masked .masked 0 2 _ _ _ _ wKey_39 (Or.inr (by decide))]
  rw [wLog_39, wFindSlot_ne .masked .copy 0 6 _ _ _ _ wKey_38 (Or.inl (by decide))]
  rw [wLog_38, wFindSlot_ne .masked .masked 0 1 _ _ _ _ wKey_37 (Or.inr (by decide))]
  rw [wLog_37, wFindSlot_ne .masked .copy 0 6 _ _ _ _ wKey_36 (Or.inl (by decide))]
  rw [wLog_36, wFindSlot_eq .masked 0 _ _ _ _ wKey_35]
theorem wFindSlot_masked_1 :
    findSlot tr .masked 1 wLog = some ⟨⟨245, by decide⟩, (transDig ⟨244, by decide⟩), 0, wLog_37⟩ := by
  change findSlot tr .masked 1 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .masked .copy 1 6 _ _ _ _ wKey_85 (Or.inl (by decide))]
  rw [wLog_85, wFindSlot_ne .masked .finalRounds 1 5 _ _ _ _ wKey_84 (Or.inl (by decide))]
  rw [wLog_84, wFindSlot_ne .masked .copy 1 6 _ _ _ _ wKey_83 (Or.inl (by decide))]
  rw [wLog_83, wFindSlot_ne .masked .finalRounds 1 4 _ _ _ _ wKey_82 (Or.inl (by decide))]
  rw [wLog_82, wFindSlot_ne .masked .copy 1 6 _ _ _ _ wKey_81 (Or.inl (by decide))]
  rw [wLog_81, wFindSlot_ne .masked .finalRounds 1 3 _ _ _ _ wKey_80 (Or.inl (by decide))]
  rw [wLog_80, wFindSlot_ne .masked .copy 1 6 _ _ _ _ wKey_79 (Or.inl (by decide))]
  rw [wLog_79, wFindSlot_ne .masked .finalRounds 1 2 _ _ _ _ wKey_78 (Or.inl (by decide))]
  rw [wLog_78, wFindSlot_ne .masked .copy 1 6 _ _ _ _ wKey_77 (Or.inl (by decide))]
  rw [wLog_77, wFindSlot_ne .masked .finalRounds 1 1 _ _ _ _ wKey_76 (Or.inl (by decide))]
  rw [wLog_76, wFindSlot_ne .masked .copy 1 6 _ _ _ _ wKey_75 (Or.inl (by decide))]
  rw [wLog_75, wFindSlot_ne .masked .finalRounds 1 0 _ _ _ _ wKey_74 (Or.inl (by decide))]
  rw [wLog_74, wFindSlot_ne .masked .copy 1 6 _ _ _ _ wKey_73 (Or.inl (by decide))]
  rw [wLog_73, wFindSlot_ne .masked .finalBatch 1 0 _ _ _ _ wKey_72 (Or.inl (by decide))]
  rw [wLog_72, wFindSlot_ne .masked .copy 1 6 _ _ _ _ wKey_71 (Or.inl (by decide))]
  rw [wLog_71, wFindSlot_ne .masked .residual 1 0 _ _ _ _ wKey_70 (Or.inl (by decide))]
  rw [wLog_70, wFindSlot_ne .masked .copy 1 6 _ _ _ _ wKey_69 (Or.inl (by decide))]
  rw [wLog_69, wFindSlot_ne .masked .copy 1 6 _ _ _ _ wKey_68 (Or.inl (by decide))]
  rw [wLog_68, wFindSlot_ne .masked .copy 1 6 _ _ _ _ wKey_67 (Or.inl (by decide))]
  rw [wLog_67, wFindSlot_ne .masked .queries 1 0 _ _ _ _ wKey_66 (Or.inl (by decide))]
  rw [wLog_66, wFindSlot_ne .masked .copy 1 6 _ _ _ _ wKey_65 (Or.inl (by decide))]
  rw [wLog_65, wFindSlot_ne .masked .fold₁ 1 0 _ _ _ _ wKey_64 (Or.inl (by decide))]
  rw [wLog_64, wFindSlot_ne .masked .copy 1 6 _ _ _ _ wKey_63 (Or.inl (by decide))]
  rw [wLog_63, wFindSlot_ne .masked .fold₀ 1 0 _ _ _ _ wKey_62 (Or.inl (by decide))]
  rw [wLog_62, wFindSlot_ne .masked .copy 1 6 _ _ _ _ wKey_61 (Or.inl (by decide))]
  rw [wLog_61, wFindSlot_ne .masked .kappa 1 0 _ _ _ _ wKey_60 (Or.inl (by decide))]
  rw [wLog_60, wFindSlot_ne .masked .copy 1 6 _ _ _ _ wKey_59 (Or.inl (by decide))]
  rw [wLog_59, wFindSlot_ne .masked .affineBatch 1 0 _ _ _ _ wKey_58 (Or.inl (by decide))]
  rw [wLog_58, wFindSlot_ne .masked .copy 1 5 _ _ _ _ wKey_57 (Or.inl (by decide))]
  rw [wLog_57, wFindSlot_ne .masked .copy 1 6 _ _ _ _ wKey_56 (Or.inl (by decide))]
  rw [wLog_56, wFindSlot_ne .masked .ood 1 0 _ _ _ _ wKey_55 (Or.inl (by decide))]
  rw [wLog_55, wFindSlot_ne .masked .copy 1 6 _ _ _ _ wKey_54 (Or.inl (by decide))]
  rw [wLog_54, wFindSlot_ne .masked .masked 1 9 _ _ _ _ wKey_53 (Or.inr (by decide))]
  rw [wLog_53, wFindSlot_ne .masked .copy 1 6 _ _ _ _ wKey_52 (Or.inl (by decide))]
  rw [wLog_52, wFindSlot_ne .masked .masked 1 8 _ _ _ _ wKey_51 (Or.inr (by decide))]
  rw [wLog_51, wFindSlot_ne .masked .copy 1 6 _ _ _ _ wKey_50 (Or.inl (by decide))]
  rw [wLog_50, wFindSlot_ne .masked .masked 1 7 _ _ _ _ wKey_49 (Or.inr (by decide))]
  rw [wLog_49, wFindSlot_ne .masked .copy 1 6 _ _ _ _ wKey_48 (Or.inl (by decide))]
  rw [wLog_48, wFindSlot_ne .masked .masked 1 6 _ _ _ _ wKey_47 (Or.inr (by decide))]
  rw [wLog_47, wFindSlot_ne .masked .copy 1 6 _ _ _ _ wKey_46 (Or.inl (by decide))]
  rw [wLog_46, wFindSlot_ne .masked .masked 1 5 _ _ _ _ wKey_45 (Or.inr (by decide))]
  rw [wLog_45, wFindSlot_ne .masked .copy 1 6 _ _ _ _ wKey_44 (Or.inl (by decide))]
  rw [wLog_44, wFindSlot_ne .masked .masked 1 4 _ _ _ _ wKey_43 (Or.inr (by decide))]
  rw [wLog_43, wFindSlot_ne .masked .copy 1 6 _ _ _ _ wKey_42 (Or.inl (by decide))]
  rw [wLog_42, wFindSlot_ne .masked .masked 1 3 _ _ _ _ wKey_41 (Or.inr (by decide))]
  rw [wLog_41, wFindSlot_ne .masked .copy 1 6 _ _ _ _ wKey_40 (Or.inl (by decide))]
  rw [wLog_40, wFindSlot_ne .masked .masked 1 2 _ _ _ _ wKey_39 (Or.inr (by decide))]
  rw [wLog_39, wFindSlot_ne .masked .copy 1 6 _ _ _ _ wKey_38 (Or.inl (by decide))]
  rw [wLog_38, wFindSlot_eq .masked 1 _ _ _ _ wKey_37]
theorem wFindSlot_masked_2 :
    findSlot tr .masked 2 wLog = some ⟨⟨248, by decide⟩, (transDig ⟨247, by decide⟩), 0, wLog_39⟩ := by
  change findSlot tr .masked 2 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .masked .copy 2 6 _ _ _ _ wKey_85 (Or.inl (by decide))]
  rw [wLog_85, wFindSlot_ne .masked .finalRounds 2 5 _ _ _ _ wKey_84 (Or.inl (by decide))]
  rw [wLog_84, wFindSlot_ne .masked .copy 2 6 _ _ _ _ wKey_83 (Or.inl (by decide))]
  rw [wLog_83, wFindSlot_ne .masked .finalRounds 2 4 _ _ _ _ wKey_82 (Or.inl (by decide))]
  rw [wLog_82, wFindSlot_ne .masked .copy 2 6 _ _ _ _ wKey_81 (Or.inl (by decide))]
  rw [wLog_81, wFindSlot_ne .masked .finalRounds 2 3 _ _ _ _ wKey_80 (Or.inl (by decide))]
  rw [wLog_80, wFindSlot_ne .masked .copy 2 6 _ _ _ _ wKey_79 (Or.inl (by decide))]
  rw [wLog_79, wFindSlot_ne .masked .finalRounds 2 2 _ _ _ _ wKey_78 (Or.inl (by decide))]
  rw [wLog_78, wFindSlot_ne .masked .copy 2 6 _ _ _ _ wKey_77 (Or.inl (by decide))]
  rw [wLog_77, wFindSlot_ne .masked .finalRounds 2 1 _ _ _ _ wKey_76 (Or.inl (by decide))]
  rw [wLog_76, wFindSlot_ne .masked .copy 2 6 _ _ _ _ wKey_75 (Or.inl (by decide))]
  rw [wLog_75, wFindSlot_ne .masked .finalRounds 2 0 _ _ _ _ wKey_74 (Or.inl (by decide))]
  rw [wLog_74, wFindSlot_ne .masked .copy 2 6 _ _ _ _ wKey_73 (Or.inl (by decide))]
  rw [wLog_73, wFindSlot_ne .masked .finalBatch 2 0 _ _ _ _ wKey_72 (Or.inl (by decide))]
  rw [wLog_72, wFindSlot_ne .masked .copy 2 6 _ _ _ _ wKey_71 (Or.inl (by decide))]
  rw [wLog_71, wFindSlot_ne .masked .residual 2 0 _ _ _ _ wKey_70 (Or.inl (by decide))]
  rw [wLog_70, wFindSlot_ne .masked .copy 2 6 _ _ _ _ wKey_69 (Or.inl (by decide))]
  rw [wLog_69, wFindSlot_ne .masked .copy 2 6 _ _ _ _ wKey_68 (Or.inl (by decide))]
  rw [wLog_68, wFindSlot_ne .masked .copy 2 6 _ _ _ _ wKey_67 (Or.inl (by decide))]
  rw [wLog_67, wFindSlot_ne .masked .queries 2 0 _ _ _ _ wKey_66 (Or.inl (by decide))]
  rw [wLog_66, wFindSlot_ne .masked .copy 2 6 _ _ _ _ wKey_65 (Or.inl (by decide))]
  rw [wLog_65, wFindSlot_ne .masked .fold₁ 2 0 _ _ _ _ wKey_64 (Or.inl (by decide))]
  rw [wLog_64, wFindSlot_ne .masked .copy 2 6 _ _ _ _ wKey_63 (Or.inl (by decide))]
  rw [wLog_63, wFindSlot_ne .masked .fold₀ 2 0 _ _ _ _ wKey_62 (Or.inl (by decide))]
  rw [wLog_62, wFindSlot_ne .masked .copy 2 6 _ _ _ _ wKey_61 (Or.inl (by decide))]
  rw [wLog_61, wFindSlot_ne .masked .kappa 2 0 _ _ _ _ wKey_60 (Or.inl (by decide))]
  rw [wLog_60, wFindSlot_ne .masked .copy 2 6 _ _ _ _ wKey_59 (Or.inl (by decide))]
  rw [wLog_59, wFindSlot_ne .masked .affineBatch 2 0 _ _ _ _ wKey_58 (Or.inl (by decide))]
  rw [wLog_58, wFindSlot_ne .masked .copy 2 5 _ _ _ _ wKey_57 (Or.inl (by decide))]
  rw [wLog_57, wFindSlot_ne .masked .copy 2 6 _ _ _ _ wKey_56 (Or.inl (by decide))]
  rw [wLog_56, wFindSlot_ne .masked .ood 2 0 _ _ _ _ wKey_55 (Or.inl (by decide))]
  rw [wLog_55, wFindSlot_ne .masked .copy 2 6 _ _ _ _ wKey_54 (Or.inl (by decide))]
  rw [wLog_54, wFindSlot_ne .masked .masked 2 9 _ _ _ _ wKey_53 (Or.inr (by decide))]
  rw [wLog_53, wFindSlot_ne .masked .copy 2 6 _ _ _ _ wKey_52 (Or.inl (by decide))]
  rw [wLog_52, wFindSlot_ne .masked .masked 2 8 _ _ _ _ wKey_51 (Or.inr (by decide))]
  rw [wLog_51, wFindSlot_ne .masked .copy 2 6 _ _ _ _ wKey_50 (Or.inl (by decide))]
  rw [wLog_50, wFindSlot_ne .masked .masked 2 7 _ _ _ _ wKey_49 (Or.inr (by decide))]
  rw [wLog_49, wFindSlot_ne .masked .copy 2 6 _ _ _ _ wKey_48 (Or.inl (by decide))]
  rw [wLog_48, wFindSlot_ne .masked .masked 2 6 _ _ _ _ wKey_47 (Or.inr (by decide))]
  rw [wLog_47, wFindSlot_ne .masked .copy 2 6 _ _ _ _ wKey_46 (Or.inl (by decide))]
  rw [wLog_46, wFindSlot_ne .masked .masked 2 5 _ _ _ _ wKey_45 (Or.inr (by decide))]
  rw [wLog_45, wFindSlot_ne .masked .copy 2 6 _ _ _ _ wKey_44 (Or.inl (by decide))]
  rw [wLog_44, wFindSlot_ne .masked .masked 2 4 _ _ _ _ wKey_43 (Or.inr (by decide))]
  rw [wLog_43, wFindSlot_ne .masked .copy 2 6 _ _ _ _ wKey_42 (Or.inl (by decide))]
  rw [wLog_42, wFindSlot_ne .masked .masked 2 3 _ _ _ _ wKey_41 (Or.inr (by decide))]
  rw [wLog_41, wFindSlot_ne .masked .copy 2 6 _ _ _ _ wKey_40 (Or.inl (by decide))]
  rw [wLog_40, wFindSlot_eq .masked 2 _ _ _ _ wKey_39]
theorem wFindSlot_masked_3 :
    findSlot tr .masked 3 wLog = some ⟨⟨251, by decide⟩, (transDig ⟨250, by decide⟩), 0, wLog_41⟩ := by
  change findSlot tr .masked 3 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .masked .copy 3 6 _ _ _ _ wKey_85 (Or.inl (by decide))]
  rw [wLog_85, wFindSlot_ne .masked .finalRounds 3 5 _ _ _ _ wKey_84 (Or.inl (by decide))]
  rw [wLog_84, wFindSlot_ne .masked .copy 3 6 _ _ _ _ wKey_83 (Or.inl (by decide))]
  rw [wLog_83, wFindSlot_ne .masked .finalRounds 3 4 _ _ _ _ wKey_82 (Or.inl (by decide))]
  rw [wLog_82, wFindSlot_ne .masked .copy 3 6 _ _ _ _ wKey_81 (Or.inl (by decide))]
  rw [wLog_81, wFindSlot_ne .masked .finalRounds 3 3 _ _ _ _ wKey_80 (Or.inl (by decide))]
  rw [wLog_80, wFindSlot_ne .masked .copy 3 6 _ _ _ _ wKey_79 (Or.inl (by decide))]
  rw [wLog_79, wFindSlot_ne .masked .finalRounds 3 2 _ _ _ _ wKey_78 (Or.inl (by decide))]
  rw [wLog_78, wFindSlot_ne .masked .copy 3 6 _ _ _ _ wKey_77 (Or.inl (by decide))]
  rw [wLog_77, wFindSlot_ne .masked .finalRounds 3 1 _ _ _ _ wKey_76 (Or.inl (by decide))]
  rw [wLog_76, wFindSlot_ne .masked .copy 3 6 _ _ _ _ wKey_75 (Or.inl (by decide))]
  rw [wLog_75, wFindSlot_ne .masked .finalRounds 3 0 _ _ _ _ wKey_74 (Or.inl (by decide))]
  rw [wLog_74, wFindSlot_ne .masked .copy 3 6 _ _ _ _ wKey_73 (Or.inl (by decide))]
  rw [wLog_73, wFindSlot_ne .masked .finalBatch 3 0 _ _ _ _ wKey_72 (Or.inl (by decide))]
  rw [wLog_72, wFindSlot_ne .masked .copy 3 6 _ _ _ _ wKey_71 (Or.inl (by decide))]
  rw [wLog_71, wFindSlot_ne .masked .residual 3 0 _ _ _ _ wKey_70 (Or.inl (by decide))]
  rw [wLog_70, wFindSlot_ne .masked .copy 3 6 _ _ _ _ wKey_69 (Or.inl (by decide))]
  rw [wLog_69, wFindSlot_ne .masked .copy 3 6 _ _ _ _ wKey_68 (Or.inl (by decide))]
  rw [wLog_68, wFindSlot_ne .masked .copy 3 6 _ _ _ _ wKey_67 (Or.inl (by decide))]
  rw [wLog_67, wFindSlot_ne .masked .queries 3 0 _ _ _ _ wKey_66 (Or.inl (by decide))]
  rw [wLog_66, wFindSlot_ne .masked .copy 3 6 _ _ _ _ wKey_65 (Or.inl (by decide))]
  rw [wLog_65, wFindSlot_ne .masked .fold₁ 3 0 _ _ _ _ wKey_64 (Or.inl (by decide))]
  rw [wLog_64, wFindSlot_ne .masked .copy 3 6 _ _ _ _ wKey_63 (Or.inl (by decide))]
  rw [wLog_63, wFindSlot_ne .masked .fold₀ 3 0 _ _ _ _ wKey_62 (Or.inl (by decide))]
  rw [wLog_62, wFindSlot_ne .masked .copy 3 6 _ _ _ _ wKey_61 (Or.inl (by decide))]
  rw [wLog_61, wFindSlot_ne .masked .kappa 3 0 _ _ _ _ wKey_60 (Or.inl (by decide))]
  rw [wLog_60, wFindSlot_ne .masked .copy 3 6 _ _ _ _ wKey_59 (Or.inl (by decide))]
  rw [wLog_59, wFindSlot_ne .masked .affineBatch 3 0 _ _ _ _ wKey_58 (Or.inl (by decide))]
  rw [wLog_58, wFindSlot_ne .masked .copy 3 5 _ _ _ _ wKey_57 (Or.inl (by decide))]
  rw [wLog_57, wFindSlot_ne .masked .copy 3 6 _ _ _ _ wKey_56 (Or.inl (by decide))]
  rw [wLog_56, wFindSlot_ne .masked .ood 3 0 _ _ _ _ wKey_55 (Or.inl (by decide))]
  rw [wLog_55, wFindSlot_ne .masked .copy 3 6 _ _ _ _ wKey_54 (Or.inl (by decide))]
  rw [wLog_54, wFindSlot_ne .masked .masked 3 9 _ _ _ _ wKey_53 (Or.inr (by decide))]
  rw [wLog_53, wFindSlot_ne .masked .copy 3 6 _ _ _ _ wKey_52 (Or.inl (by decide))]
  rw [wLog_52, wFindSlot_ne .masked .masked 3 8 _ _ _ _ wKey_51 (Or.inr (by decide))]
  rw [wLog_51, wFindSlot_ne .masked .copy 3 6 _ _ _ _ wKey_50 (Or.inl (by decide))]
  rw [wLog_50, wFindSlot_ne .masked .masked 3 7 _ _ _ _ wKey_49 (Or.inr (by decide))]
  rw [wLog_49, wFindSlot_ne .masked .copy 3 6 _ _ _ _ wKey_48 (Or.inl (by decide))]
  rw [wLog_48, wFindSlot_ne .masked .masked 3 6 _ _ _ _ wKey_47 (Or.inr (by decide))]
  rw [wLog_47, wFindSlot_ne .masked .copy 3 6 _ _ _ _ wKey_46 (Or.inl (by decide))]
  rw [wLog_46, wFindSlot_ne .masked .masked 3 5 _ _ _ _ wKey_45 (Or.inr (by decide))]
  rw [wLog_45, wFindSlot_ne .masked .copy 3 6 _ _ _ _ wKey_44 (Or.inl (by decide))]
  rw [wLog_44, wFindSlot_ne .masked .masked 3 4 _ _ _ _ wKey_43 (Or.inr (by decide))]
  rw [wLog_43, wFindSlot_ne .masked .copy 3 6 _ _ _ _ wKey_42 (Or.inl (by decide))]
  rw [wLog_42, wFindSlot_eq .masked 3 _ _ _ _ wKey_41]
theorem wFindSlot_masked_4 :
    findSlot tr .masked 4 wLog = some ⟨⟨254, by decide⟩, (transDig ⟨253, by decide⟩), 0, wLog_43⟩ := by
  change findSlot tr .masked 4 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .masked .copy 4 6 _ _ _ _ wKey_85 (Or.inl (by decide))]
  rw [wLog_85, wFindSlot_ne .masked .finalRounds 4 5 _ _ _ _ wKey_84 (Or.inl (by decide))]
  rw [wLog_84, wFindSlot_ne .masked .copy 4 6 _ _ _ _ wKey_83 (Or.inl (by decide))]
  rw [wLog_83, wFindSlot_ne .masked .finalRounds 4 4 _ _ _ _ wKey_82 (Or.inl (by decide))]
  rw [wLog_82, wFindSlot_ne .masked .copy 4 6 _ _ _ _ wKey_81 (Or.inl (by decide))]
  rw [wLog_81, wFindSlot_ne .masked .finalRounds 4 3 _ _ _ _ wKey_80 (Or.inl (by decide))]
  rw [wLog_80, wFindSlot_ne .masked .copy 4 6 _ _ _ _ wKey_79 (Or.inl (by decide))]
  rw [wLog_79, wFindSlot_ne .masked .finalRounds 4 2 _ _ _ _ wKey_78 (Or.inl (by decide))]
  rw [wLog_78, wFindSlot_ne .masked .copy 4 6 _ _ _ _ wKey_77 (Or.inl (by decide))]
  rw [wLog_77, wFindSlot_ne .masked .finalRounds 4 1 _ _ _ _ wKey_76 (Or.inl (by decide))]
  rw [wLog_76, wFindSlot_ne .masked .copy 4 6 _ _ _ _ wKey_75 (Or.inl (by decide))]
  rw [wLog_75, wFindSlot_ne .masked .finalRounds 4 0 _ _ _ _ wKey_74 (Or.inl (by decide))]
  rw [wLog_74, wFindSlot_ne .masked .copy 4 6 _ _ _ _ wKey_73 (Or.inl (by decide))]
  rw [wLog_73, wFindSlot_ne .masked .finalBatch 4 0 _ _ _ _ wKey_72 (Or.inl (by decide))]
  rw [wLog_72, wFindSlot_ne .masked .copy 4 6 _ _ _ _ wKey_71 (Or.inl (by decide))]
  rw [wLog_71, wFindSlot_ne .masked .residual 4 0 _ _ _ _ wKey_70 (Or.inl (by decide))]
  rw [wLog_70, wFindSlot_ne .masked .copy 4 6 _ _ _ _ wKey_69 (Or.inl (by decide))]
  rw [wLog_69, wFindSlot_ne .masked .copy 4 6 _ _ _ _ wKey_68 (Or.inl (by decide))]
  rw [wLog_68, wFindSlot_ne .masked .copy 4 6 _ _ _ _ wKey_67 (Or.inl (by decide))]
  rw [wLog_67, wFindSlot_ne .masked .queries 4 0 _ _ _ _ wKey_66 (Or.inl (by decide))]
  rw [wLog_66, wFindSlot_ne .masked .copy 4 6 _ _ _ _ wKey_65 (Or.inl (by decide))]
  rw [wLog_65, wFindSlot_ne .masked .fold₁ 4 0 _ _ _ _ wKey_64 (Or.inl (by decide))]
  rw [wLog_64, wFindSlot_ne .masked .copy 4 6 _ _ _ _ wKey_63 (Or.inl (by decide))]
  rw [wLog_63, wFindSlot_ne .masked .fold₀ 4 0 _ _ _ _ wKey_62 (Or.inl (by decide))]
  rw [wLog_62, wFindSlot_ne .masked .copy 4 6 _ _ _ _ wKey_61 (Or.inl (by decide))]
  rw [wLog_61, wFindSlot_ne .masked .kappa 4 0 _ _ _ _ wKey_60 (Or.inl (by decide))]
  rw [wLog_60, wFindSlot_ne .masked .copy 4 6 _ _ _ _ wKey_59 (Or.inl (by decide))]
  rw [wLog_59, wFindSlot_ne .masked .affineBatch 4 0 _ _ _ _ wKey_58 (Or.inl (by decide))]
  rw [wLog_58, wFindSlot_ne .masked .copy 4 5 _ _ _ _ wKey_57 (Or.inl (by decide))]
  rw [wLog_57, wFindSlot_ne .masked .copy 4 6 _ _ _ _ wKey_56 (Or.inl (by decide))]
  rw [wLog_56, wFindSlot_ne .masked .ood 4 0 _ _ _ _ wKey_55 (Or.inl (by decide))]
  rw [wLog_55, wFindSlot_ne .masked .copy 4 6 _ _ _ _ wKey_54 (Or.inl (by decide))]
  rw [wLog_54, wFindSlot_ne .masked .masked 4 9 _ _ _ _ wKey_53 (Or.inr (by decide))]
  rw [wLog_53, wFindSlot_ne .masked .copy 4 6 _ _ _ _ wKey_52 (Or.inl (by decide))]
  rw [wLog_52, wFindSlot_ne .masked .masked 4 8 _ _ _ _ wKey_51 (Or.inr (by decide))]
  rw [wLog_51, wFindSlot_ne .masked .copy 4 6 _ _ _ _ wKey_50 (Or.inl (by decide))]
  rw [wLog_50, wFindSlot_ne .masked .masked 4 7 _ _ _ _ wKey_49 (Or.inr (by decide))]
  rw [wLog_49, wFindSlot_ne .masked .copy 4 6 _ _ _ _ wKey_48 (Or.inl (by decide))]
  rw [wLog_48, wFindSlot_ne .masked .masked 4 6 _ _ _ _ wKey_47 (Or.inr (by decide))]
  rw [wLog_47, wFindSlot_ne .masked .copy 4 6 _ _ _ _ wKey_46 (Or.inl (by decide))]
  rw [wLog_46, wFindSlot_ne .masked .masked 4 5 _ _ _ _ wKey_45 (Or.inr (by decide))]
  rw [wLog_45, wFindSlot_ne .masked .copy 4 6 _ _ _ _ wKey_44 (Or.inl (by decide))]
  rw [wLog_44, wFindSlot_eq .masked 4 _ _ _ _ wKey_43]
theorem wFindSlot_masked_5 :
    findSlot tr .masked 5 wLog = some ⟨⟨257, by decide⟩, (transDig ⟨256, by decide⟩), 0, wLog_45⟩ := by
  change findSlot tr .masked 5 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .masked .copy 5 6 _ _ _ _ wKey_85 (Or.inl (by decide))]
  rw [wLog_85, wFindSlot_ne .masked .finalRounds 5 5 _ _ _ _ wKey_84 (Or.inl (by decide))]
  rw [wLog_84, wFindSlot_ne .masked .copy 5 6 _ _ _ _ wKey_83 (Or.inl (by decide))]
  rw [wLog_83, wFindSlot_ne .masked .finalRounds 5 4 _ _ _ _ wKey_82 (Or.inl (by decide))]
  rw [wLog_82, wFindSlot_ne .masked .copy 5 6 _ _ _ _ wKey_81 (Or.inl (by decide))]
  rw [wLog_81, wFindSlot_ne .masked .finalRounds 5 3 _ _ _ _ wKey_80 (Or.inl (by decide))]
  rw [wLog_80, wFindSlot_ne .masked .copy 5 6 _ _ _ _ wKey_79 (Or.inl (by decide))]
  rw [wLog_79, wFindSlot_ne .masked .finalRounds 5 2 _ _ _ _ wKey_78 (Or.inl (by decide))]
  rw [wLog_78, wFindSlot_ne .masked .copy 5 6 _ _ _ _ wKey_77 (Or.inl (by decide))]
  rw [wLog_77, wFindSlot_ne .masked .finalRounds 5 1 _ _ _ _ wKey_76 (Or.inl (by decide))]
  rw [wLog_76, wFindSlot_ne .masked .copy 5 6 _ _ _ _ wKey_75 (Or.inl (by decide))]
  rw [wLog_75, wFindSlot_ne .masked .finalRounds 5 0 _ _ _ _ wKey_74 (Or.inl (by decide))]
  rw [wLog_74, wFindSlot_ne .masked .copy 5 6 _ _ _ _ wKey_73 (Or.inl (by decide))]
  rw [wLog_73, wFindSlot_ne .masked .finalBatch 5 0 _ _ _ _ wKey_72 (Or.inl (by decide))]
  rw [wLog_72, wFindSlot_ne .masked .copy 5 6 _ _ _ _ wKey_71 (Or.inl (by decide))]
  rw [wLog_71, wFindSlot_ne .masked .residual 5 0 _ _ _ _ wKey_70 (Or.inl (by decide))]
  rw [wLog_70, wFindSlot_ne .masked .copy 5 6 _ _ _ _ wKey_69 (Or.inl (by decide))]
  rw [wLog_69, wFindSlot_ne .masked .copy 5 6 _ _ _ _ wKey_68 (Or.inl (by decide))]
  rw [wLog_68, wFindSlot_ne .masked .copy 5 6 _ _ _ _ wKey_67 (Or.inl (by decide))]
  rw [wLog_67, wFindSlot_ne .masked .queries 5 0 _ _ _ _ wKey_66 (Or.inl (by decide))]
  rw [wLog_66, wFindSlot_ne .masked .copy 5 6 _ _ _ _ wKey_65 (Or.inl (by decide))]
  rw [wLog_65, wFindSlot_ne .masked .fold₁ 5 0 _ _ _ _ wKey_64 (Or.inl (by decide))]
  rw [wLog_64, wFindSlot_ne .masked .copy 5 6 _ _ _ _ wKey_63 (Or.inl (by decide))]
  rw [wLog_63, wFindSlot_ne .masked .fold₀ 5 0 _ _ _ _ wKey_62 (Or.inl (by decide))]
  rw [wLog_62, wFindSlot_ne .masked .copy 5 6 _ _ _ _ wKey_61 (Or.inl (by decide))]
  rw [wLog_61, wFindSlot_ne .masked .kappa 5 0 _ _ _ _ wKey_60 (Or.inl (by decide))]
  rw [wLog_60, wFindSlot_ne .masked .copy 5 6 _ _ _ _ wKey_59 (Or.inl (by decide))]
  rw [wLog_59, wFindSlot_ne .masked .affineBatch 5 0 _ _ _ _ wKey_58 (Or.inl (by decide))]
  rw [wLog_58, wFindSlot_ne .masked .copy 5 5 _ _ _ _ wKey_57 (Or.inl (by decide))]
  rw [wLog_57, wFindSlot_ne .masked .copy 5 6 _ _ _ _ wKey_56 (Or.inl (by decide))]
  rw [wLog_56, wFindSlot_ne .masked .ood 5 0 _ _ _ _ wKey_55 (Or.inl (by decide))]
  rw [wLog_55, wFindSlot_ne .masked .copy 5 6 _ _ _ _ wKey_54 (Or.inl (by decide))]
  rw [wLog_54, wFindSlot_ne .masked .masked 5 9 _ _ _ _ wKey_53 (Or.inr (by decide))]
  rw [wLog_53, wFindSlot_ne .masked .copy 5 6 _ _ _ _ wKey_52 (Or.inl (by decide))]
  rw [wLog_52, wFindSlot_ne .masked .masked 5 8 _ _ _ _ wKey_51 (Or.inr (by decide))]
  rw [wLog_51, wFindSlot_ne .masked .copy 5 6 _ _ _ _ wKey_50 (Or.inl (by decide))]
  rw [wLog_50, wFindSlot_ne .masked .masked 5 7 _ _ _ _ wKey_49 (Or.inr (by decide))]
  rw [wLog_49, wFindSlot_ne .masked .copy 5 6 _ _ _ _ wKey_48 (Or.inl (by decide))]
  rw [wLog_48, wFindSlot_ne .masked .masked 5 6 _ _ _ _ wKey_47 (Or.inr (by decide))]
  rw [wLog_47, wFindSlot_ne .masked .copy 5 6 _ _ _ _ wKey_46 (Or.inl (by decide))]
  rw [wLog_46, wFindSlot_eq .masked 5 _ _ _ _ wKey_45]
theorem wFindSlot_masked_6 :
    findSlot tr .masked 6 wLog = some ⟨⟨260, by decide⟩, (transDig ⟨259, by decide⟩), 0, wLog_47⟩ := by
  change findSlot tr .masked 6 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .masked .copy 6 6 _ _ _ _ wKey_85 (Or.inl (by decide))]
  rw [wLog_85, wFindSlot_ne .masked .finalRounds 6 5 _ _ _ _ wKey_84 (Or.inl (by decide))]
  rw [wLog_84, wFindSlot_ne .masked .copy 6 6 _ _ _ _ wKey_83 (Or.inl (by decide))]
  rw [wLog_83, wFindSlot_ne .masked .finalRounds 6 4 _ _ _ _ wKey_82 (Or.inl (by decide))]
  rw [wLog_82, wFindSlot_ne .masked .copy 6 6 _ _ _ _ wKey_81 (Or.inl (by decide))]
  rw [wLog_81, wFindSlot_ne .masked .finalRounds 6 3 _ _ _ _ wKey_80 (Or.inl (by decide))]
  rw [wLog_80, wFindSlot_ne .masked .copy 6 6 _ _ _ _ wKey_79 (Or.inl (by decide))]
  rw [wLog_79, wFindSlot_ne .masked .finalRounds 6 2 _ _ _ _ wKey_78 (Or.inl (by decide))]
  rw [wLog_78, wFindSlot_ne .masked .copy 6 6 _ _ _ _ wKey_77 (Or.inl (by decide))]
  rw [wLog_77, wFindSlot_ne .masked .finalRounds 6 1 _ _ _ _ wKey_76 (Or.inl (by decide))]
  rw [wLog_76, wFindSlot_ne .masked .copy 6 6 _ _ _ _ wKey_75 (Or.inl (by decide))]
  rw [wLog_75, wFindSlot_ne .masked .finalRounds 6 0 _ _ _ _ wKey_74 (Or.inl (by decide))]
  rw [wLog_74, wFindSlot_ne .masked .copy 6 6 _ _ _ _ wKey_73 (Or.inl (by decide))]
  rw [wLog_73, wFindSlot_ne .masked .finalBatch 6 0 _ _ _ _ wKey_72 (Or.inl (by decide))]
  rw [wLog_72, wFindSlot_ne .masked .copy 6 6 _ _ _ _ wKey_71 (Or.inl (by decide))]
  rw [wLog_71, wFindSlot_ne .masked .residual 6 0 _ _ _ _ wKey_70 (Or.inl (by decide))]
  rw [wLog_70, wFindSlot_ne .masked .copy 6 6 _ _ _ _ wKey_69 (Or.inl (by decide))]
  rw [wLog_69, wFindSlot_ne .masked .copy 6 6 _ _ _ _ wKey_68 (Or.inl (by decide))]
  rw [wLog_68, wFindSlot_ne .masked .copy 6 6 _ _ _ _ wKey_67 (Or.inl (by decide))]
  rw [wLog_67, wFindSlot_ne .masked .queries 6 0 _ _ _ _ wKey_66 (Or.inl (by decide))]
  rw [wLog_66, wFindSlot_ne .masked .copy 6 6 _ _ _ _ wKey_65 (Or.inl (by decide))]
  rw [wLog_65, wFindSlot_ne .masked .fold₁ 6 0 _ _ _ _ wKey_64 (Or.inl (by decide))]
  rw [wLog_64, wFindSlot_ne .masked .copy 6 6 _ _ _ _ wKey_63 (Or.inl (by decide))]
  rw [wLog_63, wFindSlot_ne .masked .fold₀ 6 0 _ _ _ _ wKey_62 (Or.inl (by decide))]
  rw [wLog_62, wFindSlot_ne .masked .copy 6 6 _ _ _ _ wKey_61 (Or.inl (by decide))]
  rw [wLog_61, wFindSlot_ne .masked .kappa 6 0 _ _ _ _ wKey_60 (Or.inl (by decide))]
  rw [wLog_60, wFindSlot_ne .masked .copy 6 6 _ _ _ _ wKey_59 (Or.inl (by decide))]
  rw [wLog_59, wFindSlot_ne .masked .affineBatch 6 0 _ _ _ _ wKey_58 (Or.inl (by decide))]
  rw [wLog_58, wFindSlot_ne .masked .copy 6 5 _ _ _ _ wKey_57 (Or.inl (by decide))]
  rw [wLog_57, wFindSlot_ne .masked .copy 6 6 _ _ _ _ wKey_56 (Or.inl (by decide))]
  rw [wLog_56, wFindSlot_ne .masked .ood 6 0 _ _ _ _ wKey_55 (Or.inl (by decide))]
  rw [wLog_55, wFindSlot_ne .masked .copy 6 6 _ _ _ _ wKey_54 (Or.inl (by decide))]
  rw [wLog_54, wFindSlot_ne .masked .masked 6 9 _ _ _ _ wKey_53 (Or.inr (by decide))]
  rw [wLog_53, wFindSlot_ne .masked .copy 6 6 _ _ _ _ wKey_52 (Or.inl (by decide))]
  rw [wLog_52, wFindSlot_ne .masked .masked 6 8 _ _ _ _ wKey_51 (Or.inr (by decide))]
  rw [wLog_51, wFindSlot_ne .masked .copy 6 6 _ _ _ _ wKey_50 (Or.inl (by decide))]
  rw [wLog_50, wFindSlot_ne .masked .masked 6 7 _ _ _ _ wKey_49 (Or.inr (by decide))]
  rw [wLog_49, wFindSlot_ne .masked .copy 6 6 _ _ _ _ wKey_48 (Or.inl (by decide))]
  rw [wLog_48, wFindSlot_eq .masked 6 _ _ _ _ wKey_47]
theorem wFindSlot_masked_7 :
    findSlot tr .masked 7 wLog = some ⟨⟨263, by decide⟩, (transDig ⟨262, by decide⟩), 0, wLog_49⟩ := by
  change findSlot tr .masked 7 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .masked .copy 7 6 _ _ _ _ wKey_85 (Or.inl (by decide))]
  rw [wLog_85, wFindSlot_ne .masked .finalRounds 7 5 _ _ _ _ wKey_84 (Or.inl (by decide))]
  rw [wLog_84, wFindSlot_ne .masked .copy 7 6 _ _ _ _ wKey_83 (Or.inl (by decide))]
  rw [wLog_83, wFindSlot_ne .masked .finalRounds 7 4 _ _ _ _ wKey_82 (Or.inl (by decide))]
  rw [wLog_82, wFindSlot_ne .masked .copy 7 6 _ _ _ _ wKey_81 (Or.inl (by decide))]
  rw [wLog_81, wFindSlot_ne .masked .finalRounds 7 3 _ _ _ _ wKey_80 (Or.inl (by decide))]
  rw [wLog_80, wFindSlot_ne .masked .copy 7 6 _ _ _ _ wKey_79 (Or.inl (by decide))]
  rw [wLog_79, wFindSlot_ne .masked .finalRounds 7 2 _ _ _ _ wKey_78 (Or.inl (by decide))]
  rw [wLog_78, wFindSlot_ne .masked .copy 7 6 _ _ _ _ wKey_77 (Or.inl (by decide))]
  rw [wLog_77, wFindSlot_ne .masked .finalRounds 7 1 _ _ _ _ wKey_76 (Or.inl (by decide))]
  rw [wLog_76, wFindSlot_ne .masked .copy 7 6 _ _ _ _ wKey_75 (Or.inl (by decide))]
  rw [wLog_75, wFindSlot_ne .masked .finalRounds 7 0 _ _ _ _ wKey_74 (Or.inl (by decide))]
  rw [wLog_74, wFindSlot_ne .masked .copy 7 6 _ _ _ _ wKey_73 (Or.inl (by decide))]
  rw [wLog_73, wFindSlot_ne .masked .finalBatch 7 0 _ _ _ _ wKey_72 (Or.inl (by decide))]
  rw [wLog_72, wFindSlot_ne .masked .copy 7 6 _ _ _ _ wKey_71 (Or.inl (by decide))]
  rw [wLog_71, wFindSlot_ne .masked .residual 7 0 _ _ _ _ wKey_70 (Or.inl (by decide))]
  rw [wLog_70, wFindSlot_ne .masked .copy 7 6 _ _ _ _ wKey_69 (Or.inl (by decide))]
  rw [wLog_69, wFindSlot_ne .masked .copy 7 6 _ _ _ _ wKey_68 (Or.inl (by decide))]
  rw [wLog_68, wFindSlot_ne .masked .copy 7 6 _ _ _ _ wKey_67 (Or.inl (by decide))]
  rw [wLog_67, wFindSlot_ne .masked .queries 7 0 _ _ _ _ wKey_66 (Or.inl (by decide))]
  rw [wLog_66, wFindSlot_ne .masked .copy 7 6 _ _ _ _ wKey_65 (Or.inl (by decide))]
  rw [wLog_65, wFindSlot_ne .masked .fold₁ 7 0 _ _ _ _ wKey_64 (Or.inl (by decide))]
  rw [wLog_64, wFindSlot_ne .masked .copy 7 6 _ _ _ _ wKey_63 (Or.inl (by decide))]
  rw [wLog_63, wFindSlot_ne .masked .fold₀ 7 0 _ _ _ _ wKey_62 (Or.inl (by decide))]
  rw [wLog_62, wFindSlot_ne .masked .copy 7 6 _ _ _ _ wKey_61 (Or.inl (by decide))]
  rw [wLog_61, wFindSlot_ne .masked .kappa 7 0 _ _ _ _ wKey_60 (Or.inl (by decide))]
  rw [wLog_60, wFindSlot_ne .masked .copy 7 6 _ _ _ _ wKey_59 (Or.inl (by decide))]
  rw [wLog_59, wFindSlot_ne .masked .affineBatch 7 0 _ _ _ _ wKey_58 (Or.inl (by decide))]
  rw [wLog_58, wFindSlot_ne .masked .copy 7 5 _ _ _ _ wKey_57 (Or.inl (by decide))]
  rw [wLog_57, wFindSlot_ne .masked .copy 7 6 _ _ _ _ wKey_56 (Or.inl (by decide))]
  rw [wLog_56, wFindSlot_ne .masked .ood 7 0 _ _ _ _ wKey_55 (Or.inl (by decide))]
  rw [wLog_55, wFindSlot_ne .masked .copy 7 6 _ _ _ _ wKey_54 (Or.inl (by decide))]
  rw [wLog_54, wFindSlot_ne .masked .masked 7 9 _ _ _ _ wKey_53 (Or.inr (by decide))]
  rw [wLog_53, wFindSlot_ne .masked .copy 7 6 _ _ _ _ wKey_52 (Or.inl (by decide))]
  rw [wLog_52, wFindSlot_ne .masked .masked 7 8 _ _ _ _ wKey_51 (Or.inr (by decide))]
  rw [wLog_51, wFindSlot_ne .masked .copy 7 6 _ _ _ _ wKey_50 (Or.inl (by decide))]
  rw [wLog_50, wFindSlot_eq .masked 7 _ _ _ _ wKey_49]
theorem wFindSlot_masked_8 :
    findSlot tr .masked 8 wLog = some ⟨⟨266, by decide⟩, (transDig ⟨265, by decide⟩), 0, wLog_51⟩ := by
  change findSlot tr .masked 8 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .masked .copy 8 6 _ _ _ _ wKey_85 (Or.inl (by decide))]
  rw [wLog_85, wFindSlot_ne .masked .finalRounds 8 5 _ _ _ _ wKey_84 (Or.inl (by decide))]
  rw [wLog_84, wFindSlot_ne .masked .copy 8 6 _ _ _ _ wKey_83 (Or.inl (by decide))]
  rw [wLog_83, wFindSlot_ne .masked .finalRounds 8 4 _ _ _ _ wKey_82 (Or.inl (by decide))]
  rw [wLog_82, wFindSlot_ne .masked .copy 8 6 _ _ _ _ wKey_81 (Or.inl (by decide))]
  rw [wLog_81, wFindSlot_ne .masked .finalRounds 8 3 _ _ _ _ wKey_80 (Or.inl (by decide))]
  rw [wLog_80, wFindSlot_ne .masked .copy 8 6 _ _ _ _ wKey_79 (Or.inl (by decide))]
  rw [wLog_79, wFindSlot_ne .masked .finalRounds 8 2 _ _ _ _ wKey_78 (Or.inl (by decide))]
  rw [wLog_78, wFindSlot_ne .masked .copy 8 6 _ _ _ _ wKey_77 (Or.inl (by decide))]
  rw [wLog_77, wFindSlot_ne .masked .finalRounds 8 1 _ _ _ _ wKey_76 (Or.inl (by decide))]
  rw [wLog_76, wFindSlot_ne .masked .copy 8 6 _ _ _ _ wKey_75 (Or.inl (by decide))]
  rw [wLog_75, wFindSlot_ne .masked .finalRounds 8 0 _ _ _ _ wKey_74 (Or.inl (by decide))]
  rw [wLog_74, wFindSlot_ne .masked .copy 8 6 _ _ _ _ wKey_73 (Or.inl (by decide))]
  rw [wLog_73, wFindSlot_ne .masked .finalBatch 8 0 _ _ _ _ wKey_72 (Or.inl (by decide))]
  rw [wLog_72, wFindSlot_ne .masked .copy 8 6 _ _ _ _ wKey_71 (Or.inl (by decide))]
  rw [wLog_71, wFindSlot_ne .masked .residual 8 0 _ _ _ _ wKey_70 (Or.inl (by decide))]
  rw [wLog_70, wFindSlot_ne .masked .copy 8 6 _ _ _ _ wKey_69 (Or.inl (by decide))]
  rw [wLog_69, wFindSlot_ne .masked .copy 8 6 _ _ _ _ wKey_68 (Or.inl (by decide))]
  rw [wLog_68, wFindSlot_ne .masked .copy 8 6 _ _ _ _ wKey_67 (Or.inl (by decide))]
  rw [wLog_67, wFindSlot_ne .masked .queries 8 0 _ _ _ _ wKey_66 (Or.inl (by decide))]
  rw [wLog_66, wFindSlot_ne .masked .copy 8 6 _ _ _ _ wKey_65 (Or.inl (by decide))]
  rw [wLog_65, wFindSlot_ne .masked .fold₁ 8 0 _ _ _ _ wKey_64 (Or.inl (by decide))]
  rw [wLog_64, wFindSlot_ne .masked .copy 8 6 _ _ _ _ wKey_63 (Or.inl (by decide))]
  rw [wLog_63, wFindSlot_ne .masked .fold₀ 8 0 _ _ _ _ wKey_62 (Or.inl (by decide))]
  rw [wLog_62, wFindSlot_ne .masked .copy 8 6 _ _ _ _ wKey_61 (Or.inl (by decide))]
  rw [wLog_61, wFindSlot_ne .masked .kappa 8 0 _ _ _ _ wKey_60 (Or.inl (by decide))]
  rw [wLog_60, wFindSlot_ne .masked .copy 8 6 _ _ _ _ wKey_59 (Or.inl (by decide))]
  rw [wLog_59, wFindSlot_ne .masked .affineBatch 8 0 _ _ _ _ wKey_58 (Or.inl (by decide))]
  rw [wLog_58, wFindSlot_ne .masked .copy 8 5 _ _ _ _ wKey_57 (Or.inl (by decide))]
  rw [wLog_57, wFindSlot_ne .masked .copy 8 6 _ _ _ _ wKey_56 (Or.inl (by decide))]
  rw [wLog_56, wFindSlot_ne .masked .ood 8 0 _ _ _ _ wKey_55 (Or.inl (by decide))]
  rw [wLog_55, wFindSlot_ne .masked .copy 8 6 _ _ _ _ wKey_54 (Or.inl (by decide))]
  rw [wLog_54, wFindSlot_ne .masked .masked 8 9 _ _ _ _ wKey_53 (Or.inr (by decide))]
  rw [wLog_53, wFindSlot_ne .masked .copy 8 6 _ _ _ _ wKey_52 (Or.inl (by decide))]
  rw [wLog_52, wFindSlot_eq .masked 8 _ _ _ _ wKey_51]
theorem wFindSlot_masked_9 :
    findSlot tr .masked 9 wLog = some ⟨⟨269, by decide⟩, (transDig ⟨268, by decide⟩), 0, wLog_53⟩ := by
  change findSlot tr .masked 9 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .masked .copy 9 6 _ _ _ _ wKey_85 (Or.inl (by decide))]
  rw [wLog_85, wFindSlot_ne .masked .finalRounds 9 5 _ _ _ _ wKey_84 (Or.inl (by decide))]
  rw [wLog_84, wFindSlot_ne .masked .copy 9 6 _ _ _ _ wKey_83 (Or.inl (by decide))]
  rw [wLog_83, wFindSlot_ne .masked .finalRounds 9 4 _ _ _ _ wKey_82 (Or.inl (by decide))]
  rw [wLog_82, wFindSlot_ne .masked .copy 9 6 _ _ _ _ wKey_81 (Or.inl (by decide))]
  rw [wLog_81, wFindSlot_ne .masked .finalRounds 9 3 _ _ _ _ wKey_80 (Or.inl (by decide))]
  rw [wLog_80, wFindSlot_ne .masked .copy 9 6 _ _ _ _ wKey_79 (Or.inl (by decide))]
  rw [wLog_79, wFindSlot_ne .masked .finalRounds 9 2 _ _ _ _ wKey_78 (Or.inl (by decide))]
  rw [wLog_78, wFindSlot_ne .masked .copy 9 6 _ _ _ _ wKey_77 (Or.inl (by decide))]
  rw [wLog_77, wFindSlot_ne .masked .finalRounds 9 1 _ _ _ _ wKey_76 (Or.inl (by decide))]
  rw [wLog_76, wFindSlot_ne .masked .copy 9 6 _ _ _ _ wKey_75 (Or.inl (by decide))]
  rw [wLog_75, wFindSlot_ne .masked .finalRounds 9 0 _ _ _ _ wKey_74 (Or.inl (by decide))]
  rw [wLog_74, wFindSlot_ne .masked .copy 9 6 _ _ _ _ wKey_73 (Or.inl (by decide))]
  rw [wLog_73, wFindSlot_ne .masked .finalBatch 9 0 _ _ _ _ wKey_72 (Or.inl (by decide))]
  rw [wLog_72, wFindSlot_ne .masked .copy 9 6 _ _ _ _ wKey_71 (Or.inl (by decide))]
  rw [wLog_71, wFindSlot_ne .masked .residual 9 0 _ _ _ _ wKey_70 (Or.inl (by decide))]
  rw [wLog_70, wFindSlot_ne .masked .copy 9 6 _ _ _ _ wKey_69 (Or.inl (by decide))]
  rw [wLog_69, wFindSlot_ne .masked .copy 9 6 _ _ _ _ wKey_68 (Or.inl (by decide))]
  rw [wLog_68, wFindSlot_ne .masked .copy 9 6 _ _ _ _ wKey_67 (Or.inl (by decide))]
  rw [wLog_67, wFindSlot_ne .masked .queries 9 0 _ _ _ _ wKey_66 (Or.inl (by decide))]
  rw [wLog_66, wFindSlot_ne .masked .copy 9 6 _ _ _ _ wKey_65 (Or.inl (by decide))]
  rw [wLog_65, wFindSlot_ne .masked .fold₁ 9 0 _ _ _ _ wKey_64 (Or.inl (by decide))]
  rw [wLog_64, wFindSlot_ne .masked .copy 9 6 _ _ _ _ wKey_63 (Or.inl (by decide))]
  rw [wLog_63, wFindSlot_ne .masked .fold₀ 9 0 _ _ _ _ wKey_62 (Or.inl (by decide))]
  rw [wLog_62, wFindSlot_ne .masked .copy 9 6 _ _ _ _ wKey_61 (Or.inl (by decide))]
  rw [wLog_61, wFindSlot_ne .masked .kappa 9 0 _ _ _ _ wKey_60 (Or.inl (by decide))]
  rw [wLog_60, wFindSlot_ne .masked .copy 9 6 _ _ _ _ wKey_59 (Or.inl (by decide))]
  rw [wLog_59, wFindSlot_ne .masked .affineBatch 9 0 _ _ _ _ wKey_58 (Or.inl (by decide))]
  rw [wLog_58, wFindSlot_ne .masked .copy 9 5 _ _ _ _ wKey_57 (Or.inl (by decide))]
  rw [wLog_57, wFindSlot_ne .masked .copy 9 6 _ _ _ _ wKey_56 (Or.inl (by decide))]
  rw [wLog_56, wFindSlot_ne .masked .ood 9 0 _ _ _ _ wKey_55 (Or.inl (by decide))]
  rw [wLog_55, wFindSlot_ne .masked .copy 9 6 _ _ _ _ wKey_54 (Or.inl (by decide))]
  rw [wLog_54, wFindSlot_eq .masked 9 _ _ _ _ wKey_53]
theorem wFindSlot_ood_0 :
    findSlot tr .ood 0 wLog = some ⟨⟨272, by decide⟩, (transDig ⟨271, by decide⟩), 0, wLog_55⟩ := by
  change findSlot tr .ood 0 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .ood .copy 0 6 _ _ _ _ wKey_85 (Or.inl (by decide))]
  rw [wLog_85, wFindSlot_ne .ood .finalRounds 0 5 _ _ _ _ wKey_84 (Or.inl (by decide))]
  rw [wLog_84, wFindSlot_ne .ood .copy 0 6 _ _ _ _ wKey_83 (Or.inl (by decide))]
  rw [wLog_83, wFindSlot_ne .ood .finalRounds 0 4 _ _ _ _ wKey_82 (Or.inl (by decide))]
  rw [wLog_82, wFindSlot_ne .ood .copy 0 6 _ _ _ _ wKey_81 (Or.inl (by decide))]
  rw [wLog_81, wFindSlot_ne .ood .finalRounds 0 3 _ _ _ _ wKey_80 (Or.inl (by decide))]
  rw [wLog_80, wFindSlot_ne .ood .copy 0 6 _ _ _ _ wKey_79 (Or.inl (by decide))]
  rw [wLog_79, wFindSlot_ne .ood .finalRounds 0 2 _ _ _ _ wKey_78 (Or.inl (by decide))]
  rw [wLog_78, wFindSlot_ne .ood .copy 0 6 _ _ _ _ wKey_77 (Or.inl (by decide))]
  rw [wLog_77, wFindSlot_ne .ood .finalRounds 0 1 _ _ _ _ wKey_76 (Or.inl (by decide))]
  rw [wLog_76, wFindSlot_ne .ood .copy 0 6 _ _ _ _ wKey_75 (Or.inl (by decide))]
  rw [wLog_75, wFindSlot_ne .ood .finalRounds 0 0 _ _ _ _ wKey_74 (Or.inl (by decide))]
  rw [wLog_74, wFindSlot_ne .ood .copy 0 6 _ _ _ _ wKey_73 (Or.inl (by decide))]
  rw [wLog_73, wFindSlot_ne .ood .finalBatch 0 0 _ _ _ _ wKey_72 (Or.inl (by decide))]
  rw [wLog_72, wFindSlot_ne .ood .copy 0 6 _ _ _ _ wKey_71 (Or.inl (by decide))]
  rw [wLog_71, wFindSlot_ne .ood .residual 0 0 _ _ _ _ wKey_70 (Or.inl (by decide))]
  rw [wLog_70, wFindSlot_ne .ood .copy 0 6 _ _ _ _ wKey_69 (Or.inl (by decide))]
  rw [wLog_69, wFindSlot_ne .ood .copy 0 6 _ _ _ _ wKey_68 (Or.inl (by decide))]
  rw [wLog_68, wFindSlot_ne .ood .copy 0 6 _ _ _ _ wKey_67 (Or.inl (by decide))]
  rw [wLog_67, wFindSlot_ne .ood .queries 0 0 _ _ _ _ wKey_66 (Or.inl (by decide))]
  rw [wLog_66, wFindSlot_ne .ood .copy 0 6 _ _ _ _ wKey_65 (Or.inl (by decide))]
  rw [wLog_65, wFindSlot_ne .ood .fold₁ 0 0 _ _ _ _ wKey_64 (Or.inl (by decide))]
  rw [wLog_64, wFindSlot_ne .ood .copy 0 6 _ _ _ _ wKey_63 (Or.inl (by decide))]
  rw [wLog_63, wFindSlot_ne .ood .fold₀ 0 0 _ _ _ _ wKey_62 (Or.inl (by decide))]
  rw [wLog_62, wFindSlot_ne .ood .copy 0 6 _ _ _ _ wKey_61 (Or.inl (by decide))]
  rw [wLog_61, wFindSlot_ne .ood .kappa 0 0 _ _ _ _ wKey_60 (Or.inl (by decide))]
  rw [wLog_60, wFindSlot_ne .ood .copy 0 6 _ _ _ _ wKey_59 (Or.inl (by decide))]
  rw [wLog_59, wFindSlot_ne .ood .affineBatch 0 0 _ _ _ _ wKey_58 (Or.inl (by decide))]
  rw [wLog_58, wFindSlot_ne .ood .copy 0 5 _ _ _ _ wKey_57 (Or.inl (by decide))]
  rw [wLog_57, wFindSlot_ne .ood .copy 0 6 _ _ _ _ wKey_56 (Or.inl (by decide))]
  rw [wLog_56, wFindSlot_eq .ood 0 _ _ _ _ wKey_55]
theorem wFindSlot_affineBatch_0 :
    findSlot tr .affineBatch 0 wLog = some ⟨⟨278, by decide⟩, (transDig ⟨277, by decide⟩), 0, wLog_58⟩ := by
  change findSlot tr .affineBatch 0 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .affineBatch .copy 0 6 _ _ _ _ wKey_85 (Or.inl (by decide))]
  rw [wLog_85, wFindSlot_ne .affineBatch .finalRounds 0 5 _ _ _ _ wKey_84 (Or.inl (by decide))]
  rw [wLog_84, wFindSlot_ne .affineBatch .copy 0 6 _ _ _ _ wKey_83 (Or.inl (by decide))]
  rw [wLog_83, wFindSlot_ne .affineBatch .finalRounds 0 4 _ _ _ _ wKey_82 (Or.inl (by decide))]
  rw [wLog_82, wFindSlot_ne .affineBatch .copy 0 6 _ _ _ _ wKey_81 (Or.inl (by decide))]
  rw [wLog_81, wFindSlot_ne .affineBatch .finalRounds 0 3 _ _ _ _ wKey_80 (Or.inl (by decide))]
  rw [wLog_80, wFindSlot_ne .affineBatch .copy 0 6 _ _ _ _ wKey_79 (Or.inl (by decide))]
  rw [wLog_79, wFindSlot_ne .affineBatch .finalRounds 0 2 _ _ _ _ wKey_78 (Or.inl (by decide))]
  rw [wLog_78, wFindSlot_ne .affineBatch .copy 0 6 _ _ _ _ wKey_77 (Or.inl (by decide))]
  rw [wLog_77, wFindSlot_ne .affineBatch .finalRounds 0 1 _ _ _ _ wKey_76 (Or.inl (by decide))]
  rw [wLog_76, wFindSlot_ne .affineBatch .copy 0 6 _ _ _ _ wKey_75 (Or.inl (by decide))]
  rw [wLog_75, wFindSlot_ne .affineBatch .finalRounds 0 0 _ _ _ _ wKey_74 (Or.inl (by decide))]
  rw [wLog_74, wFindSlot_ne .affineBatch .copy 0 6 _ _ _ _ wKey_73 (Or.inl (by decide))]
  rw [wLog_73, wFindSlot_ne .affineBatch .finalBatch 0 0 _ _ _ _ wKey_72 (Or.inl (by decide))]
  rw [wLog_72, wFindSlot_ne .affineBatch .copy 0 6 _ _ _ _ wKey_71 (Or.inl (by decide))]
  rw [wLog_71, wFindSlot_ne .affineBatch .residual 0 0 _ _ _ _ wKey_70 (Or.inl (by decide))]
  rw [wLog_70, wFindSlot_ne .affineBatch .copy 0 6 _ _ _ _ wKey_69 (Or.inl (by decide))]
  rw [wLog_69, wFindSlot_ne .affineBatch .copy 0 6 _ _ _ _ wKey_68 (Or.inl (by decide))]
  rw [wLog_68, wFindSlot_ne .affineBatch .copy 0 6 _ _ _ _ wKey_67 (Or.inl (by decide))]
  rw [wLog_67, wFindSlot_ne .affineBatch .queries 0 0 _ _ _ _ wKey_66 (Or.inl (by decide))]
  rw [wLog_66, wFindSlot_ne .affineBatch .copy 0 6 _ _ _ _ wKey_65 (Or.inl (by decide))]
  rw [wLog_65, wFindSlot_ne .affineBatch .fold₁ 0 0 _ _ _ _ wKey_64 (Or.inl (by decide))]
  rw [wLog_64, wFindSlot_ne .affineBatch .copy 0 6 _ _ _ _ wKey_63 (Or.inl (by decide))]
  rw [wLog_63, wFindSlot_ne .affineBatch .fold₀ 0 0 _ _ _ _ wKey_62 (Or.inl (by decide))]
  rw [wLog_62, wFindSlot_ne .affineBatch .copy 0 6 _ _ _ _ wKey_61 (Or.inl (by decide))]
  rw [wLog_61, wFindSlot_ne .affineBatch .kappa 0 0 _ _ _ _ wKey_60 (Or.inl (by decide))]
  rw [wLog_60, wFindSlot_ne .affineBatch .copy 0 6 _ _ _ _ wKey_59 (Or.inl (by decide))]
  rw [wLog_59, wFindSlot_eq .affineBatch 0 _ _ _ _ wKey_58]
theorem wFindSlot_kappa_0 :
    findSlot tr .kappa 0 wLog = some ⟨⟨338, by decide⟩, (transDig ⟨337, by decide⟩), 0, wLog_60⟩ := by
  change findSlot tr .kappa 0 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .kappa .copy 0 6 _ _ _ _ wKey_85 (Or.inl (by decide))]
  rw [wLog_85, wFindSlot_ne .kappa .finalRounds 0 5 _ _ _ _ wKey_84 (Or.inl (by decide))]
  rw [wLog_84, wFindSlot_ne .kappa .copy 0 6 _ _ _ _ wKey_83 (Or.inl (by decide))]
  rw [wLog_83, wFindSlot_ne .kappa .finalRounds 0 4 _ _ _ _ wKey_82 (Or.inl (by decide))]
  rw [wLog_82, wFindSlot_ne .kappa .copy 0 6 _ _ _ _ wKey_81 (Or.inl (by decide))]
  rw [wLog_81, wFindSlot_ne .kappa .finalRounds 0 3 _ _ _ _ wKey_80 (Or.inl (by decide))]
  rw [wLog_80, wFindSlot_ne .kappa .copy 0 6 _ _ _ _ wKey_79 (Or.inl (by decide))]
  rw [wLog_79, wFindSlot_ne .kappa .finalRounds 0 2 _ _ _ _ wKey_78 (Or.inl (by decide))]
  rw [wLog_78, wFindSlot_ne .kappa .copy 0 6 _ _ _ _ wKey_77 (Or.inl (by decide))]
  rw [wLog_77, wFindSlot_ne .kappa .finalRounds 0 1 _ _ _ _ wKey_76 (Or.inl (by decide))]
  rw [wLog_76, wFindSlot_ne .kappa .copy 0 6 _ _ _ _ wKey_75 (Or.inl (by decide))]
  rw [wLog_75, wFindSlot_ne .kappa .finalRounds 0 0 _ _ _ _ wKey_74 (Or.inl (by decide))]
  rw [wLog_74, wFindSlot_ne .kappa .copy 0 6 _ _ _ _ wKey_73 (Or.inl (by decide))]
  rw [wLog_73, wFindSlot_ne .kappa .finalBatch 0 0 _ _ _ _ wKey_72 (Or.inl (by decide))]
  rw [wLog_72, wFindSlot_ne .kappa .copy 0 6 _ _ _ _ wKey_71 (Or.inl (by decide))]
  rw [wLog_71, wFindSlot_ne .kappa .residual 0 0 _ _ _ _ wKey_70 (Or.inl (by decide))]
  rw [wLog_70, wFindSlot_ne .kappa .copy 0 6 _ _ _ _ wKey_69 (Or.inl (by decide))]
  rw [wLog_69, wFindSlot_ne .kappa .copy 0 6 _ _ _ _ wKey_68 (Or.inl (by decide))]
  rw [wLog_68, wFindSlot_ne .kappa .copy 0 6 _ _ _ _ wKey_67 (Or.inl (by decide))]
  rw [wLog_67, wFindSlot_ne .kappa .queries 0 0 _ _ _ _ wKey_66 (Or.inl (by decide))]
  rw [wLog_66, wFindSlot_ne .kappa .copy 0 6 _ _ _ _ wKey_65 (Or.inl (by decide))]
  rw [wLog_65, wFindSlot_ne .kappa .fold₁ 0 0 _ _ _ _ wKey_64 (Or.inl (by decide))]
  rw [wLog_64, wFindSlot_ne .kappa .copy 0 6 _ _ _ _ wKey_63 (Or.inl (by decide))]
  rw [wLog_63, wFindSlot_ne .kappa .fold₀ 0 0 _ _ _ _ wKey_62 (Or.inl (by decide))]
  rw [wLog_62, wFindSlot_ne .kappa .copy 0 6 _ _ _ _ wKey_61 (Or.inl (by decide))]
  rw [wLog_61, wFindSlot_eq .kappa 0 _ _ _ _ wKey_60]
theorem wFindSlot_fold₀_0 :
    findSlot tr .fold₀ 0 wLog = some ⟨⟨341, by decide⟩, (transDig ⟨340, by decide⟩), 0, wLog_62⟩ := by
  change findSlot tr .fold₀ 0 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .fold₀ .copy 0 6 _ _ _ _ wKey_85 (Or.inl (by decide))]
  rw [wLog_85, wFindSlot_ne .fold₀ .finalRounds 0 5 _ _ _ _ wKey_84 (Or.inl (by decide))]
  rw [wLog_84, wFindSlot_ne .fold₀ .copy 0 6 _ _ _ _ wKey_83 (Or.inl (by decide))]
  rw [wLog_83, wFindSlot_ne .fold₀ .finalRounds 0 4 _ _ _ _ wKey_82 (Or.inl (by decide))]
  rw [wLog_82, wFindSlot_ne .fold₀ .copy 0 6 _ _ _ _ wKey_81 (Or.inl (by decide))]
  rw [wLog_81, wFindSlot_ne .fold₀ .finalRounds 0 3 _ _ _ _ wKey_80 (Or.inl (by decide))]
  rw [wLog_80, wFindSlot_ne .fold₀ .copy 0 6 _ _ _ _ wKey_79 (Or.inl (by decide))]
  rw [wLog_79, wFindSlot_ne .fold₀ .finalRounds 0 2 _ _ _ _ wKey_78 (Or.inl (by decide))]
  rw [wLog_78, wFindSlot_ne .fold₀ .copy 0 6 _ _ _ _ wKey_77 (Or.inl (by decide))]
  rw [wLog_77, wFindSlot_ne .fold₀ .finalRounds 0 1 _ _ _ _ wKey_76 (Or.inl (by decide))]
  rw [wLog_76, wFindSlot_ne .fold₀ .copy 0 6 _ _ _ _ wKey_75 (Or.inl (by decide))]
  rw [wLog_75, wFindSlot_ne .fold₀ .finalRounds 0 0 _ _ _ _ wKey_74 (Or.inl (by decide))]
  rw [wLog_74, wFindSlot_ne .fold₀ .copy 0 6 _ _ _ _ wKey_73 (Or.inl (by decide))]
  rw [wLog_73, wFindSlot_ne .fold₀ .finalBatch 0 0 _ _ _ _ wKey_72 (Or.inl (by decide))]
  rw [wLog_72, wFindSlot_ne .fold₀ .copy 0 6 _ _ _ _ wKey_71 (Or.inl (by decide))]
  rw [wLog_71, wFindSlot_ne .fold₀ .residual 0 0 _ _ _ _ wKey_70 (Or.inl (by decide))]
  rw [wLog_70, wFindSlot_ne .fold₀ .copy 0 6 _ _ _ _ wKey_69 (Or.inl (by decide))]
  rw [wLog_69, wFindSlot_ne .fold₀ .copy 0 6 _ _ _ _ wKey_68 (Or.inl (by decide))]
  rw [wLog_68, wFindSlot_ne .fold₀ .copy 0 6 _ _ _ _ wKey_67 (Or.inl (by decide))]
  rw [wLog_67, wFindSlot_ne .fold₀ .queries 0 0 _ _ _ _ wKey_66 (Or.inl (by decide))]
  rw [wLog_66, wFindSlot_ne .fold₀ .copy 0 6 _ _ _ _ wKey_65 (Or.inl (by decide))]
  rw [wLog_65, wFindSlot_ne .fold₀ .fold₁ 0 0 _ _ _ _ wKey_64 (Or.inl (by decide))]
  rw [wLog_64, wFindSlot_ne .fold₀ .copy 0 6 _ _ _ _ wKey_63 (Or.inl (by decide))]
  rw [wLog_63, wFindSlot_eq .fold₀ 0 _ _ _ _ wKey_62]
theorem wFindSlot_fold₁_0 :
    findSlot tr .fold₁ 0 wLog = some ⟨⟨345, by decide⟩, (transDig ⟨344, by decide⟩), wRootV, wLog_64⟩ := by
  change findSlot tr .fold₁ 0 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .fold₁ .copy 0 6 _ _ _ _ wKey_85 (Or.inl (by decide))]
  rw [wLog_85, wFindSlot_ne .fold₁ .finalRounds 0 5 _ _ _ _ wKey_84 (Or.inl (by decide))]
  rw [wLog_84, wFindSlot_ne .fold₁ .copy 0 6 _ _ _ _ wKey_83 (Or.inl (by decide))]
  rw [wLog_83, wFindSlot_ne .fold₁ .finalRounds 0 4 _ _ _ _ wKey_82 (Or.inl (by decide))]
  rw [wLog_82, wFindSlot_ne .fold₁ .copy 0 6 _ _ _ _ wKey_81 (Or.inl (by decide))]
  rw [wLog_81, wFindSlot_ne .fold₁ .finalRounds 0 3 _ _ _ _ wKey_80 (Or.inl (by decide))]
  rw [wLog_80, wFindSlot_ne .fold₁ .copy 0 6 _ _ _ _ wKey_79 (Or.inl (by decide))]
  rw [wLog_79, wFindSlot_ne .fold₁ .finalRounds 0 2 _ _ _ _ wKey_78 (Or.inl (by decide))]
  rw [wLog_78, wFindSlot_ne .fold₁ .copy 0 6 _ _ _ _ wKey_77 (Or.inl (by decide))]
  rw [wLog_77, wFindSlot_ne .fold₁ .finalRounds 0 1 _ _ _ _ wKey_76 (Or.inl (by decide))]
  rw [wLog_76, wFindSlot_ne .fold₁ .copy 0 6 _ _ _ _ wKey_75 (Or.inl (by decide))]
  rw [wLog_75, wFindSlot_ne .fold₁ .finalRounds 0 0 _ _ _ _ wKey_74 (Or.inl (by decide))]
  rw [wLog_74, wFindSlot_ne .fold₁ .copy 0 6 _ _ _ _ wKey_73 (Or.inl (by decide))]
  rw [wLog_73, wFindSlot_ne .fold₁ .finalBatch 0 0 _ _ _ _ wKey_72 (Or.inl (by decide))]
  rw [wLog_72, wFindSlot_ne .fold₁ .copy 0 6 _ _ _ _ wKey_71 (Or.inl (by decide))]
  rw [wLog_71, wFindSlot_ne .fold₁ .residual 0 0 _ _ _ _ wKey_70 (Or.inl (by decide))]
  rw [wLog_70, wFindSlot_ne .fold₁ .copy 0 6 _ _ _ _ wKey_69 (Or.inl (by decide))]
  rw [wLog_69, wFindSlot_ne .fold₁ .copy 0 6 _ _ _ _ wKey_68 (Or.inl (by decide))]
  rw [wLog_68, wFindSlot_ne .fold₁ .copy 0 6 _ _ _ _ wKey_67 (Or.inl (by decide))]
  rw [wLog_67, wFindSlot_ne .fold₁ .queries 0 0 _ _ _ _ wKey_66 (Or.inl (by decide))]
  rw [wLog_66, wFindSlot_ne .fold₁ .copy 0 6 _ _ _ _ wKey_65 (Or.inl (by decide))]
  rw [wLog_65, wFindSlot_eq .fold₁ 0 _ _ _ _ wKey_64]
theorem wFindSlot_queries_0 :
    findSlot tr .queries 0 wLog = some ⟨⟨349, by decide⟩, (transDig ⟨348, by decide⟩), 0, wLog_66⟩ := by
  change findSlot tr .queries 0 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .queries .copy 0 6 _ _ _ _ wKey_85 (Or.inl (by decide))]
  rw [wLog_85, wFindSlot_ne .queries .finalRounds 0 5 _ _ _ _ wKey_84 (Or.inl (by decide))]
  rw [wLog_84, wFindSlot_ne .queries .copy 0 6 _ _ _ _ wKey_83 (Or.inl (by decide))]
  rw [wLog_83, wFindSlot_ne .queries .finalRounds 0 4 _ _ _ _ wKey_82 (Or.inl (by decide))]
  rw [wLog_82, wFindSlot_ne .queries .copy 0 6 _ _ _ _ wKey_81 (Or.inl (by decide))]
  rw [wLog_81, wFindSlot_ne .queries .finalRounds 0 3 _ _ _ _ wKey_80 (Or.inl (by decide))]
  rw [wLog_80, wFindSlot_ne .queries .copy 0 6 _ _ _ _ wKey_79 (Or.inl (by decide))]
  rw [wLog_79, wFindSlot_ne .queries .finalRounds 0 2 _ _ _ _ wKey_78 (Or.inl (by decide))]
  rw [wLog_78, wFindSlot_ne .queries .copy 0 6 _ _ _ _ wKey_77 (Or.inl (by decide))]
  rw [wLog_77, wFindSlot_ne .queries .finalRounds 0 1 _ _ _ _ wKey_76 (Or.inl (by decide))]
  rw [wLog_76, wFindSlot_ne .queries .copy 0 6 _ _ _ _ wKey_75 (Or.inl (by decide))]
  rw [wLog_75, wFindSlot_ne .queries .finalRounds 0 0 _ _ _ _ wKey_74 (Or.inl (by decide))]
  rw [wLog_74, wFindSlot_ne .queries .copy 0 6 _ _ _ _ wKey_73 (Or.inl (by decide))]
  rw [wLog_73, wFindSlot_ne .queries .finalBatch 0 0 _ _ _ _ wKey_72 (Or.inl (by decide))]
  rw [wLog_72, wFindSlot_ne .queries .copy 0 6 _ _ _ _ wKey_71 (Or.inl (by decide))]
  rw [wLog_71, wFindSlot_ne .queries .residual 0 0 _ _ _ _ wKey_70 (Or.inl (by decide))]
  rw [wLog_70, wFindSlot_ne .queries .copy 0 6 _ _ _ _ wKey_69 (Or.inl (by decide))]
  rw [wLog_69, wFindSlot_ne .queries .copy 0 6 _ _ _ _ wKey_68 (Or.inl (by decide))]
  rw [wLog_68, wFindSlot_ne .queries .copy 0 6 _ _ _ _ wKey_67 (Or.inl (by decide))]
  rw [wLog_67, wFindSlot_eq .queries 0 _ _ _ _ wKey_66]
theorem wFindSlot_residual_0 :
    findSlot tr .residual 0 wLog = some ⟨⟨356, by decide⟩, (transDig ⟨355, by decide⟩), 0, wLog_70⟩ := by
  change findSlot tr .residual 0 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .residual .copy 0 6 _ _ _ _ wKey_85 (Or.inl (by decide))]
  rw [wLog_85, wFindSlot_ne .residual .finalRounds 0 5 _ _ _ _ wKey_84 (Or.inl (by decide))]
  rw [wLog_84, wFindSlot_ne .residual .copy 0 6 _ _ _ _ wKey_83 (Or.inl (by decide))]
  rw [wLog_83, wFindSlot_ne .residual .finalRounds 0 4 _ _ _ _ wKey_82 (Or.inl (by decide))]
  rw [wLog_82, wFindSlot_ne .residual .copy 0 6 _ _ _ _ wKey_81 (Or.inl (by decide))]
  rw [wLog_81, wFindSlot_ne .residual .finalRounds 0 3 _ _ _ _ wKey_80 (Or.inl (by decide))]
  rw [wLog_80, wFindSlot_ne .residual .copy 0 6 _ _ _ _ wKey_79 (Or.inl (by decide))]
  rw [wLog_79, wFindSlot_ne .residual .finalRounds 0 2 _ _ _ _ wKey_78 (Or.inl (by decide))]
  rw [wLog_78, wFindSlot_ne .residual .copy 0 6 _ _ _ _ wKey_77 (Or.inl (by decide))]
  rw [wLog_77, wFindSlot_ne .residual .finalRounds 0 1 _ _ _ _ wKey_76 (Or.inl (by decide))]
  rw [wLog_76, wFindSlot_ne .residual .copy 0 6 _ _ _ _ wKey_75 (Or.inl (by decide))]
  rw [wLog_75, wFindSlot_ne .residual .finalRounds 0 0 _ _ _ _ wKey_74 (Or.inl (by decide))]
  rw [wLog_74, wFindSlot_ne .residual .copy 0 6 _ _ _ _ wKey_73 (Or.inl (by decide))]
  rw [wLog_73, wFindSlot_ne .residual .finalBatch 0 0 _ _ _ _ wKey_72 (Or.inl (by decide))]
  rw [wLog_72, wFindSlot_ne .residual .copy 0 6 _ _ _ _ wKey_71 (Or.inl (by decide))]
  rw [wLog_71, wFindSlot_eq .residual 0 _ _ _ _ wKey_70]
theorem wFindSlot_finalBatch_0 :
    findSlot tr .finalBatch 0 wLog = some ⟨⟨359, by decide⟩, (transDig ⟨358, by decide⟩), 0, wLog_72⟩ := by
  change findSlot tr .finalBatch 0 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .finalBatch .copy 0 6 _ _ _ _ wKey_85 (Or.inl (by decide))]
  rw [wLog_85, wFindSlot_ne .finalBatch .finalRounds 0 5 _ _ _ _ wKey_84 (Or.inl (by decide))]
  rw [wLog_84, wFindSlot_ne .finalBatch .copy 0 6 _ _ _ _ wKey_83 (Or.inl (by decide))]
  rw [wLog_83, wFindSlot_ne .finalBatch .finalRounds 0 4 _ _ _ _ wKey_82 (Or.inl (by decide))]
  rw [wLog_82, wFindSlot_ne .finalBatch .copy 0 6 _ _ _ _ wKey_81 (Or.inl (by decide))]
  rw [wLog_81, wFindSlot_ne .finalBatch .finalRounds 0 3 _ _ _ _ wKey_80 (Or.inl (by decide))]
  rw [wLog_80, wFindSlot_ne .finalBatch .copy 0 6 _ _ _ _ wKey_79 (Or.inl (by decide))]
  rw [wLog_79, wFindSlot_ne .finalBatch .finalRounds 0 2 _ _ _ _ wKey_78 (Or.inl (by decide))]
  rw [wLog_78, wFindSlot_ne .finalBatch .copy 0 6 _ _ _ _ wKey_77 (Or.inl (by decide))]
  rw [wLog_77, wFindSlot_ne .finalBatch .finalRounds 0 1 _ _ _ _ wKey_76 (Or.inl (by decide))]
  rw [wLog_76, wFindSlot_ne .finalBatch .copy 0 6 _ _ _ _ wKey_75 (Or.inl (by decide))]
  rw [wLog_75, wFindSlot_ne .finalBatch .finalRounds 0 0 _ _ _ _ wKey_74 (Or.inl (by decide))]
  rw [wLog_74, wFindSlot_ne .finalBatch .copy 0 6 _ _ _ _ wKey_73 (Or.inl (by decide))]
  rw [wLog_73, wFindSlot_eq .finalBatch 0 _ _ _ _ wKey_72]
theorem wFindSlot_finalRounds_0 :
    findSlot tr .finalRounds 0 wLog = some ⟨⟨362, by decide⟩, (transDig ⟨361, by decide⟩), 0, wLog_74⟩ := by
  change findSlot tr .finalRounds 0 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .finalRounds .copy 0 6 _ _ _ _ wKey_85 (Or.inl (by decide))]
  rw [wLog_85, wFindSlot_ne .finalRounds .finalRounds 0 5 _ _ _ _ wKey_84 (Or.inr (by decide))]
  rw [wLog_84, wFindSlot_ne .finalRounds .copy 0 6 _ _ _ _ wKey_83 (Or.inl (by decide))]
  rw [wLog_83, wFindSlot_ne .finalRounds .finalRounds 0 4 _ _ _ _ wKey_82 (Or.inr (by decide))]
  rw [wLog_82, wFindSlot_ne .finalRounds .copy 0 6 _ _ _ _ wKey_81 (Or.inl (by decide))]
  rw [wLog_81, wFindSlot_ne .finalRounds .finalRounds 0 3 _ _ _ _ wKey_80 (Or.inr (by decide))]
  rw [wLog_80, wFindSlot_ne .finalRounds .copy 0 6 _ _ _ _ wKey_79 (Or.inl (by decide))]
  rw [wLog_79, wFindSlot_ne .finalRounds .finalRounds 0 2 _ _ _ _ wKey_78 (Or.inr (by decide))]
  rw [wLog_78, wFindSlot_ne .finalRounds .copy 0 6 _ _ _ _ wKey_77 (Or.inl (by decide))]
  rw [wLog_77, wFindSlot_ne .finalRounds .finalRounds 0 1 _ _ _ _ wKey_76 (Or.inr (by decide))]
  rw [wLog_76, wFindSlot_ne .finalRounds .copy 0 6 _ _ _ _ wKey_75 (Or.inl (by decide))]
  rw [wLog_75, wFindSlot_eq .finalRounds 0 _ _ _ _ wKey_74]
theorem wFindSlot_finalRounds_1 :
    findSlot tr .finalRounds 1 wLog = some ⟨⟨365, by decide⟩, (transDig ⟨364, by decide⟩), 0, wLog_76⟩ := by
  change findSlot tr .finalRounds 1 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .finalRounds .copy 1 6 _ _ _ _ wKey_85 (Or.inl (by decide))]
  rw [wLog_85, wFindSlot_ne .finalRounds .finalRounds 1 5 _ _ _ _ wKey_84 (Or.inr (by decide))]
  rw [wLog_84, wFindSlot_ne .finalRounds .copy 1 6 _ _ _ _ wKey_83 (Or.inl (by decide))]
  rw [wLog_83, wFindSlot_ne .finalRounds .finalRounds 1 4 _ _ _ _ wKey_82 (Or.inr (by decide))]
  rw [wLog_82, wFindSlot_ne .finalRounds .copy 1 6 _ _ _ _ wKey_81 (Or.inl (by decide))]
  rw [wLog_81, wFindSlot_ne .finalRounds .finalRounds 1 3 _ _ _ _ wKey_80 (Or.inr (by decide))]
  rw [wLog_80, wFindSlot_ne .finalRounds .copy 1 6 _ _ _ _ wKey_79 (Or.inl (by decide))]
  rw [wLog_79, wFindSlot_ne .finalRounds .finalRounds 1 2 _ _ _ _ wKey_78 (Or.inr (by decide))]
  rw [wLog_78, wFindSlot_ne .finalRounds .copy 1 6 _ _ _ _ wKey_77 (Or.inl (by decide))]
  rw [wLog_77, wFindSlot_eq .finalRounds 1 _ _ _ _ wKey_76]
theorem wFindSlot_finalRounds_2 :
    findSlot tr .finalRounds 2 wLog = some ⟨⟨368, by decide⟩, (transDig ⟨367, by decide⟩), 0, wLog_78⟩ := by
  change findSlot tr .finalRounds 2 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .finalRounds .copy 2 6 _ _ _ _ wKey_85 (Or.inl (by decide))]
  rw [wLog_85, wFindSlot_ne .finalRounds .finalRounds 2 5 _ _ _ _ wKey_84 (Or.inr (by decide))]
  rw [wLog_84, wFindSlot_ne .finalRounds .copy 2 6 _ _ _ _ wKey_83 (Or.inl (by decide))]
  rw [wLog_83, wFindSlot_ne .finalRounds .finalRounds 2 4 _ _ _ _ wKey_82 (Or.inr (by decide))]
  rw [wLog_82, wFindSlot_ne .finalRounds .copy 2 6 _ _ _ _ wKey_81 (Or.inl (by decide))]
  rw [wLog_81, wFindSlot_ne .finalRounds .finalRounds 2 3 _ _ _ _ wKey_80 (Or.inr (by decide))]
  rw [wLog_80, wFindSlot_ne .finalRounds .copy 2 6 _ _ _ _ wKey_79 (Or.inl (by decide))]
  rw [wLog_79, wFindSlot_eq .finalRounds 2 _ _ _ _ wKey_78]
theorem wFindSlot_finalRounds_3 :
    findSlot tr .finalRounds 3 wLog = some ⟨⟨371, by decide⟩, (transDig ⟨370, by decide⟩), 0, wLog_80⟩ := by
  change findSlot tr .finalRounds 3 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .finalRounds .copy 3 6 _ _ _ _ wKey_85 (Or.inl (by decide))]
  rw [wLog_85, wFindSlot_ne .finalRounds .finalRounds 3 5 _ _ _ _ wKey_84 (Or.inr (by decide))]
  rw [wLog_84, wFindSlot_ne .finalRounds .copy 3 6 _ _ _ _ wKey_83 (Or.inl (by decide))]
  rw [wLog_83, wFindSlot_ne .finalRounds .finalRounds 3 4 _ _ _ _ wKey_82 (Or.inr (by decide))]
  rw [wLog_82, wFindSlot_ne .finalRounds .copy 3 6 _ _ _ _ wKey_81 (Or.inl (by decide))]
  rw [wLog_81, wFindSlot_eq .finalRounds 3 _ _ _ _ wKey_80]
theorem wFindSlot_finalRounds_4 :
    findSlot tr .finalRounds 4 wLog = some ⟨⟨374, by decide⟩, (transDig ⟨373, by decide⟩), 0, wLog_82⟩ := by
  change findSlot tr .finalRounds 4 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .finalRounds .copy 4 6 _ _ _ _ wKey_85 (Or.inl (by decide))]
  rw [wLog_85, wFindSlot_ne .finalRounds .finalRounds 4 5 _ _ _ _ wKey_84 (Or.inr (by decide))]
  rw [wLog_84, wFindSlot_ne .finalRounds .copy 4 6 _ _ _ _ wKey_83 (Or.inl (by decide))]
  rw [wLog_83, wFindSlot_eq .finalRounds 4 _ _ _ _ wKey_82]
theorem wFindSlot_finalRounds_5 :
    findSlot tr .finalRounds 5 wLog = some ⟨⟨377, by decide⟩, (transDig ⟨376, by decide⟩), 0, wLog_84⟩ := by
  change findSlot tr .finalRounds 5 wLog_86 = _
  rw [wLog_86, wFindSlot_ne .finalRounds .copy 5 6 _ _ _ _ wKey_85 (Or.inl (by decide))]
  rw [wLog_85, wFindSlot_eq .finalRounds 5 _ _ _ _ wKey_84]

theorem wRecorded : Run.Recorded tr v2EquivF_comp wLog where
  clock := ⟨146, wSteps_86⟩
  capacity := by decide
  complete := by
    intro i k hk
    cases i
    case copy =>
      have hk' : k < 1 := hk
      interval_cases k
      · rw [wFindSlot_copy_0]; rfl
    case theta =>
      have hk' : k < 1 := hk
      interval_cases k
      · rw [wFindSlot_theta_0]; rfl
    case equality =>
      have hk' : k < 1 := hk
      interval_cases k
      · rw [wFindSlot_equality_0]; rfl
    case mu =>
      have hk' : k < 1 := hk
      interval_cases k
      · rw [wFindSlot_mu_0]; rfl
    case eta =>
      have hk' : k < 1 := hk
      interval_cases k
      · rw [wFindSlot_eta_0]; rfl
    case masked =>
      have hk' : k < 10 := hk
      interval_cases k
      · rw [wFindSlot_masked_0]; rfl
      · rw [wFindSlot_masked_1]; rfl
      · rw [wFindSlot_masked_2]; rfl
      · rw [wFindSlot_masked_3]; rfl
      · rw [wFindSlot_masked_4]; rfl
      · rw [wFindSlot_masked_5]; rfl
      · rw [wFindSlot_masked_6]; rfl
      · rw [wFindSlot_masked_7]; rfl
      · rw [wFindSlot_masked_8]; rfl
      · rw [wFindSlot_masked_9]; rfl
    case ood =>
      have hk' : k < 1 := hk
      interval_cases k
      · rw [wFindSlot_ood_0]; rfl
    case affineBatch =>
      have hk' : k < 1 := hk
      interval_cases k
      · rw [wFindSlot_affineBatch_0]; rfl
    case kappa =>
      have hk' : k < 1 := hk
      interval_cases k
      · rw [wFindSlot_kappa_0]; rfl
    case fold₀ =>
      have hk' : k < 1 := hk
      interval_cases k
      · rw [wFindSlot_fold₀_0]; rfl
    case fold₁ =>
      have hk' : k < 1 := hk
      interval_cases k
      · rw [wFindSlot_fold₁_0]; rfl
    case queries =>
      have hk' : k < 1 := hk
      interval_cases k
      · rw [wFindSlot_queries_0]; rfl
    case residual =>
      have hk' : k < 1 := hk
      interval_cases k
      · rw [wFindSlot_residual_0]; rfl
    case finalBatch =>
      have hk' : k < 1 := hk
      interval_cases k
      · rw [wFindSlot_finalBatch_0]; rfl
    case finalRounds =>
      have hk' : k < 6 := hk
      interval_cases k
      · rw [wFindSlot_finalRounds_0]; rfl
      · rw [wFindSlot_finalRounds_1]; rfl
      · rw [wFindSlot_finalRounds_2]; rfl
      · rw [wFindSlot_finalRounds_3]; rfl
      · rw [wFindSlot_finalRounds_4]; rfl
      · rw [wFindSlot_finalRounds_5]; rfl

private theorem wScript_of_findSlot (i : Test) (k : ℕ) (r : SlotRecord 2535)
    (h : findSlot tr i k wLog = some r) :
    Run.script wRecorded i k = r := by
  unfold Run.script
  generalize findSlot tr i k wLog = o at h ⊢
  subst h; rfl

theorem wScript_copy_0 :
    Run.script wRecorded .copy 0 = ⟨⟨190, by decide⟩, 0, wRoot1, wLog_0⟩ :=
  wScript_of_findSlot .copy 0 _ wFindSlot_copy_0
theorem wScript_copy_1 :
    Run.script wRecorded .copy 1 = ⟨⟨191, by decide⟩, (transDig ⟨190, by decide⟩), 0, wLog_1⟩ :=
  wScript_of_findSlot .copy 1 _ wFindSlot_copy_1
theorem wScript_copy_2 :
    Run.script wRecorded .copy 2 = ⟨⟨194, by decide⟩, (transDig ⟨193, by decide⟩), 0, wLog_3⟩ :=
  wScript_of_findSlot .copy 2 _ wFindSlot_copy_2
theorem wScript_copy_3 :
    Run.script wRecorded .copy 3 = ⟨⟨197, by decide⟩, (transDig ⟨196, by decide⟩), 0, wLog_5⟩ :=
  wScript_of_findSlot .copy 3 _ wFindSlot_copy_3
theorem wScript_copy_4 :
    Run.script wRecorded .copy 4 = ⟨⟨200, by decide⟩, (transDig ⟨199, by decide⟩), 0, wLog_7⟩ :=
  wScript_of_findSlot .copy 4 _ wFindSlot_copy_4
theorem wScript_theta_0 :
    Run.script wRecorded .theta 0 = ⟨⟨203, by decide⟩, (transDig ⟨202, by decide⟩), wRoot2, wLog_9⟩ :=
  wScript_of_findSlot .theta 0 _ wFindSlot_theta_0
theorem wScript_equality_0 :
    Run.script wRecorded .equality 0 = ⟨⟨206, by decide⟩, (transDig ⟨205, by decide⟩), 0, wLog_11⟩ :=
  wScript_of_findSlot .equality 0 _ wFindSlot_equality_0
theorem wScript_equality_1 :
    Run.script wRecorded .equality 1 = ⟨⟨209, by decide⟩, (transDig ⟨208, by decide⟩), 0, wLog_13⟩ :=
  wScript_of_findSlot .equality 1 _ wFindSlot_equality_1
theorem wScript_equality_2 :
    Run.script wRecorded .equality 2 = ⟨⟨212, by decide⟩, (transDig ⟨211, by decide⟩), 0, wLog_15⟩ :=
  wScript_of_findSlot .equality 2 _ wFindSlot_equality_2
theorem wScript_equality_3 :
    Run.script wRecorded .equality 3 = ⟨⟨215, by decide⟩, (transDig ⟨214, by decide⟩), 0, wLog_17⟩ :=
  wScript_of_findSlot .equality 3 _ wFindSlot_equality_3
theorem wScript_equality_4 :
    Run.script wRecorded .equality 4 = ⟨⟨218, by decide⟩, (transDig ⟨217, by decide⟩), 0, wLog_19⟩ :=
  wScript_of_findSlot .equality 4 _ wFindSlot_equality_4
theorem wScript_equality_5 :
    Run.script wRecorded .equality 5 = ⟨⟨221, by decide⟩, (transDig ⟨220, by decide⟩), 0, wLog_21⟩ :=
  wScript_of_findSlot .equality 5 _ wFindSlot_equality_5
theorem wScript_equality_6 :
    Run.script wRecorded .equality 6 = ⟨⟨224, by decide⟩, (transDig ⟨223, by decide⟩), 0, wLog_23⟩ :=
  wScript_of_findSlot .equality 6 _ wFindSlot_equality_6
theorem wScript_equality_7 :
    Run.script wRecorded .equality 7 = ⟨⟨227, by decide⟩, (transDig ⟨226, by decide⟩), 0, wLog_25⟩ :=
  wScript_of_findSlot .equality 7 _ wFindSlot_equality_7
theorem wScript_equality_8 :
    Run.script wRecorded .equality 8 = ⟨⟨230, by decide⟩, (transDig ⟨229, by decide⟩), 0, wLog_27⟩ :=
  wScript_of_findSlot .equality 8 _ wFindSlot_equality_8
theorem wScript_equality_9 :
    Run.script wRecorded .equality 9 = ⟨⟨233, by decide⟩, (transDig ⟨232, by decide⟩), 0, wLog_29⟩ :=
  wScript_of_findSlot .equality 9 _ wFindSlot_equality_9
theorem wScript_mu_0 :
    Run.script wRecorded .mu 0 = ⟨⟨236, by decide⟩, (transDig ⟨235, by decide⟩), 0, wLog_31⟩ :=
  wScript_of_findSlot .mu 0 _ wFindSlot_mu_0
theorem wScript_eta_0 :
    Run.script wRecorded .eta 0 = ⟨⟨239, by decide⟩, (transDig ⟨238, by decide⟩), 0, wLog_33⟩ :=
  wScript_of_findSlot .eta 0 _ wFindSlot_eta_0
theorem wScript_masked_0 :
    Run.script wRecorded .masked 0 = ⟨⟨242, by decide⟩, (transDig ⟨241, by decide⟩), 0, wLog_35⟩ :=
  wScript_of_findSlot .masked 0 _ wFindSlot_masked_0
theorem wScript_masked_1 :
    Run.script wRecorded .masked 1 = ⟨⟨245, by decide⟩, (transDig ⟨244, by decide⟩), 0, wLog_37⟩ :=
  wScript_of_findSlot .masked 1 _ wFindSlot_masked_1
theorem wScript_masked_2 :
    Run.script wRecorded .masked 2 = ⟨⟨248, by decide⟩, (transDig ⟨247, by decide⟩), 0, wLog_39⟩ :=
  wScript_of_findSlot .masked 2 _ wFindSlot_masked_2
theorem wScript_masked_3 :
    Run.script wRecorded .masked 3 = ⟨⟨251, by decide⟩, (transDig ⟨250, by decide⟩), 0, wLog_41⟩ :=
  wScript_of_findSlot .masked 3 _ wFindSlot_masked_3
theorem wScript_masked_4 :
    Run.script wRecorded .masked 4 = ⟨⟨254, by decide⟩, (transDig ⟨253, by decide⟩), 0, wLog_43⟩ :=
  wScript_of_findSlot .masked 4 _ wFindSlot_masked_4
theorem wScript_masked_5 :
    Run.script wRecorded .masked 5 = ⟨⟨257, by decide⟩, (transDig ⟨256, by decide⟩), 0, wLog_45⟩ :=
  wScript_of_findSlot .masked 5 _ wFindSlot_masked_5
theorem wScript_masked_6 :
    Run.script wRecorded .masked 6 = ⟨⟨260, by decide⟩, (transDig ⟨259, by decide⟩), 0, wLog_47⟩ :=
  wScript_of_findSlot .masked 6 _ wFindSlot_masked_6
theorem wScript_masked_7 :
    Run.script wRecorded .masked 7 = ⟨⟨263, by decide⟩, (transDig ⟨262, by decide⟩), 0, wLog_49⟩ :=
  wScript_of_findSlot .masked 7 _ wFindSlot_masked_7
theorem wScript_masked_8 :
    Run.script wRecorded .masked 8 = ⟨⟨266, by decide⟩, (transDig ⟨265, by decide⟩), 0, wLog_51⟩ :=
  wScript_of_findSlot .masked 8 _ wFindSlot_masked_8
theorem wScript_masked_9 :
    Run.script wRecorded .masked 9 = ⟨⟨269, by decide⟩, (transDig ⟨268, by decide⟩), 0, wLog_53⟩ :=
  wScript_of_findSlot .masked 9 _ wFindSlot_masked_9
theorem wScript_ood_0 :
    Run.script wRecorded .ood 0 = ⟨⟨272, by decide⟩, (transDig ⟨271, by decide⟩), 0, wLog_55⟩ :=
  wScript_of_findSlot .ood 0 _ wFindSlot_ood_0
theorem wScript_affineBatch_0 :
    Run.script wRecorded .affineBatch 0 = ⟨⟨278, by decide⟩, (transDig ⟨277, by decide⟩), 0, wLog_58⟩ :=
  wScript_of_findSlot .affineBatch 0 _ wFindSlot_affineBatch_0
theorem wScript_kappa_0 :
    Run.script wRecorded .kappa 0 = ⟨⟨338, by decide⟩, (transDig ⟨337, by decide⟩), 0, wLog_60⟩ :=
  wScript_of_findSlot .kappa 0 _ wFindSlot_kappa_0
theorem wScript_fold₀_0 :
    Run.script wRecorded .fold₀ 0 = ⟨⟨341, by decide⟩, (transDig ⟨340, by decide⟩), 0, wLog_62⟩ :=
  wScript_of_findSlot .fold₀ 0 _ wFindSlot_fold₀_0
theorem wScript_fold₁_0 :
    Run.script wRecorded .fold₁ 0 = ⟨⟨345, by decide⟩, (transDig ⟨344, by decide⟩), wRootV, wLog_64⟩ :=
  wScript_of_findSlot .fold₁ 0 _ wFindSlot_fold₁_0
theorem wScript_queries_0 :
    Run.script wRecorded .queries 0 = ⟨⟨349, by decide⟩, (transDig ⟨348, by decide⟩), 0, wLog_66⟩ :=
  wScript_of_findSlot .queries 0 _ wFindSlot_queries_0
theorem wScript_residual_0 :
    Run.script wRecorded .residual 0 = ⟨⟨356, by decide⟩, (transDig ⟨355, by decide⟩), 0, wLog_70⟩ :=
  wScript_of_findSlot .residual 0 _ wFindSlot_residual_0
theorem wScript_finalBatch_0 :
    Run.script wRecorded .finalBatch 0 = ⟨⟨359, by decide⟩, (transDig ⟨358, by decide⟩), 0, wLog_72⟩ :=
  wScript_of_findSlot .finalBatch 0 _ wFindSlot_finalBatch_0
theorem wScript_finalRounds_0 :
    Run.script wRecorded .finalRounds 0 = ⟨⟨362, by decide⟩, (transDig ⟨361, by decide⟩), 0, wLog_74⟩ :=
  wScript_of_findSlot .finalRounds 0 _ wFindSlot_finalRounds_0
theorem wScript_finalRounds_1 :
    Run.script wRecorded .finalRounds 1 = ⟨⟨365, by decide⟩, (transDig ⟨364, by decide⟩), 0, wLog_76⟩ :=
  wScript_of_findSlot .finalRounds 1 _ wFindSlot_finalRounds_1
theorem wScript_finalRounds_2 :
    Run.script wRecorded .finalRounds 2 = ⟨⟨368, by decide⟩, (transDig ⟨367, by decide⟩), 0, wLog_78⟩ :=
  wScript_of_findSlot .finalRounds 2 _ wFindSlot_finalRounds_2
theorem wScript_finalRounds_3 :
    Run.script wRecorded .finalRounds 3 = ⟨⟨371, by decide⟩, (transDig ⟨370, by decide⟩), 0, wLog_80⟩ :=
  wScript_of_findSlot .finalRounds 3 _ wFindSlot_finalRounds_3
theorem wScript_finalRounds_4 :
    Run.script wRecorded .finalRounds 4 = ⟨⟨374, by decide⟩, (transDig ⟨373, by decide⟩), 0, wLog_82⟩ :=
  wScript_of_findSlot .finalRounds 4 _ wFindSlot_finalRounds_4
theorem wScript_finalRounds_5 :
    Run.script wRecorded .finalRounds 5 = ⟨⟨377, by decide⟩, (transDig ⟨376, by decide⟩), 0, wLog_84⟩ :=
  wScript_of_findSlot .finalRounds 5 _ wFindSlot_finalRounds_5

private theorem wStep_ord (r : ℕ) (f : Bytes) (st abs sq adv : RO.Digest)
    (pos : Fin 2535) (hpos : (Run.script wRecorded (stageOf r).1 (stageOf r).2).pos = pos)
    (hf : frameBytes wProof withdrawalClaims r = some f)
    (hin : input tr pos = octets st ++ f)
    (hlook : tr.lookup (octets st ++ f) = some abs)
    (hsq : tr.lookup (octets abs ++ [1]) = some sq)
    (hadv : tr.lookup (octets abs ++ [2]) = some adv)
    (hr34 : r ≠ 34) (hr27 : r ≠ 27) (hr30 : r ≠ 30) (hr32 : r ≠ 32) (hr33 : r ≠ 33) :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩ st r = some adv := by
  unfold Sequential.step
  rw [hf]
  dsimp only [Option.bind_eq_bind, Option.bind_some]
  rw [hpos, hin]
  simp only [guard, ↓reduceIte, pure, Option.bind_some, hlook]
  unfold squeezeRow
  rw [ite_eq_right hr34, ite_eq_right hr27]
  have hp : presentHash tr abs [1] = true := by unfold presentHash; rw [hsq]; rfl
  simp only [hr30, hr32, hr33, or_self, ↓reduceIte, hp, guard, pure, Option.bind_eq_bind, Option.bind_some]
  exact hadv

private theorem wStep_27_aux (f : Bytes) (st abs adv res : RO.Digest)
    (pos : Fin 2535) (hpos : (Run.script wRecorded .ood 0).pos = pos)
    (hf : frameBytes wProof withdrawalClaims 27 = some f)
    (hin : input tr pos = octets st ++ f)
    (hlook : tr.lookup (octets st ++ f) = some abs)
    (hsq : ∀ i : Fin 3, ∀ n ≤ (0 : ℕ), presentHash tr abs [1, i.val.toUInt8, n.toUInt8] = true)
    (hadv : tr.lookup (octets abs ++ [2, 0, 0, 0]) = some adv)
    (hres : tr.lookup (reseed ++ octets adv) = some res) :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩ st 27 = some res := by
  unfold Sequential.step
  rw [hf]
  dsimp only [Option.bind_eq_bind, Option.bind_some]
  have hst : stageOf 27 = (.ood, 0) := rfl
  rw [hst, hpos, hin]
  simp only [guard, ↓reduceIte, pure, Option.bind_some, hlook]
  unfold squeezeRow
  rw [ite_eq_right (by decide : (27 : ℕ) ≠ 34), ite_eq_left rfl]
  have hadv' : advance tr abs (2 :: List.ofFn fun i : Fin 3 => ((⟨fun _ => 0, 2⟩ : Stops).outside i).val.toUInt8) = some adv := hadv
  simp only [guard, pure, Option.bind_eq_bind, Option.bind_some, hadv', hres]
  rw [ite_eq_left (by simpa using hsq)]; rfl

private theorem wStep_30_aux (f : Bytes) (st abs adv : RO.Digest)
    (pos : Fin 2535) (hpos : (Run.script wRecorded .affineBatch 0).pos = pos)
    (hf : frameBytes wProof withdrawalClaims 30 = some f)
    (hin : input tr pos = octets st ++ f)
    (hlook : tr.lookup (octets st ++ f) = some abs)
    (hsq : ∀ i : Fin 29, ∀ j : Fin 2, presentHash tr abs [1, (i.val + 1).toUInt8, j.val.toUInt8] = true)
    (hadv : tr.lookup (octets abs ++ [2]) = some adv) :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩ st 30 = some adv := by
  unfold Sequential.step
  rw [hf]
  dsimp only [Option.bind_eq_bind, Option.bind_some]
  have hst : stageOf 30 = (.affineBatch, 0) := rfl
  rw [hst, hpos, hin]
  simp only [guard, ↓reduceIte, pure, Option.bind_some, hlook]
  unfold squeezeRow
  rw [ite_eq_right (by decide : (30 : ℕ) ≠ 34), ite_eq_right (by decide : (30 : ℕ) ≠ 27)]
  simp only [guard, ↓reduceIte, hsq, pure, Option.bind_eq_bind, Option.bind_some]
  exact hadv

private theorem wStep_3233_aux (r : ℕ) (hr3233 : r = 32 ∨ r = 33) (f : Bytes) (st abs adv : RO.Digest)
    (pos : Fin 2535) (hpos : (Run.script wRecorded (stageOf r).1 (stageOf r).2).pos = pos)
    (hf : frameBytes wProof withdrawalClaims r = some f)
    (hin : input tr pos = octets st ++ f)
    (hlook : tr.lookup (octets st ++ f) = some abs)
    (hsq : ∀ j : Fin 2, presentHash tr abs [1, j.val.toUInt8] = true)
    (hadv : tr.lookup (octets abs ++ [2]) = some adv) :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩ st r = some adv := by
  unfold Sequential.step
  rw [hf]
  dsimp only [Option.bind_eq_bind, Option.bind_some]
  rw [hpos, hin]
  simp only [guard, ↓reduceIte, pure, Option.bind_some, hlook]
  unfold squeezeRow
  have hr34 : r ≠ 34 := by omega
  have hr27 : r ≠ 27 := by omega
  have hr30 : r ≠ 30 := by omega
  rw [ite_eq_right hr34, ite_eq_right hr27]
  simp only [hr30, hr3233, guard, ↓reduceIte, hsq, pure, Option.bind_eq_bind, Option.bind_some]
  exact hadv

private theorem wFoldlM_cons {α β : Type} (f : α → β → Option α) (a a' c : α) (b : β) (bs : List β)
    (h1 : f a b = some a') (h2 : bs.foldlM f a' = some c) :
    (b :: bs).foldlM f a = some c := by
  rw [List.foldlM_cons, h1]; exact h2

private theorem wStep_0 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨190, by decide⟩) 0 = some (transDig ⟨193, by decide⟩) :=
  wStep_ord 0 wFrame_0
    (transDig ⟨190, by decide⟩) (transDig ⟨191, by decide⟩)
    (transDig ⟨192, by decide⟩) (transDig ⟨193, by decide⟩)
    ⟨191, by decide⟩ (by have hst : stageOf 0 = (.copy, 1) := rfl; rw [hst, wScript_copy_1])
    wFrameBytes_0 (tr_input_trans ⟨191, by decide⟩)
    (tr_lookup_trans ⟨191, by decide⟩)
    (tr_lookup_trans ⟨192, by decide⟩)
    (tr_lookup_trans ⟨193, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem wStep_1 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨193, by decide⟩) 1 = some (transDig ⟨196, by decide⟩) :=
  wStep_ord 1 wFrame_1
    (transDig ⟨193, by decide⟩) (transDig ⟨194, by decide⟩)
    (transDig ⟨195, by decide⟩) (transDig ⟨196, by decide⟩)
    ⟨194, by decide⟩ (by have hst : stageOf 1 = (.copy, 2) := rfl; rw [hst, wScript_copy_2])
    wFrameBytes_1 (tr_input_trans ⟨194, by decide⟩)
    (tr_lookup_trans ⟨194, by decide⟩)
    (tr_lookup_trans ⟨195, by decide⟩)
    (tr_lookup_trans ⟨196, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem wStep_2 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨196, by decide⟩) 2 = some (transDig ⟨199, by decide⟩) :=
  wStep_ord 2 wFrame_2
    (transDig ⟨196, by decide⟩) (transDig ⟨197, by decide⟩)
    (transDig ⟨198, by decide⟩) (transDig ⟨199, by decide⟩)
    ⟨197, by decide⟩ (by have hst : stageOf 2 = (.copy, 3) := rfl; rw [hst, wScript_copy_3])
    wFrameBytes_2 (tr_input_trans ⟨197, by decide⟩)
    (tr_lookup_trans ⟨197, by decide⟩)
    (tr_lookup_trans ⟨198, by decide⟩)
    (tr_lookup_trans ⟨199, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem wStep_3 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨199, by decide⟩) 3 = some (transDig ⟨202, by decide⟩) :=
  wStep_ord 3 wFrame_3
    (transDig ⟨199, by decide⟩) (transDig ⟨200, by decide⟩)
    (transDig ⟨201, by decide⟩) (transDig ⟨202, by decide⟩)
    ⟨200, by decide⟩ (by have hst : stageOf 3 = (.copy, 4) := rfl; rw [hst, wScript_copy_4])
    wFrameBytes_3 (tr_input_trans ⟨200, by decide⟩)
    (tr_lookup_trans ⟨200, by decide⟩)
    (tr_lookup_trans ⟨201, by decide⟩)
    (tr_lookup_trans ⟨202, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem wStep_4 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨202, by decide⟩) 4 = some (transDig ⟨205, by decide⟩) :=
  wStep_ord 4 wFrame_4
    (transDig ⟨202, by decide⟩) (transDig ⟨203, by decide⟩)
    (transDig ⟨204, by decide⟩) (transDig ⟨205, by decide⟩)
    ⟨203, by decide⟩ (by have hst : stageOf 4 = (.theta, 0) := rfl; rw [hst, wScript_theta_0])
    wFrameBytes_4 (tr_input_trans ⟨203, by decide⟩)
    (tr_lookup_trans ⟨203, by decide⟩)
    (tr_lookup_trans ⟨204, by decide⟩)
    (tr_lookup_trans ⟨205, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem wStep_5 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨205, by decide⟩) 5 = some (transDig ⟨208, by decide⟩) :=
  wStep_ord 5 wFrame_5
    (transDig ⟨205, by decide⟩) (transDig ⟨206, by decide⟩)
    (transDig ⟨207, by decide⟩) (transDig ⟨208, by decide⟩)
    ⟨206, by decide⟩ (by have hst : stageOf 5 = (.equality, 0) := rfl; rw [hst, wScript_equality_0])
    wFrameBytes_5 (tr_input_trans ⟨206, by decide⟩)
    (tr_lookup_trans ⟨206, by decide⟩)
    (tr_lookup_trans ⟨207, by decide⟩)
    (tr_lookup_trans ⟨208, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem wStep_6 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨208, by decide⟩) 6 = some (transDig ⟨211, by decide⟩) :=
  wStep_ord 6 wFrame_6
    (transDig ⟨208, by decide⟩) (transDig ⟨209, by decide⟩)
    (transDig ⟨210, by decide⟩) (transDig ⟨211, by decide⟩)
    ⟨209, by decide⟩ (by have hst : stageOf 6 = (.equality, 1) := rfl; rw [hst, wScript_equality_1])
    wFrameBytes_6 (tr_input_trans ⟨209, by decide⟩)
    (tr_lookup_trans ⟨209, by decide⟩)
    (tr_lookup_trans ⟨210, by decide⟩)
    (tr_lookup_trans ⟨211, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem wStep_7 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨211, by decide⟩) 7 = some (transDig ⟨214, by decide⟩) :=
  wStep_ord 7 wFrame_7
    (transDig ⟨211, by decide⟩) (transDig ⟨212, by decide⟩)
    (transDig ⟨213, by decide⟩) (transDig ⟨214, by decide⟩)
    ⟨212, by decide⟩ (by have hst : stageOf 7 = (.equality, 2) := rfl; rw [hst, wScript_equality_2])
    wFrameBytes_7 (tr_input_trans ⟨212, by decide⟩)
    (tr_lookup_trans ⟨212, by decide⟩)
    (tr_lookup_trans ⟨213, by decide⟩)
    (tr_lookup_trans ⟨214, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem wStep_8 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨214, by decide⟩) 8 = some (transDig ⟨217, by decide⟩) :=
  wStep_ord 8 wFrame_8
    (transDig ⟨214, by decide⟩) (transDig ⟨215, by decide⟩)
    (transDig ⟨216, by decide⟩) (transDig ⟨217, by decide⟩)
    ⟨215, by decide⟩ (by have hst : stageOf 8 = (.equality, 3) := rfl; rw [hst, wScript_equality_3])
    wFrameBytes_8 (tr_input_trans ⟨215, by decide⟩)
    (tr_lookup_trans ⟨215, by decide⟩)
    (tr_lookup_trans ⟨216, by decide⟩)
    (tr_lookup_trans ⟨217, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem wStep_9 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨217, by decide⟩) 9 = some (transDig ⟨220, by decide⟩) :=
  wStep_ord 9 wFrame_9
    (transDig ⟨217, by decide⟩) (transDig ⟨218, by decide⟩)
    (transDig ⟨219, by decide⟩) (transDig ⟨220, by decide⟩)
    ⟨218, by decide⟩ (by have hst : stageOf 9 = (.equality, 4) := rfl; rw [hst, wScript_equality_4])
    wFrameBytes_9 (tr_input_trans ⟨218, by decide⟩)
    (tr_lookup_trans ⟨218, by decide⟩)
    (tr_lookup_trans ⟨219, by decide⟩)
    (tr_lookup_trans ⟨220, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem wStep_10 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨220, by decide⟩) 10 = some (transDig ⟨223, by decide⟩) :=
  wStep_ord 10 wFrame_10
    (transDig ⟨220, by decide⟩) (transDig ⟨221, by decide⟩)
    (transDig ⟨222, by decide⟩) (transDig ⟨223, by decide⟩)
    ⟨221, by decide⟩ (by have hst : stageOf 10 = (.equality, 5) := rfl; rw [hst, wScript_equality_5])
    wFrameBytes_10 (tr_input_trans ⟨221, by decide⟩)
    (tr_lookup_trans ⟨221, by decide⟩)
    (tr_lookup_trans ⟨222, by decide⟩)
    (tr_lookup_trans ⟨223, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem wStep_11 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨223, by decide⟩) 11 = some (transDig ⟨226, by decide⟩) :=
  wStep_ord 11 wFrame_11
    (transDig ⟨223, by decide⟩) (transDig ⟨224, by decide⟩)
    (transDig ⟨225, by decide⟩) (transDig ⟨226, by decide⟩)
    ⟨224, by decide⟩ (by have hst : stageOf 11 = (.equality, 6) := rfl; rw [hst, wScript_equality_6])
    wFrameBytes_11 (tr_input_trans ⟨224, by decide⟩)
    (tr_lookup_trans ⟨224, by decide⟩)
    (tr_lookup_trans ⟨225, by decide⟩)
    (tr_lookup_trans ⟨226, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem wStep_12 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨226, by decide⟩) 12 = some (transDig ⟨229, by decide⟩) :=
  wStep_ord 12 wFrame_12
    (transDig ⟨226, by decide⟩) (transDig ⟨227, by decide⟩)
    (transDig ⟨228, by decide⟩) (transDig ⟨229, by decide⟩)
    ⟨227, by decide⟩ (by have hst : stageOf 12 = (.equality, 7) := rfl; rw [hst, wScript_equality_7])
    wFrameBytes_12 (tr_input_trans ⟨227, by decide⟩)
    (tr_lookup_trans ⟨227, by decide⟩)
    (tr_lookup_trans ⟨228, by decide⟩)
    (tr_lookup_trans ⟨229, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem wStep_13 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨229, by decide⟩) 13 = some (transDig ⟨232, by decide⟩) :=
  wStep_ord 13 wFrame_13
    (transDig ⟨229, by decide⟩) (transDig ⟨230, by decide⟩)
    (transDig ⟨231, by decide⟩) (transDig ⟨232, by decide⟩)
    ⟨230, by decide⟩ (by have hst : stageOf 13 = (.equality, 8) := rfl; rw [hst, wScript_equality_8])
    wFrameBytes_13 (tr_input_trans ⟨230, by decide⟩)
    (tr_lookup_trans ⟨230, by decide⟩)
    (tr_lookup_trans ⟨231, by decide⟩)
    (tr_lookup_trans ⟨232, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem wStep_14 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨232, by decide⟩) 14 = some (transDig ⟨235, by decide⟩) :=
  wStep_ord 14 wFrame_14
    (transDig ⟨232, by decide⟩) (transDig ⟨233, by decide⟩)
    (transDig ⟨234, by decide⟩) (transDig ⟨235, by decide⟩)
    ⟨233, by decide⟩ (by have hst : stageOf 14 = (.equality, 9) := rfl; rw [hst, wScript_equality_9])
    wFrameBytes_14 (tr_input_trans ⟨233, by decide⟩)
    (tr_lookup_trans ⟨233, by decide⟩)
    (tr_lookup_trans ⟨234, by decide⟩)
    (tr_lookup_trans ⟨235, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem wStep_15 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨235, by decide⟩) 15 = some (transDig ⟨238, by decide⟩) :=
  wStep_ord 15 wFrame_15
    (transDig ⟨235, by decide⟩) (transDig ⟨236, by decide⟩)
    (transDig ⟨237, by decide⟩) (transDig ⟨238, by decide⟩)
    ⟨236, by decide⟩ (by have hst : stageOf 15 = (.mu, 0) := rfl; rw [hst, wScript_mu_0])
    wFrameBytes_15 (tr_input_trans ⟨236, by decide⟩)
    (tr_lookup_trans ⟨236, by decide⟩)
    (tr_lookup_trans ⟨237, by decide⟩)
    (tr_lookup_trans ⟨238, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem wStep_16 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨238, by decide⟩) 16 = some (transDig ⟨241, by decide⟩) :=
  wStep_ord 16 wFrame_16
    (transDig ⟨238, by decide⟩) (transDig ⟨239, by decide⟩)
    (transDig ⟨240, by decide⟩) (transDig ⟨241, by decide⟩)
    ⟨239, by decide⟩ (by have hst : stageOf 16 = (.eta, 0) := rfl; rw [hst, wScript_eta_0])
    wFrameBytes_16 (tr_input_trans ⟨239, by decide⟩)
    (tr_lookup_trans ⟨239, by decide⟩)
    (tr_lookup_trans ⟨240, by decide⟩)
    (tr_lookup_trans ⟨241, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem wStep_17 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨241, by decide⟩) 17 = some (transDig ⟨244, by decide⟩) :=
  wStep_ord 17 wFrame_17
    (transDig ⟨241, by decide⟩) (transDig ⟨242, by decide⟩)
    (transDig ⟨243, by decide⟩) (transDig ⟨244, by decide⟩)
    ⟨242, by decide⟩ (by have hst : stageOf 17 = (.masked, 0) := rfl; rw [hst, wScript_masked_0])
    wFrameBytes_17 (tr_input_trans ⟨242, by decide⟩)
    (tr_lookup_trans ⟨242, by decide⟩)
    (tr_lookup_trans ⟨243, by decide⟩)
    (tr_lookup_trans ⟨244, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem wStep_18 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨244, by decide⟩) 18 = some (transDig ⟨247, by decide⟩) :=
  wStep_ord 18 wFrame_18
    (transDig ⟨244, by decide⟩) (transDig ⟨245, by decide⟩)
    (transDig ⟨246, by decide⟩) (transDig ⟨247, by decide⟩)
    ⟨245, by decide⟩ (by have hst : stageOf 18 = (.masked, 1) := rfl; rw [hst, wScript_masked_1])
    wFrameBytes_18 (tr_input_trans ⟨245, by decide⟩)
    (tr_lookup_trans ⟨245, by decide⟩)
    (tr_lookup_trans ⟨246, by decide⟩)
    (tr_lookup_trans ⟨247, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem wStep_19 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨247, by decide⟩) 19 = some (transDig ⟨250, by decide⟩) :=
  wStep_ord 19 wFrame_19
    (transDig ⟨247, by decide⟩) (transDig ⟨248, by decide⟩)
    (transDig ⟨249, by decide⟩) (transDig ⟨250, by decide⟩)
    ⟨248, by decide⟩ (by have hst : stageOf 19 = (.masked, 2) := rfl; rw [hst, wScript_masked_2])
    wFrameBytes_19 (tr_input_trans ⟨248, by decide⟩)
    (tr_lookup_trans ⟨248, by decide⟩)
    (tr_lookup_trans ⟨249, by decide⟩)
    (tr_lookup_trans ⟨250, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem wStep_20 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨250, by decide⟩) 20 = some (transDig ⟨253, by decide⟩) :=
  wStep_ord 20 wFrame_20
    (transDig ⟨250, by decide⟩) (transDig ⟨251, by decide⟩)
    (transDig ⟨252, by decide⟩) (transDig ⟨253, by decide⟩)
    ⟨251, by decide⟩ (by have hst : stageOf 20 = (.masked, 3) := rfl; rw [hst, wScript_masked_3])
    wFrameBytes_20 (tr_input_trans ⟨251, by decide⟩)
    (tr_lookup_trans ⟨251, by decide⟩)
    (tr_lookup_trans ⟨252, by decide⟩)
    (tr_lookup_trans ⟨253, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem wStep_21 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨253, by decide⟩) 21 = some (transDig ⟨256, by decide⟩) :=
  wStep_ord 21 wFrame_21
    (transDig ⟨253, by decide⟩) (transDig ⟨254, by decide⟩)
    (transDig ⟨255, by decide⟩) (transDig ⟨256, by decide⟩)
    ⟨254, by decide⟩ (by have hst : stageOf 21 = (.masked, 4) := rfl; rw [hst, wScript_masked_4])
    wFrameBytes_21 (tr_input_trans ⟨254, by decide⟩)
    (tr_lookup_trans ⟨254, by decide⟩)
    (tr_lookup_trans ⟨255, by decide⟩)
    (tr_lookup_trans ⟨256, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem wStep_22 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨256, by decide⟩) 22 = some (transDig ⟨259, by decide⟩) :=
  wStep_ord 22 wFrame_22
    (transDig ⟨256, by decide⟩) (transDig ⟨257, by decide⟩)
    (transDig ⟨258, by decide⟩) (transDig ⟨259, by decide⟩)
    ⟨257, by decide⟩ (by have hst : stageOf 22 = (.masked, 5) := rfl; rw [hst, wScript_masked_5])
    wFrameBytes_22 (tr_input_trans ⟨257, by decide⟩)
    (tr_lookup_trans ⟨257, by decide⟩)
    (tr_lookup_trans ⟨258, by decide⟩)
    (tr_lookup_trans ⟨259, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem wStep_23 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨259, by decide⟩) 23 = some (transDig ⟨262, by decide⟩) :=
  wStep_ord 23 wFrame_23
    (transDig ⟨259, by decide⟩) (transDig ⟨260, by decide⟩)
    (transDig ⟨261, by decide⟩) (transDig ⟨262, by decide⟩)
    ⟨260, by decide⟩ (by have hst : stageOf 23 = (.masked, 6) := rfl; rw [hst, wScript_masked_6])
    wFrameBytes_23 (tr_input_trans ⟨260, by decide⟩)
    (tr_lookup_trans ⟨260, by decide⟩)
    (tr_lookup_trans ⟨261, by decide⟩)
    (tr_lookup_trans ⟨262, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem wStep_24 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨262, by decide⟩) 24 = some (transDig ⟨265, by decide⟩) :=
  wStep_ord 24 wFrame_24
    (transDig ⟨262, by decide⟩) (transDig ⟨263, by decide⟩)
    (transDig ⟨264, by decide⟩) (transDig ⟨265, by decide⟩)
    ⟨263, by decide⟩ (by have hst : stageOf 24 = (.masked, 7) := rfl; rw [hst, wScript_masked_7])
    wFrameBytes_24 (tr_input_trans ⟨263, by decide⟩)
    (tr_lookup_trans ⟨263, by decide⟩)
    (tr_lookup_trans ⟨264, by decide⟩)
    (tr_lookup_trans ⟨265, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem wStep_25 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨265, by decide⟩) 25 = some (transDig ⟨268, by decide⟩) :=
  wStep_ord 25 wFrame_25
    (transDig ⟨265, by decide⟩) (transDig ⟨266, by decide⟩)
    (transDig ⟨267, by decide⟩) (transDig ⟨268, by decide⟩)
    ⟨266, by decide⟩ (by have hst : stageOf 25 = (.masked, 8) := rfl; rw [hst, wScript_masked_8])
    wFrameBytes_25 (tr_input_trans ⟨266, by decide⟩)
    (tr_lookup_trans ⟨266, by decide⟩)
    (tr_lookup_trans ⟨267, by decide⟩)
    (tr_lookup_trans ⟨268, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem wStep_26 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨268, by decide⟩) 26 = some (transDig ⟨271, by decide⟩) :=
  wStep_ord 26 wFrame_26
    (transDig ⟨268, by decide⟩) (transDig ⟨269, by decide⟩)
    (transDig ⟨270, by decide⟩) (transDig ⟨271, by decide⟩)
    ⟨269, by decide⟩ (by have hst : stageOf 26 = (.masked, 9) := rfl; rw [hst, wScript_masked_9])
    wFrameBytes_26 (tr_input_trans ⟨269, by decide⟩)
    (tr_lookup_trans ⟨269, by decide⟩)
    (tr_lookup_trans ⟨270, by decide⟩)
    (tr_lookup_trans ⟨271, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem wStep_27 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨271, by decide⟩) 27 = some (transDig ⟨277, by decide⟩) :=
  wStep_27_aux wFrame_27 (transDig ⟨271, by decide⟩) (transDig ⟨272, by decide⟩)
    (transDig ⟨276, by decide⟩) (transDig ⟨277, by decide⟩)
    ⟨272, by decide⟩ (by rw [wScript_ood_0]) wFrameBytes_27
    (tr_input_trans ⟨272, by decide⟩) (tr_lookup_trans ⟨272, by decide⟩)
    (by
      intro i n hn
      have hn0 : n = 0 := by omega
      subst hn0
      fin_cases i
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨273, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨274, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨275, by decide⟩))
    (tr_lookup_trans ⟨276, by decide⟩) (tr_lookup_trans ⟨277, by decide⟩)

private theorem wStep_30 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨277, by decide⟩) 30 = some (transDig ⟨337, by decide⟩) :=
  wStep_30_aux wFrame_30 (transDig ⟨277, by decide⟩) (transDig ⟨278, by decide⟩)
    (transDig ⟨337, by decide⟩)
    ⟨278, by decide⟩ (by rw [wScript_affineBatch_0]) wFrameBytes_30
    (tr_input_trans ⟨278, by decide⟩) (tr_lookup_trans ⟨278, by decide⟩)
    (by
      intro ⟨iv, hiv⟩ ⟨jv, hjv⟩; dsimp only; interval_cases iv <;> interval_cases jv
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨279, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨280, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨281, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨282, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨283, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨284, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨285, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨286, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨287, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨288, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨289, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨290, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨291, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨292, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨293, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨294, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨295, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨296, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨297, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨298, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨299, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨300, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨301, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨302, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨303, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨304, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨305, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨306, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨307, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨308, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨309, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨310, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨311, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨312, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨313, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨314, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨315, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨316, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨317, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨318, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨319, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨320, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨321, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨322, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨323, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨324, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨325, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨326, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨327, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨328, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨329, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨330, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨331, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨332, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨333, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨334, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨335, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨336, by decide⟩))
    (tr_lookup_trans ⟨337, by decide⟩)

private theorem wStep_31 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨337, by decide⟩) 31 = some (transDig ⟨340, by decide⟩) :=
  wStep_ord 31 wFrame_31
    (transDig ⟨337, by decide⟩) (transDig ⟨338, by decide⟩)
    (transDig ⟨339, by decide⟩) (transDig ⟨340, by decide⟩)
    ⟨338, by decide⟩ (by have hst : stageOf 31 = (.kappa, 0) := rfl; rw [hst, wScript_kappa_0])
    wFrameBytes_31 (tr_input_trans ⟨338, by decide⟩)
    (tr_lookup_trans ⟨338, by decide⟩)
    (tr_lookup_trans ⟨339, by decide⟩)
    (tr_lookup_trans ⟨340, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem wStep_32 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨340, by decide⟩) 32 = some (transDig ⟨344, by decide⟩) :=
  wStep_3233_aux 32 (by decide) wFrame_32 (transDig ⟨340, by decide⟩) (transDig ⟨341, by decide⟩)
    (transDig ⟨344, by decide⟩)
    ⟨341, by decide⟩ (by have hst : stageOf 32 = (.fold₀, 0) := rfl; rw [hst, wScript_fold₀_0]) wFrameBytes_32
    (tr_input_trans ⟨341, by decide⟩) (tr_lookup_trans ⟨341, by decide⟩)
    (by
      intro j; fin_cases j
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨342, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨343, by decide⟩))
    (tr_lookup_trans ⟨344, by decide⟩)

private theorem wStep_33 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨344, by decide⟩) 33 = some (transDig ⟨348, by decide⟩) :=
  wStep_3233_aux 33 (by decide) wFrame_33 (transDig ⟨344, by decide⟩) (transDig ⟨345, by decide⟩)
    (transDig ⟨348, by decide⟩)
    ⟨345, by decide⟩ (by have hst : stageOf 33 = (.fold₁, 0) := rfl; rw [hst, wScript_fold₁_0]) wFrameBytes_33
    (tr_input_trans ⟨345, by decide⟩) (tr_lookup_trans ⟨345, by decide⟩)
    (by
      intro j; fin_cases j
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨346, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨347, by decide⟩))
    (tr_lookup_trans ⟨348, by decide⟩)

private theorem wStep_34 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨348, by decide⟩) 34 = some (transDig ⟨355, by decide⟩) := by
  unfold Sequential.step
  rw [wFrameBytes_34]
  dsimp only [Option.bind_eq_bind, Option.bind_some]
  have hst : stageOf 34 = (.queries, 0) := rfl
  rw [hst, wScript_queries_0]
  dsimp only
  have hin : input tr (⟨349, by decide⟩ : Fin 2535) = octets (transDig ⟨348, by decide⟩) ++ wFrame_34 :=
    tr_input_trans ⟨349, by decide⟩
  have hlk : tr.lookup (octets (transDig ⟨348, by decide⟩) ++ wFrame_34) = some (transDig ⟨349, by decide⟩) :=
    tr_lookup_trans ⟨349, by decide⟩
  rw [hin]
  simp only [guard, ↓reduceIte, pure, Option.bind_some, hlk]
  unfold squeezeRow
  rw [ite_eq_left rfl]
  dsimp only
  have hp0 : presentHash tr (transDig ⟨349, by decide⟩) [1] = true := by
    unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨350, by decide⟩)
  have ha0 : advance tr (transDig ⟨349, by decide⟩) [2] = some (transDig ⟨351, by decide⟩) :=
    tr_lookup_trans ⟨351, by decide⟩
  have hp1 : presentHash tr (transDig ⟨351, by decide⟩) [1] = true := by
    unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨352, by decide⟩)
  have ha1 : advance tr (transDig ⟨351, by decide⟩) [2] = some (transDig ⟨353, by decide⟩) :=
    tr_lookup_trans ⟨353, by decide⟩
  have hp2 : presentHash tr (transDig ⟨353, by decide⟩) [1] = true := by
    unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨354, by decide⟩)
  have ha2 : advance tr (transDig ⟨353, by decide⟩) [2] = some (transDig ⟨355, by decide⟩) :=
    tr_lookup_trans ⟨355, by decide⟩
  simp only [scanBlocks, hp0, ha0, hp1, ha1, hp2, ha2, guard, ↓reduceIte, pure, Option.bind_eq_bind, Option.bind_some]

private theorem wStep_35 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨355, by decide⟩) 35 = some (transDig ⟨358, by decide⟩) :=
  wStep_ord 35 wFrame_35
    (transDig ⟨355, by decide⟩) (transDig ⟨356, by decide⟩)
    (transDig ⟨357, by decide⟩) (transDig ⟨358, by decide⟩)
    ⟨356, by decide⟩ (by have hst : stageOf 35 = (.residual, 0) := rfl; rw [hst, wScript_residual_0])
    wFrameBytes_35 (tr_input_trans ⟨356, by decide⟩)
    (tr_lookup_trans ⟨356, by decide⟩)
    (tr_lookup_trans ⟨357, by decide⟩)
    (tr_lookup_trans ⟨358, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem wStep_49 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨358, by decide⟩) 49 = some (transDig ⟨361, by decide⟩) :=
  wStep_ord 49 wFrame_49
    (transDig ⟨358, by decide⟩) (transDig ⟨359, by decide⟩)
    (transDig ⟨360, by decide⟩) (transDig ⟨361, by decide⟩)
    ⟨359, by decide⟩ (by have hst : stageOf 49 = (.finalBatch, 0) := rfl; rw [hst, wScript_finalBatch_0])
    wFrameBytes_49 (tr_input_trans ⟨359, by decide⟩)
    (tr_lookup_trans ⟨359, by decide⟩)
    (tr_lookup_trans ⟨360, by decide⟩)
    (tr_lookup_trans ⟨361, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem wStep_50 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨361, by decide⟩) 50 = some (transDig ⟨364, by decide⟩) :=
  wStep_ord 50 wFrame_50
    (transDig ⟨361, by decide⟩) (transDig ⟨362, by decide⟩)
    (transDig ⟨363, by decide⟩) (transDig ⟨364, by decide⟩)
    ⟨362, by decide⟩ (by have hst : stageOf 50 = (.finalRounds, 0) := rfl; rw [hst, wScript_finalRounds_0])
    wFrameBytes_50 (tr_input_trans ⟨362, by decide⟩)
    (tr_lookup_trans ⟨362, by decide⟩)
    (tr_lookup_trans ⟨363, by decide⟩)
    (tr_lookup_trans ⟨364, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem wStep_51 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨364, by decide⟩) 51 = some (transDig ⟨367, by decide⟩) :=
  wStep_ord 51 wFrame_51
    (transDig ⟨364, by decide⟩) (transDig ⟨365, by decide⟩)
    (transDig ⟨366, by decide⟩) (transDig ⟨367, by decide⟩)
    ⟨365, by decide⟩ (by have hst : stageOf 51 = (.finalRounds, 1) := rfl; rw [hst, wScript_finalRounds_1])
    wFrameBytes_51 (tr_input_trans ⟨365, by decide⟩)
    (tr_lookup_trans ⟨365, by decide⟩)
    (tr_lookup_trans ⟨366, by decide⟩)
    (tr_lookup_trans ⟨367, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem wStep_52 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨367, by decide⟩) 52 = some (transDig ⟨370, by decide⟩) :=
  wStep_ord 52 wFrame_52
    (transDig ⟨367, by decide⟩) (transDig ⟨368, by decide⟩)
    (transDig ⟨369, by decide⟩) (transDig ⟨370, by decide⟩)
    ⟨368, by decide⟩ (by have hst : stageOf 52 = (.finalRounds, 2) := rfl; rw [hst, wScript_finalRounds_2])
    wFrameBytes_52 (tr_input_trans ⟨368, by decide⟩)
    (tr_lookup_trans ⟨368, by decide⟩)
    (tr_lookup_trans ⟨369, by decide⟩)
    (tr_lookup_trans ⟨370, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem wStep_53 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨370, by decide⟩) 53 = some (transDig ⟨373, by decide⟩) :=
  wStep_ord 53 wFrame_53
    (transDig ⟨370, by decide⟩) (transDig ⟨371, by decide⟩)
    (transDig ⟨372, by decide⟩) (transDig ⟨373, by decide⟩)
    ⟨371, by decide⟩ (by have hst : stageOf 53 = (.finalRounds, 3) := rfl; rw [hst, wScript_finalRounds_3])
    wFrameBytes_53 (tr_input_trans ⟨371, by decide⟩)
    (tr_lookup_trans ⟨371, by decide⟩)
    (tr_lookup_trans ⟨372, by decide⟩)
    (tr_lookup_trans ⟨373, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem wStep_54 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨373, by decide⟩) 54 = some (transDig ⟨376, by decide⟩) :=
  wStep_ord 54 wFrame_54
    (transDig ⟨373, by decide⟩) (transDig ⟨374, by decide⟩)
    (transDig ⟨375, by decide⟩) (transDig ⟨376, by decide⟩)
    ⟨374, by decide⟩ (by have hst : stageOf 54 = (.finalRounds, 4) := rfl; rw [hst, wScript_finalRounds_4])
    wFrameBytes_54 (tr_input_trans ⟨374, by decide⟩)
    (tr_lookup_trans ⟨374, by decide⟩)
    (tr_lookup_trans ⟨375, by decide⟩)
    (tr_lookup_trans ⟨376, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem wStep_55 :
    Sequential.step tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨376, by decide⟩) 55 = some (transDig ⟨379, by decide⟩) :=
  wStep_ord 55 wFrame_55
    (transDig ⟨376, by decide⟩) (transDig ⟨377, by decide⟩)
    (transDig ⟨378, by decide⟩) (transDig ⟨379, by decide⟩)
    ⟨377, by decide⟩ (by have hst : stageOf 55 = (.finalRounds, 5) := rfl; rw [hst, wScript_finalRounds_5])
    wFrameBytes_55 (tr_input_trans ⟨377, by decide⟩)
    (tr_lookup_trans ⟨377, by decide⟩)
    (tr_lookup_trans ⟨378, by decide⟩)
    (tr_lookup_trans ⟨379, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem wParseProof_of_steps (x claims pubBytes : Bytes) (r1 init fin : RO.Digest)
    (pos : Fin 2535) (b : Strict.Script 2535) (stops : Stops)
    (hlen : pubBytes.length = 2037) (hfmt : Sequential.format x)
    (hr1 : slice x 16 32 = octets r1)
    (hpos : (b .copy 0).pos = pos)
    (hin : input tr pos = header ++ pubBytes ++ octets r1)
    (hinit : tr.lookup (header ++ pubBytes ++ octets r1) = some init)
    (hfold : Sequential.rows.foldlM (Sequential.step tr b x claims stops) init = some fin) :
    parseProof tr b x claims stops pubBytes = some fin := by
  unfold parseProof
  have hcond : pubBytes.length = 2037 ∧ Sequential.format x := ⟨hlen, hfmt⟩
  simp only [hcond, guard, ↓reduceIte, pure, Option.bind_eq_bind, Option.bind_some,
    hr1, hpos, hin, hinit]
  exact hfold

theorem wParseProof :
    parseProof tr (Run.script wRecorded) wProof withdrawalClaims ⟨fun _ => 0, 2⟩
      (Run.publicBytes withdrawalPay withdrawalEnv) = some (transDig ⟨379, by decide⟩) := by
  rw [withdrawal_publicBytes_eq]
  refine wParseProof_of_steps wProof withdrawalClaims V2Model.D1Route.Linked.withdrawalStatement.data wRoot1
    (transDig ⟨190, by decide⟩) (transDig ⟨379, by decide⟩)
    ⟨190, by decide⟩ (Run.script wRecorded) ⟨fun _ => 0, 2⟩
    V2Model.D1Route.Linked.withdrawalStatement.size wFormat wRoot1_slice
    (by rw [wScript_copy_0]) (tr_input_trans ⟨190, by decide⟩)
    (tr_lookup_trans ⟨190, by decide⟩) ?_
  have hrows : Sequential.rows = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 32, 33, 34, 35, 49, 50, 51, 52, 53, 54, 55] := by decide
  rw [hrows]
  refine wFoldlM_cons _ _ _ _ _ _ wStep_0 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_1 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_2 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_3 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_4 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_5 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_6 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_7 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_8 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_9 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_10 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_11 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_12 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_13 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_14 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_15 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_16 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_17 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_18 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_19 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_20 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_21 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_22 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_23 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_24 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_25 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_26 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_27 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_30 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_31 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_32 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_33 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_34 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_35 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_49 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_50 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_51 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_52 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_53 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_54 ?_
  refine wFoldlM_cons _ _ _ _ _ _ wStep_55 ?_
  rfl

#print axioms wRecorded
#print axioms wParseProof
end V2Model.D1Replay
