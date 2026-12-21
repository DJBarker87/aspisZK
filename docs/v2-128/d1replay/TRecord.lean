import d1replay.RecordCore
import d1replay.Trace

/-!
# T producer schedule (`Steps`, `Recorded`, `script`, and `parseProof`)
-/

namespace V2Model.D1Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Concrete V2.Cost V2.Cost2
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096

private theorem tProdAt (i : Fin 380)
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

private theorem tFindSlot_ne (i j : Test) (k n : ℕ) (a : Fin 2535) (d r : RO.Digest)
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

private theorem tFindSlot_eq (i : Test) (k : ℕ) (a : Fin 2535) (d r : RO.Digest)
    (l : List (Fin 2535))
    (hk : Strict.key tr a = .ask i k (input tr a) d r) :
    findSlot tr i k (a :: l) = some ⟨a, d, r, l⟩ := by
  conv_lhs => unfold findSlot
  rw [hk]
  dsimp only
  rw [ite_eq_left ⟨rfl, rfl, rfl⟩]

def tLog_0 : List (Fin 2535) := []
def tLog_1 : List (Fin 2535) := ⟨0, by decide⟩ :: tLog_0
def tLog_2 : List (Fin 2535) := ⟨1, by decide⟩ :: tLog_1
def tLog_3 : List (Fin 2535) := ⟨3, by decide⟩ :: tLog_2
def tLog_4 : List (Fin 2535) := ⟨4, by decide⟩ :: tLog_3
def tLog_5 : List (Fin 2535) := ⟨6, by decide⟩ :: tLog_4
def tLog_6 : List (Fin 2535) := ⟨7, by decide⟩ :: tLog_5
def tLog_7 : List (Fin 2535) := ⟨9, by decide⟩ :: tLog_6
def tLog_8 : List (Fin 2535) := ⟨10, by decide⟩ :: tLog_7
def tLog_9 : List (Fin 2535) := ⟨12, by decide⟩ :: tLog_8
def tLog_10 : List (Fin 2535) := ⟨13, by decide⟩ :: tLog_9
def tLog_11 : List (Fin 2535) := ⟨15, by decide⟩ :: tLog_10
def tLog_12 : List (Fin 2535) := ⟨16, by decide⟩ :: tLog_11
def tLog_13 : List (Fin 2535) := ⟨18, by decide⟩ :: tLog_12
def tLog_14 : List (Fin 2535) := ⟨19, by decide⟩ :: tLog_13
def tLog_15 : List (Fin 2535) := ⟨21, by decide⟩ :: tLog_14
def tLog_16 : List (Fin 2535) := ⟨22, by decide⟩ :: tLog_15
def tLog_17 : List (Fin 2535) := ⟨24, by decide⟩ :: tLog_16
def tLog_18 : List (Fin 2535) := ⟨25, by decide⟩ :: tLog_17
def tLog_19 : List (Fin 2535) := ⟨27, by decide⟩ :: tLog_18
def tLog_20 : List (Fin 2535) := ⟨28, by decide⟩ :: tLog_19
def tLog_21 : List (Fin 2535) := ⟨30, by decide⟩ :: tLog_20
def tLog_22 : List (Fin 2535) := ⟨31, by decide⟩ :: tLog_21
def tLog_23 : List (Fin 2535) := ⟨33, by decide⟩ :: tLog_22
def tLog_24 : List (Fin 2535) := ⟨34, by decide⟩ :: tLog_23
def tLog_25 : List (Fin 2535) := ⟨36, by decide⟩ :: tLog_24
def tLog_26 : List (Fin 2535) := ⟨37, by decide⟩ :: tLog_25
def tLog_27 : List (Fin 2535) := ⟨39, by decide⟩ :: tLog_26
def tLog_28 : List (Fin 2535) := ⟨40, by decide⟩ :: tLog_27
def tLog_29 : List (Fin 2535) := ⟨42, by decide⟩ :: tLog_28
def tLog_30 : List (Fin 2535) := ⟨43, by decide⟩ :: tLog_29
def tLog_31 : List (Fin 2535) := ⟨45, by decide⟩ :: tLog_30
def tLog_32 : List (Fin 2535) := ⟨46, by decide⟩ :: tLog_31
def tLog_33 : List (Fin 2535) := ⟨48, by decide⟩ :: tLog_32
def tLog_34 : List (Fin 2535) := ⟨49, by decide⟩ :: tLog_33
def tLog_35 : List (Fin 2535) := ⟨51, by decide⟩ :: tLog_34
def tLog_36 : List (Fin 2535) := ⟨52, by decide⟩ :: tLog_35
def tLog_37 : List (Fin 2535) := ⟨54, by decide⟩ :: tLog_36
def tLog_38 : List (Fin 2535) := ⟨55, by decide⟩ :: tLog_37
def tLog_39 : List (Fin 2535) := ⟨57, by decide⟩ :: tLog_38
def tLog_40 : List (Fin 2535) := ⟨58, by decide⟩ :: tLog_39
def tLog_41 : List (Fin 2535) := ⟨60, by decide⟩ :: tLog_40
def tLog_42 : List (Fin 2535) := ⟨61, by decide⟩ :: tLog_41
def tLog_43 : List (Fin 2535) := ⟨63, by decide⟩ :: tLog_42
def tLog_44 : List (Fin 2535) := ⟨64, by decide⟩ :: tLog_43
def tLog_45 : List (Fin 2535) := ⟨66, by decide⟩ :: tLog_44
def tLog_46 : List (Fin 2535) := ⟨67, by decide⟩ :: tLog_45
def tLog_47 : List (Fin 2535) := ⟨69, by decide⟩ :: tLog_46
def tLog_48 : List (Fin 2535) := ⟨70, by decide⟩ :: tLog_47
def tLog_49 : List (Fin 2535) := ⟨72, by decide⟩ :: tLog_48
def tLog_50 : List (Fin 2535) := ⟨73, by decide⟩ :: tLog_49
def tLog_51 : List (Fin 2535) := ⟨75, by decide⟩ :: tLog_50
def tLog_52 : List (Fin 2535) := ⟨76, by decide⟩ :: tLog_51
def tLog_53 : List (Fin 2535) := ⟨78, by decide⟩ :: tLog_52
def tLog_54 : List (Fin 2535) := ⟨79, by decide⟩ :: tLog_53
def tLog_55 : List (Fin 2535) := ⟨81, by decide⟩ :: tLog_54
def tLog_56 : List (Fin 2535) := ⟨82, by decide⟩ :: tLog_55
def tLog_57 : List (Fin 2535) := ⟨86, by decide⟩ :: tLog_56
def tLog_58 : List (Fin 2535) := ⟨87, by decide⟩ :: tLog_57
def tLog_59 : List (Fin 2535) := ⟨88, by decide⟩ :: tLog_58
def tLog_60 : List (Fin 2535) := ⟨147, by decide⟩ :: tLog_59
def tLog_61 : List (Fin 2535) := ⟨148, by decide⟩ :: tLog_60
def tLog_62 : List (Fin 2535) := ⟨150, by decide⟩ :: tLog_61
def tLog_63 : List (Fin 2535) := ⟨151, by decide⟩ :: tLog_62
def tLog_64 : List (Fin 2535) := ⟨154, by decide⟩ :: tLog_63
def tLog_65 : List (Fin 2535) := ⟨155, by decide⟩ :: tLog_64
def tLog_66 : List (Fin 2535) := ⟨158, by decide⟩ :: tLog_65
def tLog_67 : List (Fin 2535) := ⟨159, by decide⟩ :: tLog_66
def tLog_68 : List (Fin 2535) := ⟨161, by decide⟩ :: tLog_67
def tLog_69 : List (Fin 2535) := ⟨163, by decide⟩ :: tLog_68
def tLog_70 : List (Fin 2535) := ⟨165, by decide⟩ :: tLog_69
def tLog_71 : List (Fin 2535) := ⟨166, by decide⟩ :: tLog_70
def tLog_72 : List (Fin 2535) := ⟨168, by decide⟩ :: tLog_71
def tLog_73 : List (Fin 2535) := ⟨169, by decide⟩ :: tLog_72
def tLog_74 : List (Fin 2535) := ⟨171, by decide⟩ :: tLog_73
def tLog_75 : List (Fin 2535) := ⟨172, by decide⟩ :: tLog_74
def tLog_76 : List (Fin 2535) := ⟨174, by decide⟩ :: tLog_75
def tLog_77 : List (Fin 2535) := ⟨175, by decide⟩ :: tLog_76
def tLog_78 : List (Fin 2535) := ⟨177, by decide⟩ :: tLog_77
def tLog_79 : List (Fin 2535) := ⟨178, by decide⟩ :: tLog_78
def tLog_80 : List (Fin 2535) := ⟨180, by decide⟩ :: tLog_79
def tLog_81 : List (Fin 2535) := ⟨181, by decide⟩ :: tLog_80
def tLog_82 : List (Fin 2535) := ⟨183, by decide⟩ :: tLog_81
def tLog_83 : List (Fin 2535) := ⟨184, by decide⟩ :: tLog_82
def tLog_84 : List (Fin 2535) := ⟨186, by decide⟩ :: tLog_83
def tLog_85 : List (Fin 2535) := ⟨187, by decide⟩ :: tLog_84
def tLog_86 : List (Fin 2535) := ⟨189, by decide⟩ :: tLog_85
abbrev tLog : List (Fin 2535) := tLog_86

theorem tKey_0 : Strict.key tr (⟨0, by decide⟩ : Fin 2535) = .ask .copy 0 (input tr (⟨0, by decide⟩ : Fin 2535)) 0 tRoot1 := by
  rw [Strict.key, tr_input_trans ⟨0, by decide⟩]
  exact parse_init V2Model.D1Route.Linked.transferStatement.data tRoot1 V2Model.D1Route.Linked.transferStatement.size
private theorem tProd_0 : producerAt v2EquivF_comp tr (⟨0, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨0, by decide⟩ (Or.inr ?_)
  change (header ++ V2Model.D1Route.Linked.transferStatement.data ++ octets tRoot1).length > 35
  rw [List.length_append, List.length_append, V2Model.D1Route.Linked.transferStatement.size, octets_len]; decide
theorem tKey_1 : Strict.key tr (⟨1, by decide⟩ : Fin 2535) = .ask .copy 1 (input tr (⟨1, by decide⟩ : Fin 2535)) (transDig ⟨0, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨1, by decide⟩]
  have hlen : (octets (transDig ⟨0, by decide⟩) ++ ([(0 : UInt8), (160 + 0).toUInt8] ++ ([(0 : UInt8)] ++ le32 0) ++ tBody_0)).length = 39 := by
    change (octets (transDig ⟨0, by decide⟩) ++ tFrame_0).length = _
    rw [List.length_append, octets_len, tFrame_len_0]
  exact parse_framed_other (transDig ⟨0, by decide⟩) 0 [0] tBody_0 0
    (by decide) rfl (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem tProd_1 : producerAt v2EquivF_comp tr (⟨1, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨1, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨0, by decide⟩) ++ tFrame_0).length > 35
  rw [List.length_append, octets_len, tFrame_len_0]; decide
theorem tKey_2 : Strict.key tr (⟨3, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨3, by decide⟩ : Fin 2535)) (transDig ⟨1, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨3, by decide⟩]
  exact parse_short (transDig ⟨1, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_2 : producerAt v2EquivF_comp tr (⟨3, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨3, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨1, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_3 : Strict.key tr (⟨4, by decide⟩ : Fin 2535) = .ask .copy 2 (input tr (⟨4, by decide⟩ : Fin 2535)) (transDig ⟨3, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨4, by decide⟩]
  have hlen : (octets (transDig ⟨3, by decide⟩) ++ ([(0 : UInt8), (160 + 1).toUInt8] ++ ([(0 : UInt8)] ++ le32 0) ++ tBody_1)).length = 39 := by
    change (octets (transDig ⟨3, by decide⟩) ++ tFrame_1).length = _
    rw [List.length_append, octets_len, tFrame_len_1]
  exact parse_framed_other (transDig ⟨3, by decide⟩) 1 [0] tBody_1 0
    (by decide) rfl (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem tProd_3 : producerAt v2EquivF_comp tr (⟨4, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨4, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨3, by decide⟩) ++ tFrame_1).length > 35
  rw [List.length_append, octets_len, tFrame_len_1]; decide
theorem tKey_4 : Strict.key tr (⟨6, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨6, by decide⟩ : Fin 2535)) (transDig ⟨4, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨6, by decide⟩]
  exact parse_short (transDig ⟨4, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_4 : producerAt v2EquivF_comp tr (⟨6, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨6, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨4, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_5 : Strict.key tr (⟨7, by decide⟩ : Fin 2535) = .ask .copy 3 (input tr (⟨7, by decide⟩ : Fin 2535)) (transDig ⟨6, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨7, by decide⟩]
  have hlen : (octets (transDig ⟨6, by decide⟩) ++ ([(0 : UInt8), (160 + 2).toUInt8] ++ ([(0 : UInt8)] ++ le32 0) ++ tBody_2)).length = 39 := by
    change (octets (transDig ⟨6, by decide⟩) ++ tFrame_2).length = _
    rw [List.length_append, octets_len, tFrame_len_2]
  exact parse_framed_other (transDig ⟨6, by decide⟩) 2 [0] tBody_2 0
    (by decide) rfl (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem tProd_5 : producerAt v2EquivF_comp tr (⟨7, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨7, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨6, by decide⟩) ++ tFrame_2).length > 35
  rw [List.length_append, octets_len, tFrame_len_2]; decide
theorem tKey_6 : Strict.key tr (⟨9, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨9, by decide⟩ : Fin 2535)) (transDig ⟨7, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨9, by decide⟩]
  exact parse_short (transDig ⟨7, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_6 : producerAt v2EquivF_comp tr (⟨9, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨9, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨7, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_7 : Strict.key tr (⟨10, by decide⟩ : Fin 2535) = .ask .copy 4 (input tr (⟨10, by decide⟩ : Fin 2535)) (transDig ⟨9, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨10, by decide⟩]
  have hlen : (octets (transDig ⟨9, by decide⟩) ++ ([(0 : UInt8), (160 + 3).toUInt8] ++ ([(0 : UInt8)] ++ le32 0) ++ tBody_3)).length = 39 := by
    change (octets (transDig ⟨9, by decide⟩) ++ tFrame_3).length = _
    rw [List.length_append, octets_len, tFrame_len_3]
  exact parse_framed_other (transDig ⟨9, by decide⟩) 3 [0] tBody_3 0
    (by decide) rfl (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem tProd_7 : producerAt v2EquivF_comp tr (⟨10, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨10, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨9, by decide⟩) ++ tFrame_3).length > 35
  rw [List.length_append, octets_len, tFrame_len_3]; decide
theorem tKey_8 : Strict.key tr (⟨12, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨12, by decide⟩ : Fin 2535)) (transDig ⟨10, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨12, by decide⟩]
  exact parse_short (transDig ⟨10, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_8 : producerAt v2EquivF_comp tr (⟨12, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨12, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨10, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_9 : Strict.key tr (⟨13, by decide⟩ : Fin 2535) = .ask .theta 0 (input tr (⟨13, by decide⟩ : Fin 2535)) (transDig ⟨12, by decide⟩) tRoot2 := by
  rw [Strict.key, tr_input_trans ⟨13, by decide⟩]
  have hb4 : tBody_4 = octets tRoot2 := (octets_eq_packed tRoot2).symm
  change Exchange.parse (octets (transDig ⟨12, by decide⟩) ++ ([(0 : UInt8), (160 + 4).toUInt8] ++ ([(1 : UInt8)] ++ le32 32) ++ tBody_4)) = _
  rw [hb4]; exact parse_framed_4 (transDig ⟨12, by decide⟩) tRoot2
private theorem tProd_9 : producerAt v2EquivF_comp tr (⟨13, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨13, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨12, by decide⟩) ++ tFrame_4).length > 35
  rw [List.length_append, octets_len, tFrame_len_4]; decide
theorem tKey_10 : Strict.key tr (⟨15, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨15, by decide⟩ : Fin 2535)) (transDig ⟨13, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨15, by decide⟩]
  exact parse_short (transDig ⟨13, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_10 : producerAt v2EquivF_comp tr (⟨15, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨15, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨13, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_11 : Strict.key tr (⟨16, by decide⟩ : Fin 2535) = .ask .equality 0 (input tr (⟨16, by decide⟩ : Fin 2535)) (transDig ⟨15, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨16, by decide⟩]
  have hlen : (octets (transDig ⟨15, by decide⟩) ++ ([(0 : UInt8), (160 + 5).toUInt8] ++ ([(0 : UInt8)] ++ le32 0) ++ tBody_5)).length = 39 := by
    change (octets (transDig ⟨15, by decide⟩) ++ tFrame_5).length = _
    rw [List.length_append, octets_len, tFrame_len_5]
  exact parse_framed_other (transDig ⟨15, by decide⟩) 5 [0] tBody_5 0
    (by decide) rfl (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem tProd_11 : producerAt v2EquivF_comp tr (⟨16, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨16, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨15, by decide⟩) ++ tFrame_5).length > 35
  rw [List.length_append, octets_len, tFrame_len_5]; decide
theorem tKey_12 : Strict.key tr (⟨18, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨18, by decide⟩ : Fin 2535)) (transDig ⟨16, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨18, by decide⟩]
  exact parse_short (transDig ⟨16, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_12 : producerAt v2EquivF_comp tr (⟨18, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨18, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨16, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_13 : Strict.key tr (⟨19, by decide⟩ : Fin 2535) = .ask .equality 1 (input tr (⟨19, by decide⟩ : Fin 2535)) (transDig ⟨18, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨19, by decide⟩]
  have hlen : (octets (transDig ⟨18, by decide⟩) ++ ([(0 : UInt8), (160 + 6).toUInt8] ++ ([(0 : UInt8)] ++ le32 0) ++ tBody_6)).length = 39 := by
    change (octets (transDig ⟨18, by decide⟩) ++ tFrame_6).length = _
    rw [List.length_append, octets_len, tFrame_len_6]
  exact parse_framed_other (transDig ⟨18, by decide⟩) 6 [0] tBody_6 0
    (by decide) rfl (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem tProd_13 : producerAt v2EquivF_comp tr (⟨19, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨19, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨18, by decide⟩) ++ tFrame_6).length > 35
  rw [List.length_append, octets_len, tFrame_len_6]; decide
theorem tKey_14 : Strict.key tr (⟨21, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨21, by decide⟩ : Fin 2535)) (transDig ⟨19, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨21, by decide⟩]
  exact parse_short (transDig ⟨19, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_14 : producerAt v2EquivF_comp tr (⟨21, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨21, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨19, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_15 : Strict.key tr (⟨22, by decide⟩ : Fin 2535) = .ask .equality 2 (input tr (⟨22, by decide⟩ : Fin 2535)) (transDig ⟨21, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨22, by decide⟩]
  have hlen : (octets (transDig ⟨21, by decide⟩) ++ ([(0 : UInt8), (160 + 7).toUInt8] ++ ([(0 : UInt8)] ++ le32 0) ++ tBody_7)).length = 39 := by
    change (octets (transDig ⟨21, by decide⟩) ++ tFrame_7).length = _
    rw [List.length_append, octets_len, tFrame_len_7]
  exact parse_framed_other (transDig ⟨21, by decide⟩) 7 [0] tBody_7 0
    (by decide) rfl (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem tProd_15 : producerAt v2EquivF_comp tr (⟨22, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨22, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨21, by decide⟩) ++ tFrame_7).length > 35
  rw [List.length_append, octets_len, tFrame_len_7]; decide
theorem tKey_16 : Strict.key tr (⟨24, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨24, by decide⟩ : Fin 2535)) (transDig ⟨22, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨24, by decide⟩]
  exact parse_short (transDig ⟨22, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_16 : producerAt v2EquivF_comp tr (⟨24, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨24, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨22, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_17 : Strict.key tr (⟨25, by decide⟩ : Fin 2535) = .ask .equality 3 (input tr (⟨25, by decide⟩ : Fin 2535)) (transDig ⟨24, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨25, by decide⟩]
  have hlen : (octets (transDig ⟨24, by decide⟩) ++ ([(0 : UInt8), (160 + 8).toUInt8] ++ ([(0 : UInt8)] ++ le32 0) ++ tBody_8)).length = 39 := by
    change (octets (transDig ⟨24, by decide⟩) ++ tFrame_8).length = _
    rw [List.length_append, octets_len, tFrame_len_8]
  exact parse_framed_other (transDig ⟨24, by decide⟩) 8 [0] tBody_8 0
    (by decide) rfl (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem tProd_17 : producerAt v2EquivF_comp tr (⟨25, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨25, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨24, by decide⟩) ++ tFrame_8).length > 35
  rw [List.length_append, octets_len, tFrame_len_8]; decide
theorem tKey_18 : Strict.key tr (⟨27, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨27, by decide⟩ : Fin 2535)) (transDig ⟨25, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨27, by decide⟩]
  exact parse_short (transDig ⟨25, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_18 : producerAt v2EquivF_comp tr (⟨27, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨27, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨25, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_19 : Strict.key tr (⟨28, by decide⟩ : Fin 2535) = .ask .equality 4 (input tr (⟨28, by decide⟩ : Fin 2535)) (transDig ⟨27, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨28, by decide⟩]
  have hlen : (octets (transDig ⟨27, by decide⟩) ++ ([(0 : UInt8), (160 + 9).toUInt8] ++ ([(0 : UInt8)] ++ le32 0) ++ tBody_9)).length = 39 := by
    change (octets (transDig ⟨27, by decide⟩) ++ tFrame_9).length = _
    rw [List.length_append, octets_len, tFrame_len_9]
  exact parse_framed_other (transDig ⟨27, by decide⟩) 9 [0] tBody_9 0
    (by decide) rfl (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem tProd_19 : producerAt v2EquivF_comp tr (⟨28, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨28, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨27, by decide⟩) ++ tFrame_9).length > 35
  rw [List.length_append, octets_len, tFrame_len_9]; decide
theorem tKey_20 : Strict.key tr (⟨30, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨30, by decide⟩ : Fin 2535)) (transDig ⟨28, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨30, by decide⟩]
  exact parse_short (transDig ⟨28, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_20 : producerAt v2EquivF_comp tr (⟨30, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨30, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨28, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_21 : Strict.key tr (⟨31, by decide⟩ : Fin 2535) = .ask .equality 5 (input tr (⟨31, by decide⟩ : Fin 2535)) (transDig ⟨30, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨31, by decide⟩]
  have hlen : (octets (transDig ⟨30, by decide⟩) ++ ([(0 : UInt8), (160 + 10).toUInt8] ++ ([(0 : UInt8)] ++ le32 0) ++ tBody_10)).length = 39 := by
    change (octets (transDig ⟨30, by decide⟩) ++ tFrame_10).length = _
    rw [List.length_append, octets_len, tFrame_len_10]
  exact parse_framed_other (transDig ⟨30, by decide⟩) 10 [0] tBody_10 0
    (by decide) rfl (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem tProd_21 : producerAt v2EquivF_comp tr (⟨31, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨31, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨30, by decide⟩) ++ tFrame_10).length > 35
  rw [List.length_append, octets_len, tFrame_len_10]; decide
theorem tKey_22 : Strict.key tr (⟨33, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨33, by decide⟩ : Fin 2535)) (transDig ⟨31, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨33, by decide⟩]
  exact parse_short (transDig ⟨31, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_22 : producerAt v2EquivF_comp tr (⟨33, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨33, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨31, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_23 : Strict.key tr (⟨34, by decide⟩ : Fin 2535) = .ask .equality 6 (input tr (⟨34, by decide⟩ : Fin 2535)) (transDig ⟨33, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨34, by decide⟩]
  have hlen : (octets (transDig ⟨33, by decide⟩) ++ ([(0 : UInt8), (160 + 11).toUInt8] ++ ([(0 : UInt8)] ++ le32 0) ++ tBody_11)).length = 39 := by
    change (octets (transDig ⟨33, by decide⟩) ++ tFrame_11).length = _
    rw [List.length_append, octets_len, tFrame_len_11]
  exact parse_framed_other (transDig ⟨33, by decide⟩) 11 [0] tBody_11 0
    (by decide) rfl (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem tProd_23 : producerAt v2EquivF_comp tr (⟨34, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨34, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨33, by decide⟩) ++ tFrame_11).length > 35
  rw [List.length_append, octets_len, tFrame_len_11]; decide
theorem tKey_24 : Strict.key tr (⟨36, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨36, by decide⟩ : Fin 2535)) (transDig ⟨34, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨36, by decide⟩]
  exact parse_short (transDig ⟨34, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_24 : producerAt v2EquivF_comp tr (⟨36, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨36, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨34, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_25 : Strict.key tr (⟨37, by decide⟩ : Fin 2535) = .ask .equality 7 (input tr (⟨37, by decide⟩ : Fin 2535)) (transDig ⟨36, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨37, by decide⟩]
  have hlen : (octets (transDig ⟨36, by decide⟩) ++ ([(0 : UInt8), (160 + 12).toUInt8] ++ ([(0 : UInt8)] ++ le32 0) ++ tBody_12)).length = 39 := by
    change (octets (transDig ⟨36, by decide⟩) ++ tFrame_12).length = _
    rw [List.length_append, octets_len, tFrame_len_12]
  exact parse_framed_other (transDig ⟨36, by decide⟩) 12 [0] tBody_12 0
    (by decide) rfl (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem tProd_25 : producerAt v2EquivF_comp tr (⟨37, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨37, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨36, by decide⟩) ++ tFrame_12).length > 35
  rw [List.length_append, octets_len, tFrame_len_12]; decide
theorem tKey_26 : Strict.key tr (⟨39, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨39, by decide⟩ : Fin 2535)) (transDig ⟨37, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨39, by decide⟩]
  exact parse_short (transDig ⟨37, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_26 : producerAt v2EquivF_comp tr (⟨39, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨39, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨37, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_27 : Strict.key tr (⟨40, by decide⟩ : Fin 2535) = .ask .equality 8 (input tr (⟨40, by decide⟩ : Fin 2535)) (transDig ⟨39, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨40, by decide⟩]
  have hlen : (octets (transDig ⟨39, by decide⟩) ++ ([(0 : UInt8), (160 + 13).toUInt8] ++ ([(0 : UInt8)] ++ le32 0) ++ tBody_13)).length = 39 := by
    change (octets (transDig ⟨39, by decide⟩) ++ tFrame_13).length = _
    rw [List.length_append, octets_len, tFrame_len_13]
  exact parse_framed_other (transDig ⟨39, by decide⟩) 13 [0] tBody_13 0
    (by decide) rfl (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem tProd_27 : producerAt v2EquivF_comp tr (⟨40, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨40, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨39, by decide⟩) ++ tFrame_13).length > 35
  rw [List.length_append, octets_len, tFrame_len_13]; decide
theorem tKey_28 : Strict.key tr (⟨42, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨42, by decide⟩ : Fin 2535)) (transDig ⟨40, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨42, by decide⟩]
  exact parse_short (transDig ⟨40, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_28 : producerAt v2EquivF_comp tr (⟨42, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨42, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨40, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_29 : Strict.key tr (⟨43, by decide⟩ : Fin 2535) = .ask .equality 9 (input tr (⟨43, by decide⟩ : Fin 2535)) (transDig ⟨42, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨43, by decide⟩]
  have hlen : (octets (transDig ⟨42, by decide⟩) ++ ([(0 : UInt8), (160 + 14).toUInt8] ++ ([(0 : UInt8)] ++ le32 0) ++ tBody_14)).length = 39 := by
    change (octets (transDig ⟨42, by decide⟩) ++ tFrame_14).length = _
    rw [List.length_append, octets_len, tFrame_len_14]
  exact parse_framed_other (transDig ⟨42, by decide⟩) 14 [0] tBody_14 0
    (by decide) rfl (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem tProd_29 : producerAt v2EquivF_comp tr (⟨43, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨43, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨42, by decide⟩) ++ tFrame_14).length > 35
  rw [List.length_append, octets_len, tFrame_len_14]; decide
theorem tKey_30 : Strict.key tr (⟨45, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨45, by decide⟩ : Fin 2535)) (transDig ⟨43, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨45, by decide⟩]
  exact parse_short (transDig ⟨43, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_30 : producerAt v2EquivF_comp tr (⟨45, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨45, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨43, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_31 : Strict.key tr (⟨46, by decide⟩ : Fin 2535) = .ask .mu 0 (input tr (⟨46, by decide⟩ : Fin 2535)) (transDig ⟨45, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨46, by decide⟩]
  have hlen : (octets (transDig ⟨45, by decide⟩) ++ ([(0 : UInt8), (160 + 15).toUInt8] ++ ([(0 : UInt8)] ++ le32 0) ++ tBody_15)).length = 39 := by
    change (octets (transDig ⟨45, by decide⟩) ++ tFrame_15).length = _
    rw [List.length_append, octets_len, tFrame_len_15]
  exact parse_framed_other (transDig ⟨45, by decide⟩) 15 [0] tBody_15 0
    (by decide) rfl (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem tProd_31 : producerAt v2EquivF_comp tr (⟨46, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨46, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨45, by decide⟩) ++ tFrame_15).length > 35
  rw [List.length_append, octets_len, tFrame_len_15]; decide
theorem tKey_32 : Strict.key tr (⟨48, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨48, by decide⟩ : Fin 2535)) (transDig ⟨46, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨48, by decide⟩]
  exact parse_short (transDig ⟨46, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_32 : producerAt v2EquivF_comp tr (⟨48, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨48, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨46, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_33 : Strict.key tr (⟨49, by decide⟩ : Fin 2535) = .ask .eta 0 (input tr (⟨49, by decide⟩ : Fin 2535)) (transDig ⟨48, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨49, by decide⟩]
  have hlen : (octets (transDig ⟨48, by decide⟩) ++ ([(0 : UInt8), (160 + 16).toUInt8] ++ ([(2 : UInt8)] ++ le32 20) ++ tBody_16)).length = 59 := by
    change (octets (transDig ⟨48, by decide⟩) ++ tFrame_16).length = _
    rw [List.length_append, octets_len, tFrame_len_16]
  exact parse_framed_other (transDig ⟨48, by decide⟩) 16 [2] tBody_16 20
    (by decide) (by unfold tBody_16; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem tProd_33 : producerAt v2EquivF_comp tr (⟨49, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨49, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨48, by decide⟩) ++ tFrame_16).length > 35
  rw [List.length_append, octets_len, tFrame_len_16]; decide
theorem tKey_34 : Strict.key tr (⟨51, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨51, by decide⟩ : Fin 2535)) (transDig ⟨49, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨51, by decide⟩]
  exact parse_short (transDig ⟨49, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_34 : producerAt v2EquivF_comp tr (⟨51, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨51, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨49, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_35 : Strict.key tr (⟨52, by decide⟩ : Fin 2535) = .ask .masked 0 (input tr (⟨52, by decide⟩ : Fin 2535)) (transDig ⟨51, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨52, by decide⟩]
  have hlen : (octets (transDig ⟨51, by decide⟩) ++ ([(0 : UInt8), (160 + 17).toUInt8] ++ ([(2 : UInt8)] ++ le32 540) ++ tBody_17)).length = 579 := by
    change (octets (transDig ⟨51, by decide⟩) ++ tFrame_17).length = _
    rw [List.length_append, octets_len, tFrame_len_17]
  exact parse_framed_other (transDig ⟨51, by decide⟩) 17 [2] tBody_17 540
    (by decide) (by unfold tBody_17; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem tProd_35 : producerAt v2EquivF_comp tr (⟨52, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨52, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨51, by decide⟩) ++ tFrame_17).length > 35
  rw [List.length_append, octets_len, tFrame_len_17]; decide
theorem tKey_36 : Strict.key tr (⟨54, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨54, by decide⟩ : Fin 2535)) (transDig ⟨52, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨54, by decide⟩]
  exact parse_short (transDig ⟨52, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_36 : producerAt v2EquivF_comp tr (⟨54, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨54, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨52, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_37 : Strict.key tr (⟨55, by decide⟩ : Fin 2535) = .ask .masked 1 (input tr (⟨55, by decide⟩ : Fin 2535)) (transDig ⟨54, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨55, by decide⟩]
  have hlen : (octets (transDig ⟨54, by decide⟩) ++ ([(0 : UInt8), (160 + 18).toUInt8] ++ ([(2 : UInt8)] ++ le32 540) ++ tBody_18)).length = 579 := by
    change (octets (transDig ⟨54, by decide⟩) ++ tFrame_18).length = _
    rw [List.length_append, octets_len, tFrame_len_18]
  exact parse_framed_other (transDig ⟨54, by decide⟩) 18 [2] tBody_18 540
    (by decide) (by unfold tBody_18; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem tProd_37 : producerAt v2EquivF_comp tr (⟨55, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨55, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨54, by decide⟩) ++ tFrame_18).length > 35
  rw [List.length_append, octets_len, tFrame_len_18]; decide
theorem tKey_38 : Strict.key tr (⟨57, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨57, by decide⟩ : Fin 2535)) (transDig ⟨55, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨57, by decide⟩]
  exact parse_short (transDig ⟨55, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_38 : producerAt v2EquivF_comp tr (⟨57, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨57, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨55, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_39 : Strict.key tr (⟨58, by decide⟩ : Fin 2535) = .ask .masked 2 (input tr (⟨58, by decide⟩ : Fin 2535)) (transDig ⟨57, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨58, by decide⟩]
  have hlen : (octets (transDig ⟨57, by decide⟩) ++ ([(0 : UInt8), (160 + 19).toUInt8] ++ ([(2 : UInt8)] ++ le32 540) ++ tBody_19)).length = 579 := by
    change (octets (transDig ⟨57, by decide⟩) ++ tFrame_19).length = _
    rw [List.length_append, octets_len, tFrame_len_19]
  exact parse_framed_other (transDig ⟨57, by decide⟩) 19 [2] tBody_19 540
    (by decide) (by unfold tBody_19; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem tProd_39 : producerAt v2EquivF_comp tr (⟨58, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨58, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨57, by decide⟩) ++ tFrame_19).length > 35
  rw [List.length_append, octets_len, tFrame_len_19]; decide
theorem tKey_40 : Strict.key tr (⟨60, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨60, by decide⟩ : Fin 2535)) (transDig ⟨58, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨60, by decide⟩]
  exact parse_short (transDig ⟨58, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_40 : producerAt v2EquivF_comp tr (⟨60, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨60, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨58, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_41 : Strict.key tr (⟨61, by decide⟩ : Fin 2535) = .ask .masked 3 (input tr (⟨61, by decide⟩ : Fin 2535)) (transDig ⟨60, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨61, by decide⟩]
  have hlen : (octets (transDig ⟨60, by decide⟩) ++ ([(0 : UInt8), (160 + 20).toUInt8] ++ ([(2 : UInt8)] ++ le32 540) ++ tBody_20)).length = 579 := by
    change (octets (transDig ⟨60, by decide⟩) ++ tFrame_20).length = _
    rw [List.length_append, octets_len, tFrame_len_20]
  exact parse_framed_other (transDig ⟨60, by decide⟩) 20 [2] tBody_20 540
    (by decide) (by unfold tBody_20; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem tProd_41 : producerAt v2EquivF_comp tr (⟨61, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨61, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨60, by decide⟩) ++ tFrame_20).length > 35
  rw [List.length_append, octets_len, tFrame_len_20]; decide
theorem tKey_42 : Strict.key tr (⟨63, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨63, by decide⟩ : Fin 2535)) (transDig ⟨61, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨63, by decide⟩]
  exact parse_short (transDig ⟨61, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_42 : producerAt v2EquivF_comp tr (⟨63, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨63, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨61, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_43 : Strict.key tr (⟨64, by decide⟩ : Fin 2535) = .ask .masked 4 (input tr (⟨64, by decide⟩ : Fin 2535)) (transDig ⟨63, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨64, by decide⟩]
  have hlen : (octets (transDig ⟨63, by decide⟩) ++ ([(0 : UInt8), (160 + 21).toUInt8] ++ ([(2 : UInt8)] ++ le32 540) ++ tBody_21)).length = 579 := by
    change (octets (transDig ⟨63, by decide⟩) ++ tFrame_21).length = _
    rw [List.length_append, octets_len, tFrame_len_21]
  exact parse_framed_other (transDig ⟨63, by decide⟩) 21 [2] tBody_21 540
    (by decide) (by unfold tBody_21; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem tProd_43 : producerAt v2EquivF_comp tr (⟨64, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨64, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨63, by decide⟩) ++ tFrame_21).length > 35
  rw [List.length_append, octets_len, tFrame_len_21]; decide
theorem tKey_44 : Strict.key tr (⟨66, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨66, by decide⟩ : Fin 2535)) (transDig ⟨64, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨66, by decide⟩]
  exact parse_short (transDig ⟨64, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_44 : producerAt v2EquivF_comp tr (⟨66, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨66, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨64, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_45 : Strict.key tr (⟨67, by decide⟩ : Fin 2535) = .ask .masked 5 (input tr (⟨67, by decide⟩ : Fin 2535)) (transDig ⟨66, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨67, by decide⟩]
  have hlen : (octets (transDig ⟨66, by decide⟩) ++ ([(0 : UInt8), (160 + 22).toUInt8] ++ ([(2 : UInt8)] ++ le32 540) ++ tBody_22)).length = 579 := by
    change (octets (transDig ⟨66, by decide⟩) ++ tFrame_22).length = _
    rw [List.length_append, octets_len, tFrame_len_22]
  exact parse_framed_other (transDig ⟨66, by decide⟩) 22 [2] tBody_22 540
    (by decide) (by unfold tBody_22; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem tProd_45 : producerAt v2EquivF_comp tr (⟨67, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨67, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨66, by decide⟩) ++ tFrame_22).length > 35
  rw [List.length_append, octets_len, tFrame_len_22]; decide
theorem tKey_46 : Strict.key tr (⟨69, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨69, by decide⟩ : Fin 2535)) (transDig ⟨67, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨69, by decide⟩]
  exact parse_short (transDig ⟨67, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_46 : producerAt v2EquivF_comp tr (⟨69, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨69, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨67, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_47 : Strict.key tr (⟨70, by decide⟩ : Fin 2535) = .ask .masked 6 (input tr (⟨70, by decide⟩ : Fin 2535)) (transDig ⟨69, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨70, by decide⟩]
  have hlen : (octets (transDig ⟨69, by decide⟩) ++ ([(0 : UInt8), (160 + 23).toUInt8] ++ ([(2 : UInt8)] ++ le32 540) ++ tBody_23)).length = 579 := by
    change (octets (transDig ⟨69, by decide⟩) ++ tFrame_23).length = _
    rw [List.length_append, octets_len, tFrame_len_23]
  exact parse_framed_other (transDig ⟨69, by decide⟩) 23 [2] tBody_23 540
    (by decide) (by unfold tBody_23; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem tProd_47 : producerAt v2EquivF_comp tr (⟨70, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨70, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨69, by decide⟩) ++ tFrame_23).length > 35
  rw [List.length_append, octets_len, tFrame_len_23]; decide
theorem tKey_48 : Strict.key tr (⟨72, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨72, by decide⟩ : Fin 2535)) (transDig ⟨70, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨72, by decide⟩]
  exact parse_short (transDig ⟨70, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_48 : producerAt v2EquivF_comp tr (⟨72, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨72, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨70, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_49 : Strict.key tr (⟨73, by decide⟩ : Fin 2535) = .ask .masked 7 (input tr (⟨73, by decide⟩ : Fin 2535)) (transDig ⟨72, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨73, by decide⟩]
  have hlen : (octets (transDig ⟨72, by decide⟩) ++ ([(0 : UInt8), (160 + 24).toUInt8] ++ ([(2 : UInt8)] ++ le32 540) ++ tBody_24)).length = 579 := by
    change (octets (transDig ⟨72, by decide⟩) ++ tFrame_24).length = _
    rw [List.length_append, octets_len, tFrame_len_24]
  exact parse_framed_other (transDig ⟨72, by decide⟩) 24 [2] tBody_24 540
    (by decide) (by unfold tBody_24; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem tProd_49 : producerAt v2EquivF_comp tr (⟨73, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨73, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨72, by decide⟩) ++ tFrame_24).length > 35
  rw [List.length_append, octets_len, tFrame_len_24]; decide
theorem tKey_50 : Strict.key tr (⟨75, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨75, by decide⟩ : Fin 2535)) (transDig ⟨73, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨75, by decide⟩]
  exact parse_short (transDig ⟨73, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_50 : producerAt v2EquivF_comp tr (⟨75, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨75, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨73, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_51 : Strict.key tr (⟨76, by decide⟩ : Fin 2535) = .ask .masked 8 (input tr (⟨76, by decide⟩ : Fin 2535)) (transDig ⟨75, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨76, by decide⟩]
  have hlen : (octets (transDig ⟨75, by decide⟩) ++ ([(0 : UInt8), (160 + 25).toUInt8] ++ ([(2 : UInt8)] ++ le32 540) ++ tBody_25)).length = 579 := by
    change (octets (transDig ⟨75, by decide⟩) ++ tFrame_25).length = _
    rw [List.length_append, octets_len, tFrame_len_25]
  exact parse_framed_other (transDig ⟨75, by decide⟩) 25 [2] tBody_25 540
    (by decide) (by unfold tBody_25; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem tProd_51 : producerAt v2EquivF_comp tr (⟨76, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨76, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨75, by decide⟩) ++ tFrame_25).length > 35
  rw [List.length_append, octets_len, tFrame_len_25]; decide
theorem tKey_52 : Strict.key tr (⟨78, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨78, by decide⟩ : Fin 2535)) (transDig ⟨76, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨78, by decide⟩]
  exact parse_short (transDig ⟨76, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_52 : producerAt v2EquivF_comp tr (⟨78, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨78, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨76, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_53 : Strict.key tr (⟨79, by decide⟩ : Fin 2535) = .ask .masked 9 (input tr (⟨79, by decide⟩ : Fin 2535)) (transDig ⟨78, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨79, by decide⟩]
  have hlen : (octets (transDig ⟨78, by decide⟩) ++ ([(0 : UInt8), (160 + 26).toUInt8] ++ ([(2 : UInt8)] ++ le32 540) ++ tBody_26)).length = 579 := by
    change (octets (transDig ⟨78, by decide⟩) ++ tFrame_26).length = _
    rw [List.length_append, octets_len, tFrame_len_26]
  exact parse_framed_other (transDig ⟨78, by decide⟩) 26 [2] tBody_26 540
    (by decide) (by unfold tBody_26; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem tProd_53 : producerAt v2EquivF_comp tr (⟨79, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨79, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨78, by decide⟩) ++ tFrame_26).length > 35
  rw [List.length_append, octets_len, tFrame_len_26]; decide
theorem tKey_54 : Strict.key tr (⟨81, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨81, by decide⟩ : Fin 2535)) (transDig ⟨79, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨81, by decide⟩]
  exact parse_short (transDig ⟨79, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_54 : producerAt v2EquivF_comp tr (⟨81, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨81, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨79, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_55 : Strict.key tr (⟨82, by decide⟩ : Fin 2535) = .ask .ood 0 (input tr (⟨82, by decide⟩ : Fin 2535)) (transDig ⟨81, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨82, by decide⟩]
  have hlen : (octets (transDig ⟨81, by decide⟩) ++ ([(0 : UInt8), (160 + 27).toUInt8] ++ ([(3 : UInt8)] ++ le32 2400) ++ tBody_27)).length = 2439 := by
    change (octets (transDig ⟨81, by decide⟩) ++ tFrame_27).length = _
    rw [List.length_append, octets_len, tFrame_len_27]
  exact parse_framed_other (transDig ⟨81, by decide⟩) 27 [3] tBody_27 2400
    (by decide) (by unfold tBody_27; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem tProd_55 : producerAt v2EquivF_comp tr (⟨82, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨82, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨81, by decide⟩) ++ tFrame_27).length > 35
  rw [List.length_append, octets_len, tFrame_len_27]; decide
theorem tKey_56 : Strict.key tr (⟨86, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨86, by decide⟩ : Fin 2535)) (transDig ⟨82, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨86, by decide⟩]
  exact parse_short (transDig ⟨82, by decide⟩) [2, 0, 0, 0] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_56 : producerAt v2EquivF_comp tr (⟨86, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨86, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨82, by decide⟩) ++ [2, 0, 0, 0])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_57 : Strict.key tr (⟨87, by decide⟩ : Fin 2535) = .ask .copy 5 (input tr (⟨87, by decide⟩ : Fin 2535)) (transDig ⟨86, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨87, by decide⟩]
  exact parse_reseed (transDig ⟨86, by decide⟩)
private theorem tProd_57 : producerAt v2EquivF_comp tr (⟨87, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨87, by decide⟩ (Or.inr ?_)
  change (reseed ++ octets (transDig ⟨86, by decide⟩)).length > 35
  rw [List.length_append, octets_len]; decide
theorem tKey_58 : Strict.key tr (⟨88, by decide⟩ : Fin 2535) = .ask .affineBatch 0 (input tr (⟨88, by decide⟩ : Fin 2535)) (transDig ⟨87, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨88, by decide⟩]
  have hlen : (octets (transDig ⟨87, by decide⟩) ++ ([(0 : UInt8), (160 + 30).toUInt8] ++ ([] ++ le32 1800) ++ tBody_30)).length = 1838 := by
    change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length = _
    rw [List.length_append, octets_len, tFrame_len_30]
  exact parse_framed_other (transDig ⟨87, by decide⟩) 30 [] tBody_30 1800
    (by decide) (by unfold tBody_30; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem tProd_58 : producerAt v2EquivF_comp tr (⟨88, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨88, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨87, by decide⟩) ++ tFrame_30).length > 35
  rw [List.length_append, octets_len, tFrame_len_30]; decide
theorem tKey_59 : Strict.key tr (⟨147, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨147, by decide⟩ : Fin 2535)) (transDig ⟨88, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨147, by decide⟩]
  exact parse_short (transDig ⟨88, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_59 : producerAt v2EquivF_comp tr (⟨147, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨147, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨88, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_60 : Strict.key tr (⟨148, by decide⟩ : Fin 2535) = .ask .kappa 0 (input tr (⟨148, by decide⟩ : Fin 2535)) (transDig ⟨147, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨148, by decide⟩]
  have hlen : (octets (transDig ⟨147, by decide⟩) ++ ([(0 : UInt8), (160 + 31).toUInt8] ++ ([] ++ le32 40) ++ tBody_31)).length = 78 := by
    change (octets (transDig ⟨147, by decide⟩) ++ tFrame_31).length = _
    rw [List.length_append, octets_len, tFrame_len_31]
  exact parse_framed_other (transDig ⟨147, by decide⟩) 31 [] tBody_31 40
    (by decide) (by unfold tBody_31; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem tProd_60 : producerAt v2EquivF_comp tr (⟨148, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨148, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨147, by decide⟩) ++ tFrame_31).length > 35
  rw [List.length_append, octets_len, tFrame_len_31]; decide
theorem tKey_61 : Strict.key tr (⟨150, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨150, by decide⟩ : Fin 2535)) (transDig ⟨148, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨150, by decide⟩]
  exact parse_short (transDig ⟨148, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_61 : producerAt v2EquivF_comp tr (⟨150, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨150, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨148, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_62 : Strict.key tr (⟨151, by decide⟩ : Fin 2535) = .ask .fold₀ 0 (input tr (⟨151, by decide⟩ : Fin 2535)) (transDig ⟨150, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨151, by decide⟩]
  have hlen : (octets (transDig ⟨150, by decide⟩) ++ ([(0 : UInt8), (160 + 32).toUInt8] ++ ([] ++ le32 240) ++ tBody_32)).length = 278 := by
    change (octets (transDig ⟨150, by decide⟩) ++ tFrame_32).length = _
    rw [List.length_append, octets_len, tFrame_len_32]
  exact parse_framed_other (transDig ⟨150, by decide⟩) 32 [] tBody_32 240
    (by decide) (by unfold tBody_32; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem tProd_62 : producerAt v2EquivF_comp tr (⟨151, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨151, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨150, by decide⟩) ++ tFrame_32).length > 35
  rw [List.length_append, octets_len, tFrame_len_32]; decide
theorem tKey_63 : Strict.key tr (⟨154, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨154, by decide⟩ : Fin 2535)) (transDig ⟨151, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨154, by decide⟩]
  exact parse_short (transDig ⟨151, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_63 : producerAt v2EquivF_comp tr (⟨154, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨154, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨151, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_64 : Strict.key tr (⟨155, by decide⟩ : Fin 2535) = .ask .fold₁ 0 (input tr (⟨155, by decide⟩ : Fin 2535)) (transDig ⟨154, by decide⟩) tRootV := by
  rw [Strict.key, tr_input_trans ⟨155, by decide⟩]
  have hb33 : tBody_33 = octets tRootV ++ ((D1Inst.T.packed 128 0x6a7545b5261abaa208f709a2516c5f22042915784b2c7b260aa426be446bf92e44d41f3d3a2fd93f0b49bd0922df33b16fbf52292f5d8acb4589eef503175f752e0182a602cc9d9e597478f73b0a12e139ec3764728039247afd5c6f2e475bbe12656be3471b4fc41fbfafaa02f976cd20880bec78c910d611df1ded77bbae81).data ++ (D1Inst.T.packed 112 0x4d4a186bd14d71152a1ac16e02a4b14aec2a2c2228257b01d02dd261d73e4b1d4bfa673a974fa07ee880b16e4680a55db05d58727096e3727881f70b1534b82943278e4d360e591f25ffd9222753bd3baaddb359a0519b39bf19542a2b1d7a1f01297b0f09d14f74ead7e41914080e).data) := by
    unfold tBody_33; rw [octets_eq_packed]; rfl
  change Exchange.parse (octets (transDig ⟨154, by decide⟩) ++ ([(0 : UInt8), (160 + 33).toUInt8] ++ ([] ++ le32 272) ++ tBody_33)) = _
  rw [hb33]; exact parse_framed_33 (transDig ⟨154, by decide⟩) tRootV ((D1Inst.T.packed 128 0x6a7545b5261abaa208f709a2516c5f22042915784b2c7b260aa426be446bf92e44d41f3d3a2fd93f0b49bd0922df33b16fbf52292f5d8acb4589eef503175f752e0182a602cc9d9e597478f73b0a12e139ec3764728039247afd5c6f2e475bbe12656be3471b4fc41fbfafaa02f976cd20880bec78c910d611df1ded77bbae81).data ++ (D1Inst.T.packed 112 0x4d4a186bd14d71152a1ac16e02a4b14aec2a2c2228257b01d02dd261d73e4b1d4bfa673a974fa07ee880b16e4680a55db05d58727096e3727881f70b1534b82943278e4d360e591f25ffd9222753bd3baaddb359a0519b39bf19542a2b1d7a1f01297b0f09d14f74ead7e41914080e).data) (by simp [D1Inst.T.Sized.size])
private theorem tProd_64 : producerAt v2EquivF_comp tr (⟨155, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨155, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨154, by decide⟩) ++ tFrame_33).length > 35
  rw [List.length_append, octets_len, tFrame_len_33]; decide
theorem tKey_65 : Strict.key tr (⟨158, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨158, by decide⟩ : Fin 2535)) (transDig ⟨155, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨158, by decide⟩]
  exact parse_short (transDig ⟨155, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_65 : producerAt v2EquivF_comp tr (⟨158, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨158, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨155, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_66 : Strict.key tr (⟨159, by decide⟩ : Fin 2535) = .ask .queries 0 (input tr (⟨159, by decide⟩ : Fin 2535)) (transDig ⟨158, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨159, by decide⟩]
  have hlen : (octets (transDig ⟨158, by decide⟩) ++ ([(0 : UInt8), (160 + 34).toUInt8] ++ ([] ++ le32 2560) ++ tBody_34)).length = 2598 := by
    change (octets (transDig ⟨158, by decide⟩) ++ tFrame_34).length = _
    rw [List.length_append, octets_len, tFrame_len_34]
  exact parse_framed_other (transDig ⟨158, by decide⟩) 34 [] tBody_34 2560
    (by decide) (by unfold tBody_34; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem tProd_66 : producerAt v2EquivF_comp tr (⟨159, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨159, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨158, by decide⟩) ++ tFrame_34).length > 35
  rw [List.length_append, octets_len, tFrame_len_34]; decide
theorem tKey_67 : Strict.key tr (⟨161, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨161, by decide⟩ : Fin 2535)) (transDig ⟨159, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨161, by decide⟩]
  exact parse_short (transDig ⟨159, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_67 : producerAt v2EquivF_comp tr (⟨161, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨161, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨159, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_68 : Strict.key tr (⟨163, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨163, by decide⟩ : Fin 2535)) (transDig ⟨161, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨163, by decide⟩]
  exact parse_short (transDig ⟨161, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_68 : producerAt v2EquivF_comp tr (⟨163, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨163, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨161, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_69 : Strict.key tr (⟨165, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨165, by decide⟩ : Fin 2535)) (transDig ⟨163, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨165, by decide⟩]
  exact parse_short (transDig ⟨163, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_69 : producerAt v2EquivF_comp tr (⟨165, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨165, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨163, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_70 : Strict.key tr (⟨166, by decide⟩ : Fin 2535) = .ask .residual 0 (input tr (⟨166, by decide⟩ : Fin 2535)) (transDig ⟨165, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨166, by decide⟩]
  have hlen : (octets (transDig ⟨165, by decide⟩) ++ ([(0 : UInt8), (160 + 35).toUInt8] ++ ([] ++ le32 0) ++ tBody_35)).length = 38 := by
    change (octets (transDig ⟨165, by decide⟩) ++ tFrame_35).length = _
    rw [List.length_append, octets_len, tFrame_len_35]
  exact parse_framed_other (transDig ⟨165, by decide⟩) 35 [] tBody_35 0
    (by decide) rfl (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem tProd_70 : producerAt v2EquivF_comp tr (⟨166, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨166, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨165, by decide⟩) ++ tFrame_35).length > 35
  rw [List.length_append, octets_len, tFrame_len_35]; decide
theorem tKey_71 : Strict.key tr (⟨168, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨168, by decide⟩ : Fin 2535)) (transDig ⟨166, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨168, by decide⟩]
  exact parse_short (transDig ⟨166, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_71 : producerAt v2EquivF_comp tr (⟨168, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨168, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨166, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_72 : Strict.key tr (⟨169, by decide⟩ : Fin 2535) = .ask .finalBatch 0 (input tr (⟨169, by decide⟩ : Fin 2535)) (transDig ⟨168, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨169, by decide⟩]
  have hlen : (octets (transDig ⟨168, by decide⟩) ++ ([(0 : UInt8), (160 + 49).toUInt8] ++ ([] ++ le32 80) ++ tBody_49)).length = 118 := by
    change (octets (transDig ⟨168, by decide⟩) ++ tFrame_49).length = _
    rw [List.length_append, octets_len, tFrame_len_49]
  exact parse_framed_other (transDig ⟨168, by decide⟩) 49 [] tBody_49 80
    (by decide) (D1Inst.T.packed 80 _).size (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem tProd_72 : producerAt v2EquivF_comp tr (⟨169, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨169, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨168, by decide⟩) ++ tFrame_49).length > 35
  rw [List.length_append, octets_len, tFrame_len_49]; decide
theorem tKey_73 : Strict.key tr (⟨171, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨171, by decide⟩ : Fin 2535)) (transDig ⟨169, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨171, by decide⟩]
  exact parse_short (transDig ⟨169, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_73 : producerAt v2EquivF_comp tr (⟨171, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨171, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨169, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_74 : Strict.key tr (⟨172, by decide⟩ : Fin 2535) = .ask .finalRounds 0 (input tr (⟨172, by decide⟩ : Fin 2535)) (transDig ⟨171, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨172, by decide⟩]
  have hlen : (octets (transDig ⟨171, by decide⟩) ++ ([(0 : UInt8), (160 + 50).toUInt8] ++ ([] ++ le32 80) ++ tBody_50)).length = 118 := by
    change (octets (transDig ⟨171, by decide⟩) ++ tFrame_50).length = _
    rw [List.length_append, octets_len, tFrame_len_50]
  exact parse_framed_other (transDig ⟨171, by decide⟩) 50 [] tBody_50 80
    (by decide) (by unfold tBody_50; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem tProd_74 : producerAt v2EquivF_comp tr (⟨172, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨172, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨171, by decide⟩) ++ tFrame_50).length > 35
  rw [List.length_append, octets_len, tFrame_len_50]; decide
theorem tKey_75 : Strict.key tr (⟨174, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨174, by decide⟩ : Fin 2535)) (transDig ⟨172, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨174, by decide⟩]
  exact parse_short (transDig ⟨172, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_75 : producerAt v2EquivF_comp tr (⟨174, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨174, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨172, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_76 : Strict.key tr (⟨175, by decide⟩ : Fin 2535) = .ask .finalRounds 1 (input tr (⟨175, by decide⟩ : Fin 2535)) (transDig ⟨174, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨175, by decide⟩]
  have hlen : (octets (transDig ⟨174, by decide⟩) ++ ([(0 : UInt8), (160 + 51).toUInt8] ++ ([] ++ le32 80) ++ tBody_51)).length = 118 := by
    change (octets (transDig ⟨174, by decide⟩) ++ tFrame_51).length = _
    rw [List.length_append, octets_len, tFrame_len_51]
  exact parse_framed_other (transDig ⟨174, by decide⟩) 51 [] tBody_51 80
    (by decide) (by unfold tBody_51; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem tProd_76 : producerAt v2EquivF_comp tr (⟨175, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨175, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨174, by decide⟩) ++ tFrame_51).length > 35
  rw [List.length_append, octets_len, tFrame_len_51]; decide
theorem tKey_77 : Strict.key tr (⟨177, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨177, by decide⟩ : Fin 2535)) (transDig ⟨175, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨177, by decide⟩]
  exact parse_short (transDig ⟨175, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_77 : producerAt v2EquivF_comp tr (⟨177, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨177, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨175, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_78 : Strict.key tr (⟨178, by decide⟩ : Fin 2535) = .ask .finalRounds 2 (input tr (⟨178, by decide⟩ : Fin 2535)) (transDig ⟨177, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨178, by decide⟩]
  have hlen : (octets (transDig ⟨177, by decide⟩) ++ ([(0 : UInt8), (160 + 52).toUInt8] ++ ([] ++ le32 80) ++ tBody_52)).length = 118 := by
    change (octets (transDig ⟨177, by decide⟩) ++ tFrame_52).length = _
    rw [List.length_append, octets_len, tFrame_len_52]
  exact parse_framed_other (transDig ⟨177, by decide⟩) 52 [] tBody_52 80
    (by decide) (by unfold tBody_52; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem tProd_78 : producerAt v2EquivF_comp tr (⟨178, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨178, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨177, by decide⟩) ++ tFrame_52).length > 35
  rw [List.length_append, octets_len, tFrame_len_52]; decide
theorem tKey_79 : Strict.key tr (⟨180, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨180, by decide⟩ : Fin 2535)) (transDig ⟨178, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨180, by decide⟩]
  exact parse_short (transDig ⟨178, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_79 : producerAt v2EquivF_comp tr (⟨180, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨180, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨178, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_80 : Strict.key tr (⟨181, by decide⟩ : Fin 2535) = .ask .finalRounds 3 (input tr (⟨181, by decide⟩ : Fin 2535)) (transDig ⟨180, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨181, by decide⟩]
  have hlen : (octets (transDig ⟨180, by decide⟩) ++ ([(0 : UInt8), (160 + 53).toUInt8] ++ ([] ++ le32 80) ++ tBody_53)).length = 118 := by
    change (octets (transDig ⟨180, by decide⟩) ++ tFrame_53).length = _
    rw [List.length_append, octets_len, tFrame_len_53]
  exact parse_framed_other (transDig ⟨180, by decide⟩) 53 [] tBody_53 80
    (by decide) (by unfold tBody_53; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem tProd_80 : producerAt v2EquivF_comp tr (⟨181, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨181, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨180, by decide⟩) ++ tFrame_53).length > 35
  rw [List.length_append, octets_len, tFrame_len_53]; decide
theorem tKey_81 : Strict.key tr (⟨183, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨183, by decide⟩ : Fin 2535)) (transDig ⟨181, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨183, by decide⟩]
  exact parse_short (transDig ⟨181, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_81 : producerAt v2EquivF_comp tr (⟨183, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨183, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨181, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_82 : Strict.key tr (⟨184, by decide⟩ : Fin 2535) = .ask .finalRounds 4 (input tr (⟨184, by decide⟩ : Fin 2535)) (transDig ⟨183, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨184, by decide⟩]
  have hlen : (octets (transDig ⟨183, by decide⟩) ++ ([(0 : UInt8), (160 + 54).toUInt8] ++ ([] ++ le32 80) ++ tBody_54)).length = 118 := by
    change (octets (transDig ⟨183, by decide⟩) ++ tFrame_54).length = _
    rw [List.length_append, octets_len, tFrame_len_54]
  exact parse_framed_other (transDig ⟨183, by decide⟩) 54 [] tBody_54 80
    (by decide) (by unfold tBody_54; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem tProd_82 : producerAt v2EquivF_comp tr (⟨184, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨184, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨183, by decide⟩) ++ tFrame_54).length > 35
  rw [List.length_append, octets_len, tFrame_len_54]; decide
theorem tKey_83 : Strict.key tr (⟨186, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨186, by decide⟩ : Fin 2535)) (transDig ⟨184, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨186, by decide⟩]
  exact parse_short (transDig ⟨184, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_83 : producerAt v2EquivF_comp tr (⟨186, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨186, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨184, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide
theorem tKey_84 : Strict.key tr (⟨187, by decide⟩ : Fin 2535) = .ask .finalRounds 5 (input tr (⟨187, by decide⟩ : Fin 2535)) (transDig ⟨186, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨187, by decide⟩]
  have hlen : (octets (transDig ⟨186, by decide⟩) ++ ([(0 : UInt8), (160 + 55).toUInt8] ++ ([] ++ le32 80) ++ tBody_55)).length = 118 := by
    change (octets (transDig ⟨186, by decide⟩) ++ tFrame_55).length = _
    rw [List.length_append, octets_len, tFrame_len_55]
  exact parse_framed_other (transDig ⟨186, by decide⟩) 55 [] tBody_55 80
    (by decide) (by unfold tBody_55; simp [D1Inst.T.Sized.size]) (by decide) (by decide) (by decide)
    (not_leaf_of_len_ne (by rw [hlen]; decide) (by rw [hlen]; decide))
    (not_branch_of_len_ne (by rw [hlen]; decide))
    (by rw [hlen]; decide)
    (Or.inl (by rw [hlen]; decide))
private theorem tProd_84 : producerAt v2EquivF_comp tr (⟨187, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨187, by decide⟩ (Or.inr ?_)
  change (octets (transDig ⟨186, by decide⟩) ++ tFrame_55).length > 35
  rw [List.length_append, octets_len, tFrame_len_55]; decide
theorem tKey_85 : Strict.key tr (⟨189, by decide⟩ : Fin 2535) = .ask .copy 6 (input tr (⟨189, by decide⟩ : Fin 2535)) (transDig ⟨187, by decide⟩) 0 := by
  rw [Strict.key, tr_input_trans ⟨189, by decide⟩]
  exact parse_short (transDig ⟨187, by decide⟩) [2] (by decide) (by decide) (Or.inr rfl)
private theorem tProd_85 : producerAt v2EquivF_comp tr (⟨189, by decide⟩ : Fin 2535) := by
  refine tProdAt ⟨189, by decide⟩ (Or.inl ?_)
  change (octets (transDig ⟨187, by decide⟩) ++ [2])[32]? ≠ some 1
  rw [List.getElem?_append_right (by rw [octets_len]), octets_len, Nat.sub_self]; decide

private theorem tSteps_0 : Run.Steps v2EquivF_comp tr 0 tLog_0 := .nil
private theorem tSteps_1 : Run.Steps v2EquivF_comp tr 1 tLog_1 :=
  .push ⟨0, by decide⟩ tSteps_0 tProd_0 (by rw [tKey_0]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_0] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem tSteps_2 : Run.Steps v2EquivF_comp tr 1 tLog_2 :=
  .push ⟨1, by decide⟩ tSteps_1 tProd_1 (by rw [tKey_1]; change some (transDig ⟨0, by decide⟩) = some (output tr ⟨0, by decide⟩); rw [tr_output_trans ⟨0, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_1] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_3 : Run.Steps v2EquivF_comp tr 1 tLog_3 :=
  .push ⟨3, by decide⟩ tSteps_2 tProd_2 (by rw [tKey_2]; change some (transDig ⟨1, by decide⟩) = some (output tr ⟨1, by decide⟩); rw [tr_output_trans ⟨1, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_2] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_4 : Run.Steps v2EquivF_comp tr 1 tLog_4 :=
  .push ⟨4, by decide⟩ tSteps_3 tProd_3 (by rw [tKey_3]; change some (transDig ⟨3, by decide⟩) = some (output tr ⟨3, by decide⟩); rw [tr_output_trans ⟨3, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_3] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_5 : Run.Steps v2EquivF_comp tr 1 tLog_5 :=
  .push ⟨6, by decide⟩ tSteps_4 tProd_4 (by rw [tKey_4]; change some (transDig ⟨4, by decide⟩) = some (output tr ⟨4, by decide⟩); rw [tr_output_trans ⟨4, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_4] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_6 : Run.Steps v2EquivF_comp tr 1 tLog_6 :=
  .push ⟨7, by decide⟩ tSteps_5 tProd_5 (by rw [tKey_5]; change some (transDig ⟨6, by decide⟩) = some (output tr ⟨6, by decide⟩); rw [tr_output_trans ⟨6, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_5] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_7 : Run.Steps v2EquivF_comp tr 1 tLog_7 :=
  .push ⟨9, by decide⟩ tSteps_6 tProd_6 (by rw [tKey_6]; change some (transDig ⟨7, by decide⟩) = some (output tr ⟨7, by decide⟩); rw [tr_output_trans ⟨7, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_6] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_8 : Run.Steps v2EquivF_comp tr 1 tLog_8 :=
  .push ⟨10, by decide⟩ tSteps_7 tProd_7 (by rw [tKey_7]; change some (transDig ⟨9, by decide⟩) = some (output tr ⟨9, by decide⟩); rw [tr_output_trans ⟨9, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_7] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_9 : Run.Steps v2EquivF_comp tr 1 tLog_9 :=
  .push ⟨12, by decide⟩ tSteps_8 tProd_8 (by rw [tKey_8]; change some (transDig ⟨10, by decide⟩) = some (output tr ⟨10, by decide⟩); rw [tr_output_trans ⟨10, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_8] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_10 : Run.Steps v2EquivF_comp tr 11 tLog_10 :=
  .push ⟨13, by decide⟩ tSteps_9 tProd_9 (by rw [tKey_9]; change some (transDig ⟨12, by decide⟩) = some (output tr ⟨12, by decide⟩); rw [tr_output_trans ⟨12, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_9] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem tSteps_11 : Run.Steps v2EquivF_comp tr 11 tLog_11 :=
  .push ⟨15, by decide⟩ tSteps_10 tProd_10 (by rw [tKey_10]; change some (transDig ⟨13, by decide⟩) = some (output tr ⟨13, by decide⟩); rw [tr_output_trans ⟨13, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_10] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_12 : Run.Steps v2EquivF_comp tr 21 tLog_12 :=
  .push ⟨16, by decide⟩ tSteps_11 tProd_11 (by rw [tKey_11]; change some (transDig ⟨15, by decide⟩) = some (output tr ⟨15, by decide⟩); rw [tr_output_trans ⟨15, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_11] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem tSteps_13 : Run.Steps v2EquivF_comp tr 21 tLog_13 :=
  .push ⟨18, by decide⟩ tSteps_12 tProd_12 (by rw [tKey_12]; change some (transDig ⟨16, by decide⟩) = some (output tr ⟨16, by decide⟩); rw [tr_output_trans ⟨16, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_12] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_14 : Run.Steps v2EquivF_comp tr 21 tLog_14 :=
  .push ⟨19, by decide⟩ tSteps_13 tProd_13 (by rw [tKey_13]; change some (transDig ⟨18, by decide⟩) = some (output tr ⟨18, by decide⟩); rw [tr_output_trans ⟨18, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_13] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_15 : Run.Steps v2EquivF_comp tr 21 tLog_15 :=
  .push ⟨21, by decide⟩ tSteps_14 tProd_14 (by rw [tKey_14]; change some (transDig ⟨19, by decide⟩) = some (output tr ⟨19, by decide⟩); rw [tr_output_trans ⟨19, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_14] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_16 : Run.Steps v2EquivF_comp tr 21 tLog_16 :=
  .push ⟨22, by decide⟩ tSteps_15 tProd_15 (by rw [tKey_15]; change some (transDig ⟨21, by decide⟩) = some (output tr ⟨21, by decide⟩); rw [tr_output_trans ⟨21, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_15] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_17 : Run.Steps v2EquivF_comp tr 21 tLog_17 :=
  .push ⟨24, by decide⟩ tSteps_16 tProd_16 (by rw [tKey_16]; change some (transDig ⟨22, by decide⟩) = some (output tr ⟨22, by decide⟩); rw [tr_output_trans ⟨22, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_16] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_18 : Run.Steps v2EquivF_comp tr 21 tLog_18 :=
  .push ⟨25, by decide⟩ tSteps_17 tProd_17 (by rw [tKey_17]; change some (transDig ⟨24, by decide⟩) = some (output tr ⟨24, by decide⟩); rw [tr_output_trans ⟨24, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_17] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_19 : Run.Steps v2EquivF_comp tr 21 tLog_19 :=
  .push ⟨27, by decide⟩ tSteps_18 tProd_18 (by rw [tKey_18]; change some (transDig ⟨25, by decide⟩) = some (output tr ⟨25, by decide⟩); rw [tr_output_trans ⟨25, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_18] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_20 : Run.Steps v2EquivF_comp tr 21 tLog_20 :=
  .push ⟨28, by decide⟩ tSteps_19 tProd_19 (by rw [tKey_19]; change some (transDig ⟨27, by decide⟩) = some (output tr ⟨27, by decide⟩); rw [tr_output_trans ⟨27, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_19] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_21 : Run.Steps v2EquivF_comp tr 21 tLog_21 :=
  .push ⟨30, by decide⟩ tSteps_20 tProd_20 (by rw [tKey_20]; change some (transDig ⟨28, by decide⟩) = some (output tr ⟨28, by decide⟩); rw [tr_output_trans ⟨28, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_20] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_22 : Run.Steps v2EquivF_comp tr 21 tLog_22 :=
  .push ⟨31, by decide⟩ tSteps_21 tProd_21 (by rw [tKey_21]; change some (transDig ⟨30, by decide⟩) = some (output tr ⟨30, by decide⟩); rw [tr_output_trans ⟨30, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_21] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_23 : Run.Steps v2EquivF_comp tr 21 tLog_23 :=
  .push ⟨33, by decide⟩ tSteps_22 tProd_22 (by rw [tKey_22]; change some (transDig ⟨31, by decide⟩) = some (output tr ⟨31, by decide⟩); rw [tr_output_trans ⟨31, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_22] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_24 : Run.Steps v2EquivF_comp tr 21 tLog_24 :=
  .push ⟨34, by decide⟩ tSteps_23 tProd_23 (by rw [tKey_23]; change some (transDig ⟨33, by decide⟩) = some (output tr ⟨33, by decide⟩); rw [tr_output_trans ⟨33, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_23] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_25 : Run.Steps v2EquivF_comp tr 21 tLog_25 :=
  .push ⟨36, by decide⟩ tSteps_24 tProd_24 (by rw [tKey_24]; change some (transDig ⟨34, by decide⟩) = some (output tr ⟨34, by decide⟩); rw [tr_output_trans ⟨34, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_24] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_26 : Run.Steps v2EquivF_comp tr 21 tLog_26 :=
  .push ⟨37, by decide⟩ tSteps_25 tProd_25 (by rw [tKey_25]; change some (transDig ⟨36, by decide⟩) = some (output tr ⟨36, by decide⟩); rw [tr_output_trans ⟨36, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_25] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_27 : Run.Steps v2EquivF_comp tr 21 tLog_27 :=
  .push ⟨39, by decide⟩ tSteps_26 tProd_26 (by rw [tKey_26]; change some (transDig ⟨37, by decide⟩) = some (output tr ⟨37, by decide⟩); rw [tr_output_trans ⟨37, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_26] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_28 : Run.Steps v2EquivF_comp tr 21 tLog_28 :=
  .push ⟨40, by decide⟩ tSteps_27 tProd_27 (by rw [tKey_27]; change some (transDig ⟨39, by decide⟩) = some (output tr ⟨39, by decide⟩); rw [tr_output_trans ⟨39, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_27] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_29 : Run.Steps v2EquivF_comp tr 21 tLog_29 :=
  .push ⟨42, by decide⟩ tSteps_28 tProd_28 (by rw [tKey_28]; change some (transDig ⟨40, by decide⟩) = some (output tr ⟨40, by decide⟩); rw [tr_output_trans ⟨40, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_28] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_30 : Run.Steps v2EquivF_comp tr 21 tLog_30 :=
  .push ⟨43, by decide⟩ tSteps_29 tProd_29 (by rw [tKey_29]; change some (transDig ⟨42, by decide⟩) = some (output tr ⟨42, by decide⟩); rw [tr_output_trans ⟨42, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_29] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_31 : Run.Steps v2EquivF_comp tr 21 tLog_31 :=
  .push ⟨45, by decide⟩ tSteps_30 tProd_30 (by rw [tKey_30]; change some (transDig ⟨43, by decide⟩) = some (output tr ⟨43, by decide⟩); rw [tr_output_trans ⟨43, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_30] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_32 : Run.Steps v2EquivF_comp tr 31 tLog_32 :=
  .push ⟨46, by decide⟩ tSteps_31 tProd_31 (by rw [tKey_31]; change some (transDig ⟨45, by decide⟩) = some (output tr ⟨45, by decide⟩); rw [tr_output_trans ⟨45, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_31] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem tSteps_33 : Run.Steps v2EquivF_comp tr 31 tLog_33 :=
  .push ⟨48, by decide⟩ tSteps_32 tProd_32 (by rw [tKey_32]; change some (transDig ⟨46, by decide⟩) = some (output tr ⟨46, by decide⟩); rw [tr_output_trans ⟨46, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_32] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_34 : Run.Steps v2EquivF_comp tr 41 tLog_34 :=
  .push ⟨49, by decide⟩ tSteps_33 tProd_33 (by rw [tKey_33]; change some (transDig ⟨48, by decide⟩) = some (output tr ⟨48, by decide⟩); rw [tr_output_trans ⟨48, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_33] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem tSteps_35 : Run.Steps v2EquivF_comp tr 41 tLog_35 :=
  .push ⟨51, by decide⟩ tSteps_34 tProd_34 (by rw [tKey_34]; change some (transDig ⟨49, by decide⟩) = some (output tr ⟨49, by decide⟩); rw [tr_output_trans ⟨49, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_34] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_36 : Run.Steps v2EquivF_comp tr 51 tLog_36 :=
  .push ⟨52, by decide⟩ tSteps_35 tProd_35 (by rw [tKey_35]; change some (transDig ⟨51, by decide⟩) = some (output tr ⟨51, by decide⟩); rw [tr_output_trans ⟨51, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_35] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem tSteps_37 : Run.Steps v2EquivF_comp tr 51 tLog_37 :=
  .push ⟨54, by decide⟩ tSteps_36 tProd_36 (by rw [tKey_36]; change some (transDig ⟨52, by decide⟩) = some (output tr ⟨52, by decide⟩); rw [tr_output_trans ⟨52, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_36] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_38 : Run.Steps v2EquivF_comp tr 52 tLog_38 :=
  .push ⟨55, by decide⟩ tSteps_37 tProd_37 (by rw [tKey_37]; change some (transDig ⟨54, by decide⟩) = some (output tr ⟨54, by decide⟩); rw [tr_output_trans ⟨54, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_37] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem tSteps_39 : Run.Steps v2EquivF_comp tr 52 tLog_39 :=
  .push ⟨57, by decide⟩ tSteps_38 tProd_38 (by rw [tKey_38]; change some (transDig ⟨55, by decide⟩) = some (output tr ⟨55, by decide⟩); rw [tr_output_trans ⟨55, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_38] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_40 : Run.Steps v2EquivF_comp tr 53 tLog_40 :=
  .push ⟨58, by decide⟩ tSteps_39 tProd_39 (by rw [tKey_39]; change some (transDig ⟨57, by decide⟩) = some (output tr ⟨57, by decide⟩); rw [tr_output_trans ⟨57, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_39] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem tSteps_41 : Run.Steps v2EquivF_comp tr 53 tLog_41 :=
  .push ⟨60, by decide⟩ tSteps_40 tProd_40 (by rw [tKey_40]; change some (transDig ⟨58, by decide⟩) = some (output tr ⟨58, by decide⟩); rw [tr_output_trans ⟨58, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_40] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_42 : Run.Steps v2EquivF_comp tr 54 tLog_42 :=
  .push ⟨61, by decide⟩ tSteps_41 tProd_41 (by rw [tKey_41]; change some (transDig ⟨60, by decide⟩) = some (output tr ⟨60, by decide⟩); rw [tr_output_trans ⟨60, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_41] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem tSteps_43 : Run.Steps v2EquivF_comp tr 54 tLog_43 :=
  .push ⟨63, by decide⟩ tSteps_42 tProd_42 (by rw [tKey_42]; change some (transDig ⟨61, by decide⟩) = some (output tr ⟨61, by decide⟩); rw [tr_output_trans ⟨61, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_42] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_44 : Run.Steps v2EquivF_comp tr 55 tLog_44 :=
  .push ⟨64, by decide⟩ tSteps_43 tProd_43 (by rw [tKey_43]; change some (transDig ⟨63, by decide⟩) = some (output tr ⟨63, by decide⟩); rw [tr_output_trans ⟨63, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_43] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem tSteps_45 : Run.Steps v2EquivF_comp tr 55 tLog_45 :=
  .push ⟨66, by decide⟩ tSteps_44 tProd_44 (by rw [tKey_44]; change some (transDig ⟨64, by decide⟩) = some (output tr ⟨64, by decide⟩); rw [tr_output_trans ⟨64, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_44] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_46 : Run.Steps v2EquivF_comp tr 56 tLog_46 :=
  .push ⟨67, by decide⟩ tSteps_45 tProd_45 (by rw [tKey_45]; change some (transDig ⟨66, by decide⟩) = some (output tr ⟨66, by decide⟩); rw [tr_output_trans ⟨66, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_45] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem tSteps_47 : Run.Steps v2EquivF_comp tr 56 tLog_47 :=
  .push ⟨69, by decide⟩ tSteps_46 tProd_46 (by rw [tKey_46]; change some (transDig ⟨67, by decide⟩) = some (output tr ⟨67, by decide⟩); rw [tr_output_trans ⟨67, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_46] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_48 : Run.Steps v2EquivF_comp tr 57 tLog_48 :=
  .push ⟨70, by decide⟩ tSteps_47 tProd_47 (by rw [tKey_47]; change some (transDig ⟨69, by decide⟩) = some (output tr ⟨69, by decide⟩); rw [tr_output_trans ⟨69, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_47] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem tSteps_49 : Run.Steps v2EquivF_comp tr 57 tLog_49 :=
  .push ⟨72, by decide⟩ tSteps_48 tProd_48 (by rw [tKey_48]; change some (transDig ⟨70, by decide⟩) = some (output tr ⟨70, by decide⟩); rw [tr_output_trans ⟨70, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_48] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_50 : Run.Steps v2EquivF_comp tr 58 tLog_50 :=
  .push ⟨73, by decide⟩ tSteps_49 tProd_49 (by rw [tKey_49]; change some (transDig ⟨72, by decide⟩) = some (output tr ⟨72, by decide⟩); rw [tr_output_trans ⟨72, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_49] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem tSteps_51 : Run.Steps v2EquivF_comp tr 58 tLog_51 :=
  .push ⟨75, by decide⟩ tSteps_50 tProd_50 (by rw [tKey_50]; change some (transDig ⟨73, by decide⟩) = some (output tr ⟨73, by decide⟩); rw [tr_output_trans ⟨73, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_50] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_52 : Run.Steps v2EquivF_comp tr 59 tLog_52 :=
  .push ⟨76, by decide⟩ tSteps_51 tProd_51 (by rw [tKey_51]; change some (transDig ⟨75, by decide⟩) = some (output tr ⟨75, by decide⟩); rw [tr_output_trans ⟨75, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_51] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem tSteps_53 : Run.Steps v2EquivF_comp tr 59 tLog_53 :=
  .push ⟨78, by decide⟩ tSteps_52 tProd_52 (by rw [tKey_52]; change some (transDig ⟨76, by decide⟩) = some (output tr ⟨76, by decide⟩); rw [tr_output_trans ⟨76, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_52] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_54 : Run.Steps v2EquivF_comp tr 60 tLog_54 :=
  .push ⟨79, by decide⟩ tSteps_53 tProd_53 (by rw [tKey_53]; change some (transDig ⟨78, by decide⟩) = some (output tr ⟨78, by decide⟩); rw [tr_output_trans ⟨78, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_53] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem tSteps_55 : Run.Steps v2EquivF_comp tr 60 tLog_55 :=
  .push ⟨81, by decide⟩ tSteps_54 tProd_54 (by rw [tKey_54]; change some (transDig ⟨79, by decide⟩) = some (output tr ⟨79, by decide⟩); rw [tr_output_trans ⟨79, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_54] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_56 : Run.Steps v2EquivF_comp tr 61 tLog_56 :=
  .push ⟨82, by decide⟩ tSteps_55 tProd_55 (by rw [tKey_55]; change some (transDig ⟨81, by decide⟩) = some (output tr ⟨81, by decide⟩); rw [tr_output_trans ⟨81, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_55] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem tSteps_57 : Run.Steps v2EquivF_comp tr 61 tLog_57 :=
  .push ⟨86, by decide⟩ tSteps_56 tProd_56 (by rw [tKey_56]; change some (transDig ⟨82, by decide⟩) = some (output tr ⟨82, by decide⟩); rw [tr_output_trans ⟨82, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_56] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_58 : Run.Steps v2EquivF_comp tr 61 tLog_58 :=
  .push ⟨87, by decide⟩ tSteps_57 tProd_57 (by rw [tKey_57]; change some (transDig ⟨86, by decide⟩) = some (output tr ⟨86, by decide⟩); rw [tr_output_trans ⟨86, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_57] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_59 : Run.Steps v2EquivF_comp tr 71 tLog_59 :=
  .push ⟨88, by decide⟩ tSteps_58 tProd_58 (by rw [tKey_58]; change some (transDig ⟨87, by decide⟩) = some (output tr ⟨87, by decide⟩); rw [tr_output_trans ⟨87, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_58] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem tSteps_60 : Run.Steps v2EquivF_comp tr 71 tLog_60 :=
  .push ⟨147, by decide⟩ tSteps_59 tProd_59 (by rw [tKey_59]; change some (transDig ⟨88, by decide⟩) = some (output tr ⟨88, by decide⟩); rw [tr_output_trans ⟨88, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_59] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_61 : Run.Steps v2EquivF_comp tr 81 tLog_61 :=
  .push ⟨148, by decide⟩ tSteps_60 tProd_60 (by rw [tKey_60]; change some (transDig ⟨147, by decide⟩) = some (output tr ⟨147, by decide⟩); rw [tr_output_trans ⟨147, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_60] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem tSteps_62 : Run.Steps v2EquivF_comp tr 81 tLog_62 :=
  .push ⟨150, by decide⟩ tSteps_61 tProd_61 (by rw [tKey_61]; change some (transDig ⟨148, by decide⟩) = some (output tr ⟨148, by decide⟩); rw [tr_output_trans ⟨148, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_61] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_63 : Run.Steps v2EquivF_comp tr 91 tLog_63 :=
  .push ⟨151, by decide⟩ tSteps_62 tProd_62 (by rw [tKey_62]; change some (transDig ⟨150, by decide⟩) = some (output tr ⟨150, by decide⟩); rw [tr_output_trans ⟨150, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_62] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem tSteps_64 : Run.Steps v2EquivF_comp tr 91 tLog_64 :=
  .push ⟨154, by decide⟩ tSteps_63 tProd_63 (by rw [tKey_63]; change some (transDig ⟨151, by decide⟩) = some (output tr ⟨151, by decide⟩); rw [tr_output_trans ⟨151, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_63] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_65 : Run.Steps v2EquivF_comp tr 101 tLog_65 :=
  .push ⟨155, by decide⟩ tSteps_64 tProd_64 (by rw [tKey_64]; change some (transDig ⟨154, by decide⟩) = some (output tr ⟨154, by decide⟩); rw [tr_output_trans ⟨154, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_64] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem tSteps_66 : Run.Steps v2EquivF_comp tr 101 tLog_66 :=
  .push ⟨158, by decide⟩ tSteps_65 tProd_65 (by rw [tKey_65]; change some (transDig ⟨155, by decide⟩) = some (output tr ⟨155, by decide⟩); rw [tr_output_trans ⟨155, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_65] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_67 : Run.Steps v2EquivF_comp tr 111 tLog_67 :=
  .push ⟨159, by decide⟩ tSteps_66 tProd_66 (by rw [tKey_66]; change some (transDig ⟨158, by decide⟩) = some (output tr ⟨158, by decide⟩); rw [tr_output_trans ⟨158, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_66] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem tSteps_68 : Run.Steps v2EquivF_comp tr 111 tLog_68 :=
  .push ⟨161, by decide⟩ tSteps_67 tProd_67 (by rw [tKey_67]; change some (transDig ⟨159, by decide⟩) = some (output tr ⟨159, by decide⟩); rw [tr_output_trans ⟨159, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_67] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_69 : Run.Steps v2EquivF_comp tr 111 tLog_69 :=
  .push ⟨163, by decide⟩ tSteps_68 tProd_68 (by rw [tKey_68]; change some (transDig ⟨161, by decide⟩) = some (output tr ⟨161, by decide⟩); rw [tr_output_trans ⟨161, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_68] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_70 : Run.Steps v2EquivF_comp tr 111 tLog_70 :=
  .push ⟨165, by decide⟩ tSteps_69 tProd_69 (by rw [tKey_69]; change some (transDig ⟨163, by decide⟩) = some (output tr ⟨163, by decide⟩); rw [tr_output_trans ⟨163, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_69] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_71 : Run.Steps v2EquivF_comp tr 121 tLog_71 :=
  .push ⟨166, by decide⟩ tSteps_70 tProd_70 (by rw [tKey_70]; change some (transDig ⟨165, by decide⟩) = some (output tr ⟨165, by decide⟩); rw [tr_output_trans ⟨165, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_70] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem tSteps_72 : Run.Steps v2EquivF_comp tr 121 tLog_72 :=
  .push ⟨168, by decide⟩ tSteps_71 tProd_71 (by rw [tKey_71]; change some (transDig ⟨166, by decide⟩) = some (output tr ⟨166, by decide⟩); rw [tr_output_trans ⟨166, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_71] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_73 : Run.Steps v2EquivF_comp tr 131 tLog_73 :=
  .push ⟨169, by decide⟩ tSteps_72 tProd_72 (by rw [tKey_72]; change some (transDig ⟨168, by decide⟩) = some (output tr ⟨168, by decide⟩); rw [tr_output_trans ⟨168, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_72] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem tSteps_74 : Run.Steps v2EquivF_comp tr 131 tLog_74 :=
  .push ⟨171, by decide⟩ tSteps_73 tProd_73 (by rw [tKey_73]; change some (transDig ⟨169, by decide⟩) = some (output tr ⟨169, by decide⟩); rw [tr_output_trans ⟨169, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_73] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_75 : Run.Steps v2EquivF_comp tr 141 tLog_75 :=
  .push ⟨172, by decide⟩ tSteps_74 tProd_74 (by rw [tKey_74]; change some (transDig ⟨171, by decide⟩) = some (output tr ⟨171, by decide⟩); rw [tr_output_trans ⟨171, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_74] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem tSteps_76 : Run.Steps v2EquivF_comp tr 141 tLog_76 :=
  .push ⟨174, by decide⟩ tSteps_75 tProd_75 (by rw [tKey_75]; change some (transDig ⟨172, by decide⟩) = some (output tr ⟨172, by decide⟩); rw [tr_output_trans ⟨172, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_75] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_77 : Run.Steps v2EquivF_comp tr 142 tLog_77 :=
  .push ⟨175, by decide⟩ tSteps_76 tProd_76 (by rw [tKey_76]; change some (transDig ⟨174, by decide⟩) = some (output tr ⟨174, by decide⟩); rw [tr_output_trans ⟨174, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_76] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem tSteps_78 : Run.Steps v2EquivF_comp tr 142 tLog_78 :=
  .push ⟨177, by decide⟩ tSteps_77 tProd_77 (by rw [tKey_77]; change some (transDig ⟨175, by decide⟩) = some (output tr ⟨175, by decide⟩); rw [tr_output_trans ⟨175, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_77] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_79 : Run.Steps v2EquivF_comp tr 143 tLog_79 :=
  .push ⟨178, by decide⟩ tSteps_78 tProd_78 (by rw [tKey_78]; change some (transDig ⟨177, by decide⟩) = some (output tr ⟨177, by decide⟩); rw [tr_output_trans ⟨177, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_78] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem tSteps_80 : Run.Steps v2EquivF_comp tr 143 tLog_80 :=
  .push ⟨180, by decide⟩ tSteps_79 tProd_79 (by rw [tKey_79]; change some (transDig ⟨178, by decide⟩) = some (output tr ⟨178, by decide⟩); rw [tr_output_trans ⟨178, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_79] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_81 : Run.Steps v2EquivF_comp tr 144 tLog_81 :=
  .push ⟨181, by decide⟩ tSteps_80 tProd_80 (by rw [tKey_80]; change some (transDig ⟨180, by decide⟩) = some (output tr ⟨180, by decide⟩); rw [tr_output_trans ⟨180, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_80] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem tSteps_82 : Run.Steps v2EquivF_comp tr 144 tLog_82 :=
  .push ⟨183, by decide⟩ tSteps_81 tProd_81 (by rw [tKey_81]; change some (transDig ⟨181, by decide⟩) = some (output tr ⟨181, by decide⟩); rw [tr_output_trans ⟨181, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_81] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_83 : Run.Steps v2EquivF_comp tr 145 tLog_83 :=
  .push ⟨184, by decide⟩ tSteps_82 tProd_82 (by rw [tKey_82]; change some (transDig ⟨183, by decide⟩) = some (output tr ⟨183, by decide⟩); rw [tr_output_trans ⟨183, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_82] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem tSteps_84 : Run.Steps v2EquivF_comp tr 145 tLog_84 :=
  .push ⟨186, by decide⟩ tSteps_83 tProd_83 (by rw [tKey_83]; change some (transDig ⟨184, by decide⟩) = some (output tr ⟨184, by decide⟩); rw [tr_output_trans ⟨184, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_83] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))
private theorem tSteps_85 : Run.Steps v2EquivF_comp tr 146 tLog_85 :=
  .push ⟨187, by decide⟩ tSteps_84 tProd_84 (by rw [tKey_84]; change some (transDig ⟨186, by decide⟩) = some (output tr ⟨186, by decide⟩); rw [tr_output_trans ⟨186, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_84] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact ⟨by decide, by decide⟩)
private theorem tSteps_86 : Run.Steps v2EquivF_comp tr 146 tLog_86 :=
  .push ⟨189, by decide⟩ tSteps_85 tProd_85 (by rw [tKey_85]; change some (transDig ⟨187, by decide⟩) = some (output tr ⟨187, by decide⟩); rw [tr_output_trans ⟨187, by decide⟩]; rfl) (by decide) (fun i k hk hlab => by rw [tKey_85] at hlab; simp only [Sequential.label, decide_eq_true_eq] at hlab; obtain ⟨rfl, rfl⟩ := hlab; exact absurd hk (by decide))

theorem tFindSlot_copy_0 :
    findSlot tr .copy 0 tLog = some ⟨⟨0, by decide⟩, 0, tRoot1, tLog_0⟩ := by
  change findSlot tr .copy 0 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_85 (Or.inr (by decide))]
  rw [tLog_85, tFindSlot_ne .copy .finalRounds 0 5 _ _ _ _ tKey_84 (Or.inl (by decide))]
  rw [tLog_84, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_83 (Or.inr (by decide))]
  rw [tLog_83, tFindSlot_ne .copy .finalRounds 0 4 _ _ _ _ tKey_82 (Or.inl (by decide))]
  rw [tLog_82, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_81 (Or.inr (by decide))]
  rw [tLog_81, tFindSlot_ne .copy .finalRounds 0 3 _ _ _ _ tKey_80 (Or.inl (by decide))]
  rw [tLog_80, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_79 (Or.inr (by decide))]
  rw [tLog_79, tFindSlot_ne .copy .finalRounds 0 2 _ _ _ _ tKey_78 (Or.inl (by decide))]
  rw [tLog_78, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_77 (Or.inr (by decide))]
  rw [tLog_77, tFindSlot_ne .copy .finalRounds 0 1 _ _ _ _ tKey_76 (Or.inl (by decide))]
  rw [tLog_76, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_75 (Or.inr (by decide))]
  rw [tLog_75, tFindSlot_ne .copy .finalRounds 0 0 _ _ _ _ tKey_74 (Or.inl (by decide))]
  rw [tLog_74, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_73 (Or.inr (by decide))]
  rw [tLog_73, tFindSlot_ne .copy .finalBatch 0 0 _ _ _ _ tKey_72 (Or.inl (by decide))]
  rw [tLog_72, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_71 (Or.inr (by decide))]
  rw [tLog_71, tFindSlot_ne .copy .residual 0 0 _ _ _ _ tKey_70 (Or.inl (by decide))]
  rw [tLog_70, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_69 (Or.inr (by decide))]
  rw [tLog_69, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_68 (Or.inr (by decide))]
  rw [tLog_68, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_67 (Or.inr (by decide))]
  rw [tLog_67, tFindSlot_ne .copy .queries 0 0 _ _ _ _ tKey_66 (Or.inl (by decide))]
  rw [tLog_66, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_65 (Or.inr (by decide))]
  rw [tLog_65, tFindSlot_ne .copy .fold₁ 0 0 _ _ _ _ tKey_64 (Or.inl (by decide))]
  rw [tLog_64, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_63 (Or.inr (by decide))]
  rw [tLog_63, tFindSlot_ne .copy .fold₀ 0 0 _ _ _ _ tKey_62 (Or.inl (by decide))]
  rw [tLog_62, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_61 (Or.inr (by decide))]
  rw [tLog_61, tFindSlot_ne .copy .kappa 0 0 _ _ _ _ tKey_60 (Or.inl (by decide))]
  rw [tLog_60, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_59 (Or.inr (by decide))]
  rw [tLog_59, tFindSlot_ne .copy .affineBatch 0 0 _ _ _ _ tKey_58 (Or.inl (by decide))]
  rw [tLog_58, tFindSlot_ne .copy .copy 0 5 _ _ _ _ tKey_57 (Or.inr (by decide))]
  rw [tLog_57, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_56 (Or.inr (by decide))]
  rw [tLog_56, tFindSlot_ne .copy .ood 0 0 _ _ _ _ tKey_55 (Or.inl (by decide))]
  rw [tLog_55, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_54 (Or.inr (by decide))]
  rw [tLog_54, tFindSlot_ne .copy .masked 0 9 _ _ _ _ tKey_53 (Or.inl (by decide))]
  rw [tLog_53, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_52 (Or.inr (by decide))]
  rw [tLog_52, tFindSlot_ne .copy .masked 0 8 _ _ _ _ tKey_51 (Or.inl (by decide))]
  rw [tLog_51, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_50 (Or.inr (by decide))]
  rw [tLog_50, tFindSlot_ne .copy .masked 0 7 _ _ _ _ tKey_49 (Or.inl (by decide))]
  rw [tLog_49, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_48 (Or.inr (by decide))]
  rw [tLog_48, tFindSlot_ne .copy .masked 0 6 _ _ _ _ tKey_47 (Or.inl (by decide))]
  rw [tLog_47, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_46 (Or.inr (by decide))]
  rw [tLog_46, tFindSlot_ne .copy .masked 0 5 _ _ _ _ tKey_45 (Or.inl (by decide))]
  rw [tLog_45, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_44 (Or.inr (by decide))]
  rw [tLog_44, tFindSlot_ne .copy .masked 0 4 _ _ _ _ tKey_43 (Or.inl (by decide))]
  rw [tLog_43, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_42 (Or.inr (by decide))]
  rw [tLog_42, tFindSlot_ne .copy .masked 0 3 _ _ _ _ tKey_41 (Or.inl (by decide))]
  rw [tLog_41, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_40 (Or.inr (by decide))]
  rw [tLog_40, tFindSlot_ne .copy .masked 0 2 _ _ _ _ tKey_39 (Or.inl (by decide))]
  rw [tLog_39, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_38 (Or.inr (by decide))]
  rw [tLog_38, tFindSlot_ne .copy .masked 0 1 _ _ _ _ tKey_37 (Or.inl (by decide))]
  rw [tLog_37, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_36 (Or.inr (by decide))]
  rw [tLog_36, tFindSlot_ne .copy .masked 0 0 _ _ _ _ tKey_35 (Or.inl (by decide))]
  rw [tLog_35, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_34 (Or.inr (by decide))]
  rw [tLog_34, tFindSlot_ne .copy .eta 0 0 _ _ _ _ tKey_33 (Or.inl (by decide))]
  rw [tLog_33, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_32 (Or.inr (by decide))]
  rw [tLog_32, tFindSlot_ne .copy .mu 0 0 _ _ _ _ tKey_31 (Or.inl (by decide))]
  rw [tLog_31, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_30 (Or.inr (by decide))]
  rw [tLog_30, tFindSlot_ne .copy .equality 0 9 _ _ _ _ tKey_29 (Or.inl (by decide))]
  rw [tLog_29, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_28 (Or.inr (by decide))]
  rw [tLog_28, tFindSlot_ne .copy .equality 0 8 _ _ _ _ tKey_27 (Or.inl (by decide))]
  rw [tLog_27, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_26 (Or.inr (by decide))]
  rw [tLog_26, tFindSlot_ne .copy .equality 0 7 _ _ _ _ tKey_25 (Or.inl (by decide))]
  rw [tLog_25, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_24 (Or.inr (by decide))]
  rw [tLog_24, tFindSlot_ne .copy .equality 0 6 _ _ _ _ tKey_23 (Or.inl (by decide))]
  rw [tLog_23, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_22 (Or.inr (by decide))]
  rw [tLog_22, tFindSlot_ne .copy .equality 0 5 _ _ _ _ tKey_21 (Or.inl (by decide))]
  rw [tLog_21, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_20 (Or.inr (by decide))]
  rw [tLog_20, tFindSlot_ne .copy .equality 0 4 _ _ _ _ tKey_19 (Or.inl (by decide))]
  rw [tLog_19, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_18 (Or.inr (by decide))]
  rw [tLog_18, tFindSlot_ne .copy .equality 0 3 _ _ _ _ tKey_17 (Or.inl (by decide))]
  rw [tLog_17, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_16 (Or.inr (by decide))]
  rw [tLog_16, tFindSlot_ne .copy .equality 0 2 _ _ _ _ tKey_15 (Or.inl (by decide))]
  rw [tLog_15, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_14 (Or.inr (by decide))]
  rw [tLog_14, tFindSlot_ne .copy .equality 0 1 _ _ _ _ tKey_13 (Or.inl (by decide))]
  rw [tLog_13, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_12 (Or.inr (by decide))]
  rw [tLog_12, tFindSlot_ne .copy .equality 0 0 _ _ _ _ tKey_11 (Or.inl (by decide))]
  rw [tLog_11, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_10 (Or.inr (by decide))]
  rw [tLog_10, tFindSlot_ne .copy .theta 0 0 _ _ _ _ tKey_9 (Or.inl (by decide))]
  rw [tLog_9, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_8 (Or.inr (by decide))]
  rw [tLog_8, tFindSlot_ne .copy .copy 0 4 _ _ _ _ tKey_7 (Or.inr (by decide))]
  rw [tLog_7, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_6 (Or.inr (by decide))]
  rw [tLog_6, tFindSlot_ne .copy .copy 0 3 _ _ _ _ tKey_5 (Or.inr (by decide))]
  rw [tLog_5, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_4 (Or.inr (by decide))]
  rw [tLog_4, tFindSlot_ne .copy .copy 0 2 _ _ _ _ tKey_3 (Or.inr (by decide))]
  rw [tLog_3, tFindSlot_ne .copy .copy 0 6 _ _ _ _ tKey_2 (Or.inr (by decide))]
  rw [tLog_2, tFindSlot_ne .copy .copy 0 1 _ _ _ _ tKey_1 (Or.inr (by decide))]
  rw [tLog_1, tFindSlot_eq .copy 0 _ _ _ _ tKey_0]
theorem tFindSlot_copy_1 :
    findSlot tr .copy 1 tLog = some ⟨⟨1, by decide⟩, (transDig ⟨0, by decide⟩), 0, tLog_1⟩ := by
  change findSlot tr .copy 1 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_85 (Or.inr (by decide))]
  rw [tLog_85, tFindSlot_ne .copy .finalRounds 1 5 _ _ _ _ tKey_84 (Or.inl (by decide))]
  rw [tLog_84, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_83 (Or.inr (by decide))]
  rw [tLog_83, tFindSlot_ne .copy .finalRounds 1 4 _ _ _ _ tKey_82 (Or.inl (by decide))]
  rw [tLog_82, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_81 (Or.inr (by decide))]
  rw [tLog_81, tFindSlot_ne .copy .finalRounds 1 3 _ _ _ _ tKey_80 (Or.inl (by decide))]
  rw [tLog_80, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_79 (Or.inr (by decide))]
  rw [tLog_79, tFindSlot_ne .copy .finalRounds 1 2 _ _ _ _ tKey_78 (Or.inl (by decide))]
  rw [tLog_78, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_77 (Or.inr (by decide))]
  rw [tLog_77, tFindSlot_ne .copy .finalRounds 1 1 _ _ _ _ tKey_76 (Or.inl (by decide))]
  rw [tLog_76, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_75 (Or.inr (by decide))]
  rw [tLog_75, tFindSlot_ne .copy .finalRounds 1 0 _ _ _ _ tKey_74 (Or.inl (by decide))]
  rw [tLog_74, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_73 (Or.inr (by decide))]
  rw [tLog_73, tFindSlot_ne .copy .finalBatch 1 0 _ _ _ _ tKey_72 (Or.inl (by decide))]
  rw [tLog_72, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_71 (Or.inr (by decide))]
  rw [tLog_71, tFindSlot_ne .copy .residual 1 0 _ _ _ _ tKey_70 (Or.inl (by decide))]
  rw [tLog_70, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_69 (Or.inr (by decide))]
  rw [tLog_69, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_68 (Or.inr (by decide))]
  rw [tLog_68, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_67 (Or.inr (by decide))]
  rw [tLog_67, tFindSlot_ne .copy .queries 1 0 _ _ _ _ tKey_66 (Or.inl (by decide))]
  rw [tLog_66, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_65 (Or.inr (by decide))]
  rw [tLog_65, tFindSlot_ne .copy .fold₁ 1 0 _ _ _ _ tKey_64 (Or.inl (by decide))]
  rw [tLog_64, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_63 (Or.inr (by decide))]
  rw [tLog_63, tFindSlot_ne .copy .fold₀ 1 0 _ _ _ _ tKey_62 (Or.inl (by decide))]
  rw [tLog_62, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_61 (Or.inr (by decide))]
  rw [tLog_61, tFindSlot_ne .copy .kappa 1 0 _ _ _ _ tKey_60 (Or.inl (by decide))]
  rw [tLog_60, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_59 (Or.inr (by decide))]
  rw [tLog_59, tFindSlot_ne .copy .affineBatch 1 0 _ _ _ _ tKey_58 (Or.inl (by decide))]
  rw [tLog_58, tFindSlot_ne .copy .copy 1 5 _ _ _ _ tKey_57 (Or.inr (by decide))]
  rw [tLog_57, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_56 (Or.inr (by decide))]
  rw [tLog_56, tFindSlot_ne .copy .ood 1 0 _ _ _ _ tKey_55 (Or.inl (by decide))]
  rw [tLog_55, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_54 (Or.inr (by decide))]
  rw [tLog_54, tFindSlot_ne .copy .masked 1 9 _ _ _ _ tKey_53 (Or.inl (by decide))]
  rw [tLog_53, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_52 (Or.inr (by decide))]
  rw [tLog_52, tFindSlot_ne .copy .masked 1 8 _ _ _ _ tKey_51 (Or.inl (by decide))]
  rw [tLog_51, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_50 (Or.inr (by decide))]
  rw [tLog_50, tFindSlot_ne .copy .masked 1 7 _ _ _ _ tKey_49 (Or.inl (by decide))]
  rw [tLog_49, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_48 (Or.inr (by decide))]
  rw [tLog_48, tFindSlot_ne .copy .masked 1 6 _ _ _ _ tKey_47 (Or.inl (by decide))]
  rw [tLog_47, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_46 (Or.inr (by decide))]
  rw [tLog_46, tFindSlot_ne .copy .masked 1 5 _ _ _ _ tKey_45 (Or.inl (by decide))]
  rw [tLog_45, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_44 (Or.inr (by decide))]
  rw [tLog_44, tFindSlot_ne .copy .masked 1 4 _ _ _ _ tKey_43 (Or.inl (by decide))]
  rw [tLog_43, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_42 (Or.inr (by decide))]
  rw [tLog_42, tFindSlot_ne .copy .masked 1 3 _ _ _ _ tKey_41 (Or.inl (by decide))]
  rw [tLog_41, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_40 (Or.inr (by decide))]
  rw [tLog_40, tFindSlot_ne .copy .masked 1 2 _ _ _ _ tKey_39 (Or.inl (by decide))]
  rw [tLog_39, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_38 (Or.inr (by decide))]
  rw [tLog_38, tFindSlot_ne .copy .masked 1 1 _ _ _ _ tKey_37 (Or.inl (by decide))]
  rw [tLog_37, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_36 (Or.inr (by decide))]
  rw [tLog_36, tFindSlot_ne .copy .masked 1 0 _ _ _ _ tKey_35 (Or.inl (by decide))]
  rw [tLog_35, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_34 (Or.inr (by decide))]
  rw [tLog_34, tFindSlot_ne .copy .eta 1 0 _ _ _ _ tKey_33 (Or.inl (by decide))]
  rw [tLog_33, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_32 (Or.inr (by decide))]
  rw [tLog_32, tFindSlot_ne .copy .mu 1 0 _ _ _ _ tKey_31 (Or.inl (by decide))]
  rw [tLog_31, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_30 (Or.inr (by decide))]
  rw [tLog_30, tFindSlot_ne .copy .equality 1 9 _ _ _ _ tKey_29 (Or.inl (by decide))]
  rw [tLog_29, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_28 (Or.inr (by decide))]
  rw [tLog_28, tFindSlot_ne .copy .equality 1 8 _ _ _ _ tKey_27 (Or.inl (by decide))]
  rw [tLog_27, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_26 (Or.inr (by decide))]
  rw [tLog_26, tFindSlot_ne .copy .equality 1 7 _ _ _ _ tKey_25 (Or.inl (by decide))]
  rw [tLog_25, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_24 (Or.inr (by decide))]
  rw [tLog_24, tFindSlot_ne .copy .equality 1 6 _ _ _ _ tKey_23 (Or.inl (by decide))]
  rw [tLog_23, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_22 (Or.inr (by decide))]
  rw [tLog_22, tFindSlot_ne .copy .equality 1 5 _ _ _ _ tKey_21 (Or.inl (by decide))]
  rw [tLog_21, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_20 (Or.inr (by decide))]
  rw [tLog_20, tFindSlot_ne .copy .equality 1 4 _ _ _ _ tKey_19 (Or.inl (by decide))]
  rw [tLog_19, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_18 (Or.inr (by decide))]
  rw [tLog_18, tFindSlot_ne .copy .equality 1 3 _ _ _ _ tKey_17 (Or.inl (by decide))]
  rw [tLog_17, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_16 (Or.inr (by decide))]
  rw [tLog_16, tFindSlot_ne .copy .equality 1 2 _ _ _ _ tKey_15 (Or.inl (by decide))]
  rw [tLog_15, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_14 (Or.inr (by decide))]
  rw [tLog_14, tFindSlot_ne .copy .equality 1 1 _ _ _ _ tKey_13 (Or.inl (by decide))]
  rw [tLog_13, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_12 (Or.inr (by decide))]
  rw [tLog_12, tFindSlot_ne .copy .equality 1 0 _ _ _ _ tKey_11 (Or.inl (by decide))]
  rw [tLog_11, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_10 (Or.inr (by decide))]
  rw [tLog_10, tFindSlot_ne .copy .theta 1 0 _ _ _ _ tKey_9 (Or.inl (by decide))]
  rw [tLog_9, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_8 (Or.inr (by decide))]
  rw [tLog_8, tFindSlot_ne .copy .copy 1 4 _ _ _ _ tKey_7 (Or.inr (by decide))]
  rw [tLog_7, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_6 (Or.inr (by decide))]
  rw [tLog_6, tFindSlot_ne .copy .copy 1 3 _ _ _ _ tKey_5 (Or.inr (by decide))]
  rw [tLog_5, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_4 (Or.inr (by decide))]
  rw [tLog_4, tFindSlot_ne .copy .copy 1 2 _ _ _ _ tKey_3 (Or.inr (by decide))]
  rw [tLog_3, tFindSlot_ne .copy .copy 1 6 _ _ _ _ tKey_2 (Or.inr (by decide))]
  rw [tLog_2, tFindSlot_eq .copy 1 _ _ _ _ tKey_1]
theorem tFindSlot_copy_2 :
    findSlot tr .copy 2 tLog = some ⟨⟨4, by decide⟩, (transDig ⟨3, by decide⟩), 0, tLog_3⟩ := by
  change findSlot tr .copy 2 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_85 (Or.inr (by decide))]
  rw [tLog_85, tFindSlot_ne .copy .finalRounds 2 5 _ _ _ _ tKey_84 (Or.inl (by decide))]
  rw [tLog_84, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_83 (Or.inr (by decide))]
  rw [tLog_83, tFindSlot_ne .copy .finalRounds 2 4 _ _ _ _ tKey_82 (Or.inl (by decide))]
  rw [tLog_82, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_81 (Or.inr (by decide))]
  rw [tLog_81, tFindSlot_ne .copy .finalRounds 2 3 _ _ _ _ tKey_80 (Or.inl (by decide))]
  rw [tLog_80, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_79 (Or.inr (by decide))]
  rw [tLog_79, tFindSlot_ne .copy .finalRounds 2 2 _ _ _ _ tKey_78 (Or.inl (by decide))]
  rw [tLog_78, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_77 (Or.inr (by decide))]
  rw [tLog_77, tFindSlot_ne .copy .finalRounds 2 1 _ _ _ _ tKey_76 (Or.inl (by decide))]
  rw [tLog_76, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_75 (Or.inr (by decide))]
  rw [tLog_75, tFindSlot_ne .copy .finalRounds 2 0 _ _ _ _ tKey_74 (Or.inl (by decide))]
  rw [tLog_74, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_73 (Or.inr (by decide))]
  rw [tLog_73, tFindSlot_ne .copy .finalBatch 2 0 _ _ _ _ tKey_72 (Or.inl (by decide))]
  rw [tLog_72, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_71 (Or.inr (by decide))]
  rw [tLog_71, tFindSlot_ne .copy .residual 2 0 _ _ _ _ tKey_70 (Or.inl (by decide))]
  rw [tLog_70, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_69 (Or.inr (by decide))]
  rw [tLog_69, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_68 (Or.inr (by decide))]
  rw [tLog_68, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_67 (Or.inr (by decide))]
  rw [tLog_67, tFindSlot_ne .copy .queries 2 0 _ _ _ _ tKey_66 (Or.inl (by decide))]
  rw [tLog_66, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_65 (Or.inr (by decide))]
  rw [tLog_65, tFindSlot_ne .copy .fold₁ 2 0 _ _ _ _ tKey_64 (Or.inl (by decide))]
  rw [tLog_64, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_63 (Or.inr (by decide))]
  rw [tLog_63, tFindSlot_ne .copy .fold₀ 2 0 _ _ _ _ tKey_62 (Or.inl (by decide))]
  rw [tLog_62, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_61 (Or.inr (by decide))]
  rw [tLog_61, tFindSlot_ne .copy .kappa 2 0 _ _ _ _ tKey_60 (Or.inl (by decide))]
  rw [tLog_60, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_59 (Or.inr (by decide))]
  rw [tLog_59, tFindSlot_ne .copy .affineBatch 2 0 _ _ _ _ tKey_58 (Or.inl (by decide))]
  rw [tLog_58, tFindSlot_ne .copy .copy 2 5 _ _ _ _ tKey_57 (Or.inr (by decide))]
  rw [tLog_57, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_56 (Or.inr (by decide))]
  rw [tLog_56, tFindSlot_ne .copy .ood 2 0 _ _ _ _ tKey_55 (Or.inl (by decide))]
  rw [tLog_55, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_54 (Or.inr (by decide))]
  rw [tLog_54, tFindSlot_ne .copy .masked 2 9 _ _ _ _ tKey_53 (Or.inl (by decide))]
  rw [tLog_53, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_52 (Or.inr (by decide))]
  rw [tLog_52, tFindSlot_ne .copy .masked 2 8 _ _ _ _ tKey_51 (Or.inl (by decide))]
  rw [tLog_51, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_50 (Or.inr (by decide))]
  rw [tLog_50, tFindSlot_ne .copy .masked 2 7 _ _ _ _ tKey_49 (Or.inl (by decide))]
  rw [tLog_49, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_48 (Or.inr (by decide))]
  rw [tLog_48, tFindSlot_ne .copy .masked 2 6 _ _ _ _ tKey_47 (Or.inl (by decide))]
  rw [tLog_47, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_46 (Or.inr (by decide))]
  rw [tLog_46, tFindSlot_ne .copy .masked 2 5 _ _ _ _ tKey_45 (Or.inl (by decide))]
  rw [tLog_45, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_44 (Or.inr (by decide))]
  rw [tLog_44, tFindSlot_ne .copy .masked 2 4 _ _ _ _ tKey_43 (Or.inl (by decide))]
  rw [tLog_43, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_42 (Or.inr (by decide))]
  rw [tLog_42, tFindSlot_ne .copy .masked 2 3 _ _ _ _ tKey_41 (Or.inl (by decide))]
  rw [tLog_41, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_40 (Or.inr (by decide))]
  rw [tLog_40, tFindSlot_ne .copy .masked 2 2 _ _ _ _ tKey_39 (Or.inl (by decide))]
  rw [tLog_39, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_38 (Or.inr (by decide))]
  rw [tLog_38, tFindSlot_ne .copy .masked 2 1 _ _ _ _ tKey_37 (Or.inl (by decide))]
  rw [tLog_37, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_36 (Or.inr (by decide))]
  rw [tLog_36, tFindSlot_ne .copy .masked 2 0 _ _ _ _ tKey_35 (Or.inl (by decide))]
  rw [tLog_35, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_34 (Or.inr (by decide))]
  rw [tLog_34, tFindSlot_ne .copy .eta 2 0 _ _ _ _ tKey_33 (Or.inl (by decide))]
  rw [tLog_33, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_32 (Or.inr (by decide))]
  rw [tLog_32, tFindSlot_ne .copy .mu 2 0 _ _ _ _ tKey_31 (Or.inl (by decide))]
  rw [tLog_31, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_30 (Or.inr (by decide))]
  rw [tLog_30, tFindSlot_ne .copy .equality 2 9 _ _ _ _ tKey_29 (Or.inl (by decide))]
  rw [tLog_29, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_28 (Or.inr (by decide))]
  rw [tLog_28, tFindSlot_ne .copy .equality 2 8 _ _ _ _ tKey_27 (Or.inl (by decide))]
  rw [tLog_27, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_26 (Or.inr (by decide))]
  rw [tLog_26, tFindSlot_ne .copy .equality 2 7 _ _ _ _ tKey_25 (Or.inl (by decide))]
  rw [tLog_25, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_24 (Or.inr (by decide))]
  rw [tLog_24, tFindSlot_ne .copy .equality 2 6 _ _ _ _ tKey_23 (Or.inl (by decide))]
  rw [tLog_23, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_22 (Or.inr (by decide))]
  rw [tLog_22, tFindSlot_ne .copy .equality 2 5 _ _ _ _ tKey_21 (Or.inl (by decide))]
  rw [tLog_21, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_20 (Or.inr (by decide))]
  rw [tLog_20, tFindSlot_ne .copy .equality 2 4 _ _ _ _ tKey_19 (Or.inl (by decide))]
  rw [tLog_19, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_18 (Or.inr (by decide))]
  rw [tLog_18, tFindSlot_ne .copy .equality 2 3 _ _ _ _ tKey_17 (Or.inl (by decide))]
  rw [tLog_17, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_16 (Or.inr (by decide))]
  rw [tLog_16, tFindSlot_ne .copy .equality 2 2 _ _ _ _ tKey_15 (Or.inl (by decide))]
  rw [tLog_15, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_14 (Or.inr (by decide))]
  rw [tLog_14, tFindSlot_ne .copy .equality 2 1 _ _ _ _ tKey_13 (Or.inl (by decide))]
  rw [tLog_13, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_12 (Or.inr (by decide))]
  rw [tLog_12, tFindSlot_ne .copy .equality 2 0 _ _ _ _ tKey_11 (Or.inl (by decide))]
  rw [tLog_11, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_10 (Or.inr (by decide))]
  rw [tLog_10, tFindSlot_ne .copy .theta 2 0 _ _ _ _ tKey_9 (Or.inl (by decide))]
  rw [tLog_9, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_8 (Or.inr (by decide))]
  rw [tLog_8, tFindSlot_ne .copy .copy 2 4 _ _ _ _ tKey_7 (Or.inr (by decide))]
  rw [tLog_7, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_6 (Or.inr (by decide))]
  rw [tLog_6, tFindSlot_ne .copy .copy 2 3 _ _ _ _ tKey_5 (Or.inr (by decide))]
  rw [tLog_5, tFindSlot_ne .copy .copy 2 6 _ _ _ _ tKey_4 (Or.inr (by decide))]
  rw [tLog_4, tFindSlot_eq .copy 2 _ _ _ _ tKey_3]
theorem tFindSlot_copy_3 :
    findSlot tr .copy 3 tLog = some ⟨⟨7, by decide⟩, (transDig ⟨6, by decide⟩), 0, tLog_5⟩ := by
  change findSlot tr .copy 3 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_85 (Or.inr (by decide))]
  rw [tLog_85, tFindSlot_ne .copy .finalRounds 3 5 _ _ _ _ tKey_84 (Or.inl (by decide))]
  rw [tLog_84, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_83 (Or.inr (by decide))]
  rw [tLog_83, tFindSlot_ne .copy .finalRounds 3 4 _ _ _ _ tKey_82 (Or.inl (by decide))]
  rw [tLog_82, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_81 (Or.inr (by decide))]
  rw [tLog_81, tFindSlot_ne .copy .finalRounds 3 3 _ _ _ _ tKey_80 (Or.inl (by decide))]
  rw [tLog_80, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_79 (Or.inr (by decide))]
  rw [tLog_79, tFindSlot_ne .copy .finalRounds 3 2 _ _ _ _ tKey_78 (Or.inl (by decide))]
  rw [tLog_78, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_77 (Or.inr (by decide))]
  rw [tLog_77, tFindSlot_ne .copy .finalRounds 3 1 _ _ _ _ tKey_76 (Or.inl (by decide))]
  rw [tLog_76, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_75 (Or.inr (by decide))]
  rw [tLog_75, tFindSlot_ne .copy .finalRounds 3 0 _ _ _ _ tKey_74 (Or.inl (by decide))]
  rw [tLog_74, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_73 (Or.inr (by decide))]
  rw [tLog_73, tFindSlot_ne .copy .finalBatch 3 0 _ _ _ _ tKey_72 (Or.inl (by decide))]
  rw [tLog_72, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_71 (Or.inr (by decide))]
  rw [tLog_71, tFindSlot_ne .copy .residual 3 0 _ _ _ _ tKey_70 (Or.inl (by decide))]
  rw [tLog_70, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_69 (Or.inr (by decide))]
  rw [tLog_69, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_68 (Or.inr (by decide))]
  rw [tLog_68, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_67 (Or.inr (by decide))]
  rw [tLog_67, tFindSlot_ne .copy .queries 3 0 _ _ _ _ tKey_66 (Or.inl (by decide))]
  rw [tLog_66, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_65 (Or.inr (by decide))]
  rw [tLog_65, tFindSlot_ne .copy .fold₁ 3 0 _ _ _ _ tKey_64 (Or.inl (by decide))]
  rw [tLog_64, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_63 (Or.inr (by decide))]
  rw [tLog_63, tFindSlot_ne .copy .fold₀ 3 0 _ _ _ _ tKey_62 (Or.inl (by decide))]
  rw [tLog_62, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_61 (Or.inr (by decide))]
  rw [tLog_61, tFindSlot_ne .copy .kappa 3 0 _ _ _ _ tKey_60 (Or.inl (by decide))]
  rw [tLog_60, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_59 (Or.inr (by decide))]
  rw [tLog_59, tFindSlot_ne .copy .affineBatch 3 0 _ _ _ _ tKey_58 (Or.inl (by decide))]
  rw [tLog_58, tFindSlot_ne .copy .copy 3 5 _ _ _ _ tKey_57 (Or.inr (by decide))]
  rw [tLog_57, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_56 (Or.inr (by decide))]
  rw [tLog_56, tFindSlot_ne .copy .ood 3 0 _ _ _ _ tKey_55 (Or.inl (by decide))]
  rw [tLog_55, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_54 (Or.inr (by decide))]
  rw [tLog_54, tFindSlot_ne .copy .masked 3 9 _ _ _ _ tKey_53 (Or.inl (by decide))]
  rw [tLog_53, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_52 (Or.inr (by decide))]
  rw [tLog_52, tFindSlot_ne .copy .masked 3 8 _ _ _ _ tKey_51 (Or.inl (by decide))]
  rw [tLog_51, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_50 (Or.inr (by decide))]
  rw [tLog_50, tFindSlot_ne .copy .masked 3 7 _ _ _ _ tKey_49 (Or.inl (by decide))]
  rw [tLog_49, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_48 (Or.inr (by decide))]
  rw [tLog_48, tFindSlot_ne .copy .masked 3 6 _ _ _ _ tKey_47 (Or.inl (by decide))]
  rw [tLog_47, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_46 (Or.inr (by decide))]
  rw [tLog_46, tFindSlot_ne .copy .masked 3 5 _ _ _ _ tKey_45 (Or.inl (by decide))]
  rw [tLog_45, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_44 (Or.inr (by decide))]
  rw [tLog_44, tFindSlot_ne .copy .masked 3 4 _ _ _ _ tKey_43 (Or.inl (by decide))]
  rw [tLog_43, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_42 (Or.inr (by decide))]
  rw [tLog_42, tFindSlot_ne .copy .masked 3 3 _ _ _ _ tKey_41 (Or.inl (by decide))]
  rw [tLog_41, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_40 (Or.inr (by decide))]
  rw [tLog_40, tFindSlot_ne .copy .masked 3 2 _ _ _ _ tKey_39 (Or.inl (by decide))]
  rw [tLog_39, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_38 (Or.inr (by decide))]
  rw [tLog_38, tFindSlot_ne .copy .masked 3 1 _ _ _ _ tKey_37 (Or.inl (by decide))]
  rw [tLog_37, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_36 (Or.inr (by decide))]
  rw [tLog_36, tFindSlot_ne .copy .masked 3 0 _ _ _ _ tKey_35 (Or.inl (by decide))]
  rw [tLog_35, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_34 (Or.inr (by decide))]
  rw [tLog_34, tFindSlot_ne .copy .eta 3 0 _ _ _ _ tKey_33 (Or.inl (by decide))]
  rw [tLog_33, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_32 (Or.inr (by decide))]
  rw [tLog_32, tFindSlot_ne .copy .mu 3 0 _ _ _ _ tKey_31 (Or.inl (by decide))]
  rw [tLog_31, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_30 (Or.inr (by decide))]
  rw [tLog_30, tFindSlot_ne .copy .equality 3 9 _ _ _ _ tKey_29 (Or.inl (by decide))]
  rw [tLog_29, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_28 (Or.inr (by decide))]
  rw [tLog_28, tFindSlot_ne .copy .equality 3 8 _ _ _ _ tKey_27 (Or.inl (by decide))]
  rw [tLog_27, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_26 (Or.inr (by decide))]
  rw [tLog_26, tFindSlot_ne .copy .equality 3 7 _ _ _ _ tKey_25 (Or.inl (by decide))]
  rw [tLog_25, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_24 (Or.inr (by decide))]
  rw [tLog_24, tFindSlot_ne .copy .equality 3 6 _ _ _ _ tKey_23 (Or.inl (by decide))]
  rw [tLog_23, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_22 (Or.inr (by decide))]
  rw [tLog_22, tFindSlot_ne .copy .equality 3 5 _ _ _ _ tKey_21 (Or.inl (by decide))]
  rw [tLog_21, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_20 (Or.inr (by decide))]
  rw [tLog_20, tFindSlot_ne .copy .equality 3 4 _ _ _ _ tKey_19 (Or.inl (by decide))]
  rw [tLog_19, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_18 (Or.inr (by decide))]
  rw [tLog_18, tFindSlot_ne .copy .equality 3 3 _ _ _ _ tKey_17 (Or.inl (by decide))]
  rw [tLog_17, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_16 (Or.inr (by decide))]
  rw [tLog_16, tFindSlot_ne .copy .equality 3 2 _ _ _ _ tKey_15 (Or.inl (by decide))]
  rw [tLog_15, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_14 (Or.inr (by decide))]
  rw [tLog_14, tFindSlot_ne .copy .equality 3 1 _ _ _ _ tKey_13 (Or.inl (by decide))]
  rw [tLog_13, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_12 (Or.inr (by decide))]
  rw [tLog_12, tFindSlot_ne .copy .equality 3 0 _ _ _ _ tKey_11 (Or.inl (by decide))]
  rw [tLog_11, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_10 (Or.inr (by decide))]
  rw [tLog_10, tFindSlot_ne .copy .theta 3 0 _ _ _ _ tKey_9 (Or.inl (by decide))]
  rw [tLog_9, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_8 (Or.inr (by decide))]
  rw [tLog_8, tFindSlot_ne .copy .copy 3 4 _ _ _ _ tKey_7 (Or.inr (by decide))]
  rw [tLog_7, tFindSlot_ne .copy .copy 3 6 _ _ _ _ tKey_6 (Or.inr (by decide))]
  rw [tLog_6, tFindSlot_eq .copy 3 _ _ _ _ tKey_5]
theorem tFindSlot_copy_4 :
    findSlot tr .copy 4 tLog = some ⟨⟨10, by decide⟩, (transDig ⟨9, by decide⟩), 0, tLog_7⟩ := by
  change findSlot tr .copy 4 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_85 (Or.inr (by decide))]
  rw [tLog_85, tFindSlot_ne .copy .finalRounds 4 5 _ _ _ _ tKey_84 (Or.inl (by decide))]
  rw [tLog_84, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_83 (Or.inr (by decide))]
  rw [tLog_83, tFindSlot_ne .copy .finalRounds 4 4 _ _ _ _ tKey_82 (Or.inl (by decide))]
  rw [tLog_82, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_81 (Or.inr (by decide))]
  rw [tLog_81, tFindSlot_ne .copy .finalRounds 4 3 _ _ _ _ tKey_80 (Or.inl (by decide))]
  rw [tLog_80, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_79 (Or.inr (by decide))]
  rw [tLog_79, tFindSlot_ne .copy .finalRounds 4 2 _ _ _ _ tKey_78 (Or.inl (by decide))]
  rw [tLog_78, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_77 (Or.inr (by decide))]
  rw [tLog_77, tFindSlot_ne .copy .finalRounds 4 1 _ _ _ _ tKey_76 (Or.inl (by decide))]
  rw [tLog_76, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_75 (Or.inr (by decide))]
  rw [tLog_75, tFindSlot_ne .copy .finalRounds 4 0 _ _ _ _ tKey_74 (Or.inl (by decide))]
  rw [tLog_74, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_73 (Or.inr (by decide))]
  rw [tLog_73, tFindSlot_ne .copy .finalBatch 4 0 _ _ _ _ tKey_72 (Or.inl (by decide))]
  rw [tLog_72, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_71 (Or.inr (by decide))]
  rw [tLog_71, tFindSlot_ne .copy .residual 4 0 _ _ _ _ tKey_70 (Or.inl (by decide))]
  rw [tLog_70, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_69 (Or.inr (by decide))]
  rw [tLog_69, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_68 (Or.inr (by decide))]
  rw [tLog_68, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_67 (Or.inr (by decide))]
  rw [tLog_67, tFindSlot_ne .copy .queries 4 0 _ _ _ _ tKey_66 (Or.inl (by decide))]
  rw [tLog_66, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_65 (Or.inr (by decide))]
  rw [tLog_65, tFindSlot_ne .copy .fold₁ 4 0 _ _ _ _ tKey_64 (Or.inl (by decide))]
  rw [tLog_64, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_63 (Or.inr (by decide))]
  rw [tLog_63, tFindSlot_ne .copy .fold₀ 4 0 _ _ _ _ tKey_62 (Or.inl (by decide))]
  rw [tLog_62, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_61 (Or.inr (by decide))]
  rw [tLog_61, tFindSlot_ne .copy .kappa 4 0 _ _ _ _ tKey_60 (Or.inl (by decide))]
  rw [tLog_60, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_59 (Or.inr (by decide))]
  rw [tLog_59, tFindSlot_ne .copy .affineBatch 4 0 _ _ _ _ tKey_58 (Or.inl (by decide))]
  rw [tLog_58, tFindSlot_ne .copy .copy 4 5 _ _ _ _ tKey_57 (Or.inr (by decide))]
  rw [tLog_57, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_56 (Or.inr (by decide))]
  rw [tLog_56, tFindSlot_ne .copy .ood 4 0 _ _ _ _ tKey_55 (Or.inl (by decide))]
  rw [tLog_55, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_54 (Or.inr (by decide))]
  rw [tLog_54, tFindSlot_ne .copy .masked 4 9 _ _ _ _ tKey_53 (Or.inl (by decide))]
  rw [tLog_53, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_52 (Or.inr (by decide))]
  rw [tLog_52, tFindSlot_ne .copy .masked 4 8 _ _ _ _ tKey_51 (Or.inl (by decide))]
  rw [tLog_51, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_50 (Or.inr (by decide))]
  rw [tLog_50, tFindSlot_ne .copy .masked 4 7 _ _ _ _ tKey_49 (Or.inl (by decide))]
  rw [tLog_49, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_48 (Or.inr (by decide))]
  rw [tLog_48, tFindSlot_ne .copy .masked 4 6 _ _ _ _ tKey_47 (Or.inl (by decide))]
  rw [tLog_47, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_46 (Or.inr (by decide))]
  rw [tLog_46, tFindSlot_ne .copy .masked 4 5 _ _ _ _ tKey_45 (Or.inl (by decide))]
  rw [tLog_45, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_44 (Or.inr (by decide))]
  rw [tLog_44, tFindSlot_ne .copy .masked 4 4 _ _ _ _ tKey_43 (Or.inl (by decide))]
  rw [tLog_43, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_42 (Or.inr (by decide))]
  rw [tLog_42, tFindSlot_ne .copy .masked 4 3 _ _ _ _ tKey_41 (Or.inl (by decide))]
  rw [tLog_41, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_40 (Or.inr (by decide))]
  rw [tLog_40, tFindSlot_ne .copy .masked 4 2 _ _ _ _ tKey_39 (Or.inl (by decide))]
  rw [tLog_39, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_38 (Or.inr (by decide))]
  rw [tLog_38, tFindSlot_ne .copy .masked 4 1 _ _ _ _ tKey_37 (Or.inl (by decide))]
  rw [tLog_37, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_36 (Or.inr (by decide))]
  rw [tLog_36, tFindSlot_ne .copy .masked 4 0 _ _ _ _ tKey_35 (Or.inl (by decide))]
  rw [tLog_35, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_34 (Or.inr (by decide))]
  rw [tLog_34, tFindSlot_ne .copy .eta 4 0 _ _ _ _ tKey_33 (Or.inl (by decide))]
  rw [tLog_33, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_32 (Or.inr (by decide))]
  rw [tLog_32, tFindSlot_ne .copy .mu 4 0 _ _ _ _ tKey_31 (Or.inl (by decide))]
  rw [tLog_31, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_30 (Or.inr (by decide))]
  rw [tLog_30, tFindSlot_ne .copy .equality 4 9 _ _ _ _ tKey_29 (Or.inl (by decide))]
  rw [tLog_29, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_28 (Or.inr (by decide))]
  rw [tLog_28, tFindSlot_ne .copy .equality 4 8 _ _ _ _ tKey_27 (Or.inl (by decide))]
  rw [tLog_27, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_26 (Or.inr (by decide))]
  rw [tLog_26, tFindSlot_ne .copy .equality 4 7 _ _ _ _ tKey_25 (Or.inl (by decide))]
  rw [tLog_25, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_24 (Or.inr (by decide))]
  rw [tLog_24, tFindSlot_ne .copy .equality 4 6 _ _ _ _ tKey_23 (Or.inl (by decide))]
  rw [tLog_23, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_22 (Or.inr (by decide))]
  rw [tLog_22, tFindSlot_ne .copy .equality 4 5 _ _ _ _ tKey_21 (Or.inl (by decide))]
  rw [tLog_21, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_20 (Or.inr (by decide))]
  rw [tLog_20, tFindSlot_ne .copy .equality 4 4 _ _ _ _ tKey_19 (Or.inl (by decide))]
  rw [tLog_19, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_18 (Or.inr (by decide))]
  rw [tLog_18, tFindSlot_ne .copy .equality 4 3 _ _ _ _ tKey_17 (Or.inl (by decide))]
  rw [tLog_17, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_16 (Or.inr (by decide))]
  rw [tLog_16, tFindSlot_ne .copy .equality 4 2 _ _ _ _ tKey_15 (Or.inl (by decide))]
  rw [tLog_15, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_14 (Or.inr (by decide))]
  rw [tLog_14, tFindSlot_ne .copy .equality 4 1 _ _ _ _ tKey_13 (Or.inl (by decide))]
  rw [tLog_13, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_12 (Or.inr (by decide))]
  rw [tLog_12, tFindSlot_ne .copy .equality 4 0 _ _ _ _ tKey_11 (Or.inl (by decide))]
  rw [tLog_11, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_10 (Or.inr (by decide))]
  rw [tLog_10, tFindSlot_ne .copy .theta 4 0 _ _ _ _ tKey_9 (Or.inl (by decide))]
  rw [tLog_9, tFindSlot_ne .copy .copy 4 6 _ _ _ _ tKey_8 (Or.inr (by decide))]
  rw [tLog_8, tFindSlot_eq .copy 4 _ _ _ _ tKey_7]
theorem tFindSlot_theta_0 :
    findSlot tr .theta 0 tLog = some ⟨⟨13, by decide⟩, (transDig ⟨12, by decide⟩), tRoot2, tLog_9⟩ := by
  change findSlot tr .theta 0 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .theta .copy 0 6 _ _ _ _ tKey_85 (Or.inl (by decide))]
  rw [tLog_85, tFindSlot_ne .theta .finalRounds 0 5 _ _ _ _ tKey_84 (Or.inl (by decide))]
  rw [tLog_84, tFindSlot_ne .theta .copy 0 6 _ _ _ _ tKey_83 (Or.inl (by decide))]
  rw [tLog_83, tFindSlot_ne .theta .finalRounds 0 4 _ _ _ _ tKey_82 (Or.inl (by decide))]
  rw [tLog_82, tFindSlot_ne .theta .copy 0 6 _ _ _ _ tKey_81 (Or.inl (by decide))]
  rw [tLog_81, tFindSlot_ne .theta .finalRounds 0 3 _ _ _ _ tKey_80 (Or.inl (by decide))]
  rw [tLog_80, tFindSlot_ne .theta .copy 0 6 _ _ _ _ tKey_79 (Or.inl (by decide))]
  rw [tLog_79, tFindSlot_ne .theta .finalRounds 0 2 _ _ _ _ tKey_78 (Or.inl (by decide))]
  rw [tLog_78, tFindSlot_ne .theta .copy 0 6 _ _ _ _ tKey_77 (Or.inl (by decide))]
  rw [tLog_77, tFindSlot_ne .theta .finalRounds 0 1 _ _ _ _ tKey_76 (Or.inl (by decide))]
  rw [tLog_76, tFindSlot_ne .theta .copy 0 6 _ _ _ _ tKey_75 (Or.inl (by decide))]
  rw [tLog_75, tFindSlot_ne .theta .finalRounds 0 0 _ _ _ _ tKey_74 (Or.inl (by decide))]
  rw [tLog_74, tFindSlot_ne .theta .copy 0 6 _ _ _ _ tKey_73 (Or.inl (by decide))]
  rw [tLog_73, tFindSlot_ne .theta .finalBatch 0 0 _ _ _ _ tKey_72 (Or.inl (by decide))]
  rw [tLog_72, tFindSlot_ne .theta .copy 0 6 _ _ _ _ tKey_71 (Or.inl (by decide))]
  rw [tLog_71, tFindSlot_ne .theta .residual 0 0 _ _ _ _ tKey_70 (Or.inl (by decide))]
  rw [tLog_70, tFindSlot_ne .theta .copy 0 6 _ _ _ _ tKey_69 (Or.inl (by decide))]
  rw [tLog_69, tFindSlot_ne .theta .copy 0 6 _ _ _ _ tKey_68 (Or.inl (by decide))]
  rw [tLog_68, tFindSlot_ne .theta .copy 0 6 _ _ _ _ tKey_67 (Or.inl (by decide))]
  rw [tLog_67, tFindSlot_ne .theta .queries 0 0 _ _ _ _ tKey_66 (Or.inl (by decide))]
  rw [tLog_66, tFindSlot_ne .theta .copy 0 6 _ _ _ _ tKey_65 (Or.inl (by decide))]
  rw [tLog_65, tFindSlot_ne .theta .fold₁ 0 0 _ _ _ _ tKey_64 (Or.inl (by decide))]
  rw [tLog_64, tFindSlot_ne .theta .copy 0 6 _ _ _ _ tKey_63 (Or.inl (by decide))]
  rw [tLog_63, tFindSlot_ne .theta .fold₀ 0 0 _ _ _ _ tKey_62 (Or.inl (by decide))]
  rw [tLog_62, tFindSlot_ne .theta .copy 0 6 _ _ _ _ tKey_61 (Or.inl (by decide))]
  rw [tLog_61, tFindSlot_ne .theta .kappa 0 0 _ _ _ _ tKey_60 (Or.inl (by decide))]
  rw [tLog_60, tFindSlot_ne .theta .copy 0 6 _ _ _ _ tKey_59 (Or.inl (by decide))]
  rw [tLog_59, tFindSlot_ne .theta .affineBatch 0 0 _ _ _ _ tKey_58 (Or.inl (by decide))]
  rw [tLog_58, tFindSlot_ne .theta .copy 0 5 _ _ _ _ tKey_57 (Or.inl (by decide))]
  rw [tLog_57, tFindSlot_ne .theta .copy 0 6 _ _ _ _ tKey_56 (Or.inl (by decide))]
  rw [tLog_56, tFindSlot_ne .theta .ood 0 0 _ _ _ _ tKey_55 (Or.inl (by decide))]
  rw [tLog_55, tFindSlot_ne .theta .copy 0 6 _ _ _ _ tKey_54 (Or.inl (by decide))]
  rw [tLog_54, tFindSlot_ne .theta .masked 0 9 _ _ _ _ tKey_53 (Or.inl (by decide))]
  rw [tLog_53, tFindSlot_ne .theta .copy 0 6 _ _ _ _ tKey_52 (Or.inl (by decide))]
  rw [tLog_52, tFindSlot_ne .theta .masked 0 8 _ _ _ _ tKey_51 (Or.inl (by decide))]
  rw [tLog_51, tFindSlot_ne .theta .copy 0 6 _ _ _ _ tKey_50 (Or.inl (by decide))]
  rw [tLog_50, tFindSlot_ne .theta .masked 0 7 _ _ _ _ tKey_49 (Or.inl (by decide))]
  rw [tLog_49, tFindSlot_ne .theta .copy 0 6 _ _ _ _ tKey_48 (Or.inl (by decide))]
  rw [tLog_48, tFindSlot_ne .theta .masked 0 6 _ _ _ _ tKey_47 (Or.inl (by decide))]
  rw [tLog_47, tFindSlot_ne .theta .copy 0 6 _ _ _ _ tKey_46 (Or.inl (by decide))]
  rw [tLog_46, tFindSlot_ne .theta .masked 0 5 _ _ _ _ tKey_45 (Or.inl (by decide))]
  rw [tLog_45, tFindSlot_ne .theta .copy 0 6 _ _ _ _ tKey_44 (Or.inl (by decide))]
  rw [tLog_44, tFindSlot_ne .theta .masked 0 4 _ _ _ _ tKey_43 (Or.inl (by decide))]
  rw [tLog_43, tFindSlot_ne .theta .copy 0 6 _ _ _ _ tKey_42 (Or.inl (by decide))]
  rw [tLog_42, tFindSlot_ne .theta .masked 0 3 _ _ _ _ tKey_41 (Or.inl (by decide))]
  rw [tLog_41, tFindSlot_ne .theta .copy 0 6 _ _ _ _ tKey_40 (Or.inl (by decide))]
  rw [tLog_40, tFindSlot_ne .theta .masked 0 2 _ _ _ _ tKey_39 (Or.inl (by decide))]
  rw [tLog_39, tFindSlot_ne .theta .copy 0 6 _ _ _ _ tKey_38 (Or.inl (by decide))]
  rw [tLog_38, tFindSlot_ne .theta .masked 0 1 _ _ _ _ tKey_37 (Or.inl (by decide))]
  rw [tLog_37, tFindSlot_ne .theta .copy 0 6 _ _ _ _ tKey_36 (Or.inl (by decide))]
  rw [tLog_36, tFindSlot_ne .theta .masked 0 0 _ _ _ _ tKey_35 (Or.inl (by decide))]
  rw [tLog_35, tFindSlot_ne .theta .copy 0 6 _ _ _ _ tKey_34 (Or.inl (by decide))]
  rw [tLog_34, tFindSlot_ne .theta .eta 0 0 _ _ _ _ tKey_33 (Or.inl (by decide))]
  rw [tLog_33, tFindSlot_ne .theta .copy 0 6 _ _ _ _ tKey_32 (Or.inl (by decide))]
  rw [tLog_32, tFindSlot_ne .theta .mu 0 0 _ _ _ _ tKey_31 (Or.inl (by decide))]
  rw [tLog_31, tFindSlot_ne .theta .copy 0 6 _ _ _ _ tKey_30 (Or.inl (by decide))]
  rw [tLog_30, tFindSlot_ne .theta .equality 0 9 _ _ _ _ tKey_29 (Or.inl (by decide))]
  rw [tLog_29, tFindSlot_ne .theta .copy 0 6 _ _ _ _ tKey_28 (Or.inl (by decide))]
  rw [tLog_28, tFindSlot_ne .theta .equality 0 8 _ _ _ _ tKey_27 (Or.inl (by decide))]
  rw [tLog_27, tFindSlot_ne .theta .copy 0 6 _ _ _ _ tKey_26 (Or.inl (by decide))]
  rw [tLog_26, tFindSlot_ne .theta .equality 0 7 _ _ _ _ tKey_25 (Or.inl (by decide))]
  rw [tLog_25, tFindSlot_ne .theta .copy 0 6 _ _ _ _ tKey_24 (Or.inl (by decide))]
  rw [tLog_24, tFindSlot_ne .theta .equality 0 6 _ _ _ _ tKey_23 (Or.inl (by decide))]
  rw [tLog_23, tFindSlot_ne .theta .copy 0 6 _ _ _ _ tKey_22 (Or.inl (by decide))]
  rw [tLog_22, tFindSlot_ne .theta .equality 0 5 _ _ _ _ tKey_21 (Or.inl (by decide))]
  rw [tLog_21, tFindSlot_ne .theta .copy 0 6 _ _ _ _ tKey_20 (Or.inl (by decide))]
  rw [tLog_20, tFindSlot_ne .theta .equality 0 4 _ _ _ _ tKey_19 (Or.inl (by decide))]
  rw [tLog_19, tFindSlot_ne .theta .copy 0 6 _ _ _ _ tKey_18 (Or.inl (by decide))]
  rw [tLog_18, tFindSlot_ne .theta .equality 0 3 _ _ _ _ tKey_17 (Or.inl (by decide))]
  rw [tLog_17, tFindSlot_ne .theta .copy 0 6 _ _ _ _ tKey_16 (Or.inl (by decide))]
  rw [tLog_16, tFindSlot_ne .theta .equality 0 2 _ _ _ _ tKey_15 (Or.inl (by decide))]
  rw [tLog_15, tFindSlot_ne .theta .copy 0 6 _ _ _ _ tKey_14 (Or.inl (by decide))]
  rw [tLog_14, tFindSlot_ne .theta .equality 0 1 _ _ _ _ tKey_13 (Or.inl (by decide))]
  rw [tLog_13, tFindSlot_ne .theta .copy 0 6 _ _ _ _ tKey_12 (Or.inl (by decide))]
  rw [tLog_12, tFindSlot_ne .theta .equality 0 0 _ _ _ _ tKey_11 (Or.inl (by decide))]
  rw [tLog_11, tFindSlot_ne .theta .copy 0 6 _ _ _ _ tKey_10 (Or.inl (by decide))]
  rw [tLog_10, tFindSlot_eq .theta 0 _ _ _ _ tKey_9]
theorem tFindSlot_equality_0 :
    findSlot tr .equality 0 tLog = some ⟨⟨16, by decide⟩, (transDig ⟨15, by decide⟩), 0, tLog_11⟩ := by
  change findSlot tr .equality 0 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .equality .copy 0 6 _ _ _ _ tKey_85 (Or.inl (by decide))]
  rw [tLog_85, tFindSlot_ne .equality .finalRounds 0 5 _ _ _ _ tKey_84 (Or.inl (by decide))]
  rw [tLog_84, tFindSlot_ne .equality .copy 0 6 _ _ _ _ tKey_83 (Or.inl (by decide))]
  rw [tLog_83, tFindSlot_ne .equality .finalRounds 0 4 _ _ _ _ tKey_82 (Or.inl (by decide))]
  rw [tLog_82, tFindSlot_ne .equality .copy 0 6 _ _ _ _ tKey_81 (Or.inl (by decide))]
  rw [tLog_81, tFindSlot_ne .equality .finalRounds 0 3 _ _ _ _ tKey_80 (Or.inl (by decide))]
  rw [tLog_80, tFindSlot_ne .equality .copy 0 6 _ _ _ _ tKey_79 (Or.inl (by decide))]
  rw [tLog_79, tFindSlot_ne .equality .finalRounds 0 2 _ _ _ _ tKey_78 (Or.inl (by decide))]
  rw [tLog_78, tFindSlot_ne .equality .copy 0 6 _ _ _ _ tKey_77 (Or.inl (by decide))]
  rw [tLog_77, tFindSlot_ne .equality .finalRounds 0 1 _ _ _ _ tKey_76 (Or.inl (by decide))]
  rw [tLog_76, tFindSlot_ne .equality .copy 0 6 _ _ _ _ tKey_75 (Or.inl (by decide))]
  rw [tLog_75, tFindSlot_ne .equality .finalRounds 0 0 _ _ _ _ tKey_74 (Or.inl (by decide))]
  rw [tLog_74, tFindSlot_ne .equality .copy 0 6 _ _ _ _ tKey_73 (Or.inl (by decide))]
  rw [tLog_73, tFindSlot_ne .equality .finalBatch 0 0 _ _ _ _ tKey_72 (Or.inl (by decide))]
  rw [tLog_72, tFindSlot_ne .equality .copy 0 6 _ _ _ _ tKey_71 (Or.inl (by decide))]
  rw [tLog_71, tFindSlot_ne .equality .residual 0 0 _ _ _ _ tKey_70 (Or.inl (by decide))]
  rw [tLog_70, tFindSlot_ne .equality .copy 0 6 _ _ _ _ tKey_69 (Or.inl (by decide))]
  rw [tLog_69, tFindSlot_ne .equality .copy 0 6 _ _ _ _ tKey_68 (Or.inl (by decide))]
  rw [tLog_68, tFindSlot_ne .equality .copy 0 6 _ _ _ _ tKey_67 (Or.inl (by decide))]
  rw [tLog_67, tFindSlot_ne .equality .queries 0 0 _ _ _ _ tKey_66 (Or.inl (by decide))]
  rw [tLog_66, tFindSlot_ne .equality .copy 0 6 _ _ _ _ tKey_65 (Or.inl (by decide))]
  rw [tLog_65, tFindSlot_ne .equality .fold₁ 0 0 _ _ _ _ tKey_64 (Or.inl (by decide))]
  rw [tLog_64, tFindSlot_ne .equality .copy 0 6 _ _ _ _ tKey_63 (Or.inl (by decide))]
  rw [tLog_63, tFindSlot_ne .equality .fold₀ 0 0 _ _ _ _ tKey_62 (Or.inl (by decide))]
  rw [tLog_62, tFindSlot_ne .equality .copy 0 6 _ _ _ _ tKey_61 (Or.inl (by decide))]
  rw [tLog_61, tFindSlot_ne .equality .kappa 0 0 _ _ _ _ tKey_60 (Or.inl (by decide))]
  rw [tLog_60, tFindSlot_ne .equality .copy 0 6 _ _ _ _ tKey_59 (Or.inl (by decide))]
  rw [tLog_59, tFindSlot_ne .equality .affineBatch 0 0 _ _ _ _ tKey_58 (Or.inl (by decide))]
  rw [tLog_58, tFindSlot_ne .equality .copy 0 5 _ _ _ _ tKey_57 (Or.inl (by decide))]
  rw [tLog_57, tFindSlot_ne .equality .copy 0 6 _ _ _ _ tKey_56 (Or.inl (by decide))]
  rw [tLog_56, tFindSlot_ne .equality .ood 0 0 _ _ _ _ tKey_55 (Or.inl (by decide))]
  rw [tLog_55, tFindSlot_ne .equality .copy 0 6 _ _ _ _ tKey_54 (Or.inl (by decide))]
  rw [tLog_54, tFindSlot_ne .equality .masked 0 9 _ _ _ _ tKey_53 (Or.inl (by decide))]
  rw [tLog_53, tFindSlot_ne .equality .copy 0 6 _ _ _ _ tKey_52 (Or.inl (by decide))]
  rw [tLog_52, tFindSlot_ne .equality .masked 0 8 _ _ _ _ tKey_51 (Or.inl (by decide))]
  rw [tLog_51, tFindSlot_ne .equality .copy 0 6 _ _ _ _ tKey_50 (Or.inl (by decide))]
  rw [tLog_50, tFindSlot_ne .equality .masked 0 7 _ _ _ _ tKey_49 (Or.inl (by decide))]
  rw [tLog_49, tFindSlot_ne .equality .copy 0 6 _ _ _ _ tKey_48 (Or.inl (by decide))]
  rw [tLog_48, tFindSlot_ne .equality .masked 0 6 _ _ _ _ tKey_47 (Or.inl (by decide))]
  rw [tLog_47, tFindSlot_ne .equality .copy 0 6 _ _ _ _ tKey_46 (Or.inl (by decide))]
  rw [tLog_46, tFindSlot_ne .equality .masked 0 5 _ _ _ _ tKey_45 (Or.inl (by decide))]
  rw [tLog_45, tFindSlot_ne .equality .copy 0 6 _ _ _ _ tKey_44 (Or.inl (by decide))]
  rw [tLog_44, tFindSlot_ne .equality .masked 0 4 _ _ _ _ tKey_43 (Or.inl (by decide))]
  rw [tLog_43, tFindSlot_ne .equality .copy 0 6 _ _ _ _ tKey_42 (Or.inl (by decide))]
  rw [tLog_42, tFindSlot_ne .equality .masked 0 3 _ _ _ _ tKey_41 (Or.inl (by decide))]
  rw [tLog_41, tFindSlot_ne .equality .copy 0 6 _ _ _ _ tKey_40 (Or.inl (by decide))]
  rw [tLog_40, tFindSlot_ne .equality .masked 0 2 _ _ _ _ tKey_39 (Or.inl (by decide))]
  rw [tLog_39, tFindSlot_ne .equality .copy 0 6 _ _ _ _ tKey_38 (Or.inl (by decide))]
  rw [tLog_38, tFindSlot_ne .equality .masked 0 1 _ _ _ _ tKey_37 (Or.inl (by decide))]
  rw [tLog_37, tFindSlot_ne .equality .copy 0 6 _ _ _ _ tKey_36 (Or.inl (by decide))]
  rw [tLog_36, tFindSlot_ne .equality .masked 0 0 _ _ _ _ tKey_35 (Or.inl (by decide))]
  rw [tLog_35, tFindSlot_ne .equality .copy 0 6 _ _ _ _ tKey_34 (Or.inl (by decide))]
  rw [tLog_34, tFindSlot_ne .equality .eta 0 0 _ _ _ _ tKey_33 (Or.inl (by decide))]
  rw [tLog_33, tFindSlot_ne .equality .copy 0 6 _ _ _ _ tKey_32 (Or.inl (by decide))]
  rw [tLog_32, tFindSlot_ne .equality .mu 0 0 _ _ _ _ tKey_31 (Or.inl (by decide))]
  rw [tLog_31, tFindSlot_ne .equality .copy 0 6 _ _ _ _ tKey_30 (Or.inl (by decide))]
  rw [tLog_30, tFindSlot_ne .equality .equality 0 9 _ _ _ _ tKey_29 (Or.inr (by decide))]
  rw [tLog_29, tFindSlot_ne .equality .copy 0 6 _ _ _ _ tKey_28 (Or.inl (by decide))]
  rw [tLog_28, tFindSlot_ne .equality .equality 0 8 _ _ _ _ tKey_27 (Or.inr (by decide))]
  rw [tLog_27, tFindSlot_ne .equality .copy 0 6 _ _ _ _ tKey_26 (Or.inl (by decide))]
  rw [tLog_26, tFindSlot_ne .equality .equality 0 7 _ _ _ _ tKey_25 (Or.inr (by decide))]
  rw [tLog_25, tFindSlot_ne .equality .copy 0 6 _ _ _ _ tKey_24 (Or.inl (by decide))]
  rw [tLog_24, tFindSlot_ne .equality .equality 0 6 _ _ _ _ tKey_23 (Or.inr (by decide))]
  rw [tLog_23, tFindSlot_ne .equality .copy 0 6 _ _ _ _ tKey_22 (Or.inl (by decide))]
  rw [tLog_22, tFindSlot_ne .equality .equality 0 5 _ _ _ _ tKey_21 (Or.inr (by decide))]
  rw [tLog_21, tFindSlot_ne .equality .copy 0 6 _ _ _ _ tKey_20 (Or.inl (by decide))]
  rw [tLog_20, tFindSlot_ne .equality .equality 0 4 _ _ _ _ tKey_19 (Or.inr (by decide))]
  rw [tLog_19, tFindSlot_ne .equality .copy 0 6 _ _ _ _ tKey_18 (Or.inl (by decide))]
  rw [tLog_18, tFindSlot_ne .equality .equality 0 3 _ _ _ _ tKey_17 (Or.inr (by decide))]
  rw [tLog_17, tFindSlot_ne .equality .copy 0 6 _ _ _ _ tKey_16 (Or.inl (by decide))]
  rw [tLog_16, tFindSlot_ne .equality .equality 0 2 _ _ _ _ tKey_15 (Or.inr (by decide))]
  rw [tLog_15, tFindSlot_ne .equality .copy 0 6 _ _ _ _ tKey_14 (Or.inl (by decide))]
  rw [tLog_14, tFindSlot_ne .equality .equality 0 1 _ _ _ _ tKey_13 (Or.inr (by decide))]
  rw [tLog_13, tFindSlot_ne .equality .copy 0 6 _ _ _ _ tKey_12 (Or.inl (by decide))]
  rw [tLog_12, tFindSlot_eq .equality 0 _ _ _ _ tKey_11]
theorem tFindSlot_equality_1 :
    findSlot tr .equality 1 tLog = some ⟨⟨19, by decide⟩, (transDig ⟨18, by decide⟩), 0, tLog_13⟩ := by
  change findSlot tr .equality 1 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .equality .copy 1 6 _ _ _ _ tKey_85 (Or.inl (by decide))]
  rw [tLog_85, tFindSlot_ne .equality .finalRounds 1 5 _ _ _ _ tKey_84 (Or.inl (by decide))]
  rw [tLog_84, tFindSlot_ne .equality .copy 1 6 _ _ _ _ tKey_83 (Or.inl (by decide))]
  rw [tLog_83, tFindSlot_ne .equality .finalRounds 1 4 _ _ _ _ tKey_82 (Or.inl (by decide))]
  rw [tLog_82, tFindSlot_ne .equality .copy 1 6 _ _ _ _ tKey_81 (Or.inl (by decide))]
  rw [tLog_81, tFindSlot_ne .equality .finalRounds 1 3 _ _ _ _ tKey_80 (Or.inl (by decide))]
  rw [tLog_80, tFindSlot_ne .equality .copy 1 6 _ _ _ _ tKey_79 (Or.inl (by decide))]
  rw [tLog_79, tFindSlot_ne .equality .finalRounds 1 2 _ _ _ _ tKey_78 (Or.inl (by decide))]
  rw [tLog_78, tFindSlot_ne .equality .copy 1 6 _ _ _ _ tKey_77 (Or.inl (by decide))]
  rw [tLog_77, tFindSlot_ne .equality .finalRounds 1 1 _ _ _ _ tKey_76 (Or.inl (by decide))]
  rw [tLog_76, tFindSlot_ne .equality .copy 1 6 _ _ _ _ tKey_75 (Or.inl (by decide))]
  rw [tLog_75, tFindSlot_ne .equality .finalRounds 1 0 _ _ _ _ tKey_74 (Or.inl (by decide))]
  rw [tLog_74, tFindSlot_ne .equality .copy 1 6 _ _ _ _ tKey_73 (Or.inl (by decide))]
  rw [tLog_73, tFindSlot_ne .equality .finalBatch 1 0 _ _ _ _ tKey_72 (Or.inl (by decide))]
  rw [tLog_72, tFindSlot_ne .equality .copy 1 6 _ _ _ _ tKey_71 (Or.inl (by decide))]
  rw [tLog_71, tFindSlot_ne .equality .residual 1 0 _ _ _ _ tKey_70 (Or.inl (by decide))]
  rw [tLog_70, tFindSlot_ne .equality .copy 1 6 _ _ _ _ tKey_69 (Or.inl (by decide))]
  rw [tLog_69, tFindSlot_ne .equality .copy 1 6 _ _ _ _ tKey_68 (Or.inl (by decide))]
  rw [tLog_68, tFindSlot_ne .equality .copy 1 6 _ _ _ _ tKey_67 (Or.inl (by decide))]
  rw [tLog_67, tFindSlot_ne .equality .queries 1 0 _ _ _ _ tKey_66 (Or.inl (by decide))]
  rw [tLog_66, tFindSlot_ne .equality .copy 1 6 _ _ _ _ tKey_65 (Or.inl (by decide))]
  rw [tLog_65, tFindSlot_ne .equality .fold₁ 1 0 _ _ _ _ tKey_64 (Or.inl (by decide))]
  rw [tLog_64, tFindSlot_ne .equality .copy 1 6 _ _ _ _ tKey_63 (Or.inl (by decide))]
  rw [tLog_63, tFindSlot_ne .equality .fold₀ 1 0 _ _ _ _ tKey_62 (Or.inl (by decide))]
  rw [tLog_62, tFindSlot_ne .equality .copy 1 6 _ _ _ _ tKey_61 (Or.inl (by decide))]
  rw [tLog_61, tFindSlot_ne .equality .kappa 1 0 _ _ _ _ tKey_60 (Or.inl (by decide))]
  rw [tLog_60, tFindSlot_ne .equality .copy 1 6 _ _ _ _ tKey_59 (Or.inl (by decide))]
  rw [tLog_59, tFindSlot_ne .equality .affineBatch 1 0 _ _ _ _ tKey_58 (Or.inl (by decide))]
  rw [tLog_58, tFindSlot_ne .equality .copy 1 5 _ _ _ _ tKey_57 (Or.inl (by decide))]
  rw [tLog_57, tFindSlot_ne .equality .copy 1 6 _ _ _ _ tKey_56 (Or.inl (by decide))]
  rw [tLog_56, tFindSlot_ne .equality .ood 1 0 _ _ _ _ tKey_55 (Or.inl (by decide))]
  rw [tLog_55, tFindSlot_ne .equality .copy 1 6 _ _ _ _ tKey_54 (Or.inl (by decide))]
  rw [tLog_54, tFindSlot_ne .equality .masked 1 9 _ _ _ _ tKey_53 (Or.inl (by decide))]
  rw [tLog_53, tFindSlot_ne .equality .copy 1 6 _ _ _ _ tKey_52 (Or.inl (by decide))]
  rw [tLog_52, tFindSlot_ne .equality .masked 1 8 _ _ _ _ tKey_51 (Or.inl (by decide))]
  rw [tLog_51, tFindSlot_ne .equality .copy 1 6 _ _ _ _ tKey_50 (Or.inl (by decide))]
  rw [tLog_50, tFindSlot_ne .equality .masked 1 7 _ _ _ _ tKey_49 (Or.inl (by decide))]
  rw [tLog_49, tFindSlot_ne .equality .copy 1 6 _ _ _ _ tKey_48 (Or.inl (by decide))]
  rw [tLog_48, tFindSlot_ne .equality .masked 1 6 _ _ _ _ tKey_47 (Or.inl (by decide))]
  rw [tLog_47, tFindSlot_ne .equality .copy 1 6 _ _ _ _ tKey_46 (Or.inl (by decide))]
  rw [tLog_46, tFindSlot_ne .equality .masked 1 5 _ _ _ _ tKey_45 (Or.inl (by decide))]
  rw [tLog_45, tFindSlot_ne .equality .copy 1 6 _ _ _ _ tKey_44 (Or.inl (by decide))]
  rw [tLog_44, tFindSlot_ne .equality .masked 1 4 _ _ _ _ tKey_43 (Or.inl (by decide))]
  rw [tLog_43, tFindSlot_ne .equality .copy 1 6 _ _ _ _ tKey_42 (Or.inl (by decide))]
  rw [tLog_42, tFindSlot_ne .equality .masked 1 3 _ _ _ _ tKey_41 (Or.inl (by decide))]
  rw [tLog_41, tFindSlot_ne .equality .copy 1 6 _ _ _ _ tKey_40 (Or.inl (by decide))]
  rw [tLog_40, tFindSlot_ne .equality .masked 1 2 _ _ _ _ tKey_39 (Or.inl (by decide))]
  rw [tLog_39, tFindSlot_ne .equality .copy 1 6 _ _ _ _ tKey_38 (Or.inl (by decide))]
  rw [tLog_38, tFindSlot_ne .equality .masked 1 1 _ _ _ _ tKey_37 (Or.inl (by decide))]
  rw [tLog_37, tFindSlot_ne .equality .copy 1 6 _ _ _ _ tKey_36 (Or.inl (by decide))]
  rw [tLog_36, tFindSlot_ne .equality .masked 1 0 _ _ _ _ tKey_35 (Or.inl (by decide))]
  rw [tLog_35, tFindSlot_ne .equality .copy 1 6 _ _ _ _ tKey_34 (Or.inl (by decide))]
  rw [tLog_34, tFindSlot_ne .equality .eta 1 0 _ _ _ _ tKey_33 (Or.inl (by decide))]
  rw [tLog_33, tFindSlot_ne .equality .copy 1 6 _ _ _ _ tKey_32 (Or.inl (by decide))]
  rw [tLog_32, tFindSlot_ne .equality .mu 1 0 _ _ _ _ tKey_31 (Or.inl (by decide))]
  rw [tLog_31, tFindSlot_ne .equality .copy 1 6 _ _ _ _ tKey_30 (Or.inl (by decide))]
  rw [tLog_30, tFindSlot_ne .equality .equality 1 9 _ _ _ _ tKey_29 (Or.inr (by decide))]
  rw [tLog_29, tFindSlot_ne .equality .copy 1 6 _ _ _ _ tKey_28 (Or.inl (by decide))]
  rw [tLog_28, tFindSlot_ne .equality .equality 1 8 _ _ _ _ tKey_27 (Or.inr (by decide))]
  rw [tLog_27, tFindSlot_ne .equality .copy 1 6 _ _ _ _ tKey_26 (Or.inl (by decide))]
  rw [tLog_26, tFindSlot_ne .equality .equality 1 7 _ _ _ _ tKey_25 (Or.inr (by decide))]
  rw [tLog_25, tFindSlot_ne .equality .copy 1 6 _ _ _ _ tKey_24 (Or.inl (by decide))]
  rw [tLog_24, tFindSlot_ne .equality .equality 1 6 _ _ _ _ tKey_23 (Or.inr (by decide))]
  rw [tLog_23, tFindSlot_ne .equality .copy 1 6 _ _ _ _ tKey_22 (Or.inl (by decide))]
  rw [tLog_22, tFindSlot_ne .equality .equality 1 5 _ _ _ _ tKey_21 (Or.inr (by decide))]
  rw [tLog_21, tFindSlot_ne .equality .copy 1 6 _ _ _ _ tKey_20 (Or.inl (by decide))]
  rw [tLog_20, tFindSlot_ne .equality .equality 1 4 _ _ _ _ tKey_19 (Or.inr (by decide))]
  rw [tLog_19, tFindSlot_ne .equality .copy 1 6 _ _ _ _ tKey_18 (Or.inl (by decide))]
  rw [tLog_18, tFindSlot_ne .equality .equality 1 3 _ _ _ _ tKey_17 (Or.inr (by decide))]
  rw [tLog_17, tFindSlot_ne .equality .copy 1 6 _ _ _ _ tKey_16 (Or.inl (by decide))]
  rw [tLog_16, tFindSlot_ne .equality .equality 1 2 _ _ _ _ tKey_15 (Or.inr (by decide))]
  rw [tLog_15, tFindSlot_ne .equality .copy 1 6 _ _ _ _ tKey_14 (Or.inl (by decide))]
  rw [tLog_14, tFindSlot_eq .equality 1 _ _ _ _ tKey_13]
theorem tFindSlot_equality_2 :
    findSlot tr .equality 2 tLog = some ⟨⟨22, by decide⟩, (transDig ⟨21, by decide⟩), 0, tLog_15⟩ := by
  change findSlot tr .equality 2 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .equality .copy 2 6 _ _ _ _ tKey_85 (Or.inl (by decide))]
  rw [tLog_85, tFindSlot_ne .equality .finalRounds 2 5 _ _ _ _ tKey_84 (Or.inl (by decide))]
  rw [tLog_84, tFindSlot_ne .equality .copy 2 6 _ _ _ _ tKey_83 (Or.inl (by decide))]
  rw [tLog_83, tFindSlot_ne .equality .finalRounds 2 4 _ _ _ _ tKey_82 (Or.inl (by decide))]
  rw [tLog_82, tFindSlot_ne .equality .copy 2 6 _ _ _ _ tKey_81 (Or.inl (by decide))]
  rw [tLog_81, tFindSlot_ne .equality .finalRounds 2 3 _ _ _ _ tKey_80 (Or.inl (by decide))]
  rw [tLog_80, tFindSlot_ne .equality .copy 2 6 _ _ _ _ tKey_79 (Or.inl (by decide))]
  rw [tLog_79, tFindSlot_ne .equality .finalRounds 2 2 _ _ _ _ tKey_78 (Or.inl (by decide))]
  rw [tLog_78, tFindSlot_ne .equality .copy 2 6 _ _ _ _ tKey_77 (Or.inl (by decide))]
  rw [tLog_77, tFindSlot_ne .equality .finalRounds 2 1 _ _ _ _ tKey_76 (Or.inl (by decide))]
  rw [tLog_76, tFindSlot_ne .equality .copy 2 6 _ _ _ _ tKey_75 (Or.inl (by decide))]
  rw [tLog_75, tFindSlot_ne .equality .finalRounds 2 0 _ _ _ _ tKey_74 (Or.inl (by decide))]
  rw [tLog_74, tFindSlot_ne .equality .copy 2 6 _ _ _ _ tKey_73 (Or.inl (by decide))]
  rw [tLog_73, tFindSlot_ne .equality .finalBatch 2 0 _ _ _ _ tKey_72 (Or.inl (by decide))]
  rw [tLog_72, tFindSlot_ne .equality .copy 2 6 _ _ _ _ tKey_71 (Or.inl (by decide))]
  rw [tLog_71, tFindSlot_ne .equality .residual 2 0 _ _ _ _ tKey_70 (Or.inl (by decide))]
  rw [tLog_70, tFindSlot_ne .equality .copy 2 6 _ _ _ _ tKey_69 (Or.inl (by decide))]
  rw [tLog_69, tFindSlot_ne .equality .copy 2 6 _ _ _ _ tKey_68 (Or.inl (by decide))]
  rw [tLog_68, tFindSlot_ne .equality .copy 2 6 _ _ _ _ tKey_67 (Or.inl (by decide))]
  rw [tLog_67, tFindSlot_ne .equality .queries 2 0 _ _ _ _ tKey_66 (Or.inl (by decide))]
  rw [tLog_66, tFindSlot_ne .equality .copy 2 6 _ _ _ _ tKey_65 (Or.inl (by decide))]
  rw [tLog_65, tFindSlot_ne .equality .fold₁ 2 0 _ _ _ _ tKey_64 (Or.inl (by decide))]
  rw [tLog_64, tFindSlot_ne .equality .copy 2 6 _ _ _ _ tKey_63 (Or.inl (by decide))]
  rw [tLog_63, tFindSlot_ne .equality .fold₀ 2 0 _ _ _ _ tKey_62 (Or.inl (by decide))]
  rw [tLog_62, tFindSlot_ne .equality .copy 2 6 _ _ _ _ tKey_61 (Or.inl (by decide))]
  rw [tLog_61, tFindSlot_ne .equality .kappa 2 0 _ _ _ _ tKey_60 (Or.inl (by decide))]
  rw [tLog_60, tFindSlot_ne .equality .copy 2 6 _ _ _ _ tKey_59 (Or.inl (by decide))]
  rw [tLog_59, tFindSlot_ne .equality .affineBatch 2 0 _ _ _ _ tKey_58 (Or.inl (by decide))]
  rw [tLog_58, tFindSlot_ne .equality .copy 2 5 _ _ _ _ tKey_57 (Or.inl (by decide))]
  rw [tLog_57, tFindSlot_ne .equality .copy 2 6 _ _ _ _ tKey_56 (Or.inl (by decide))]
  rw [tLog_56, tFindSlot_ne .equality .ood 2 0 _ _ _ _ tKey_55 (Or.inl (by decide))]
  rw [tLog_55, tFindSlot_ne .equality .copy 2 6 _ _ _ _ tKey_54 (Or.inl (by decide))]
  rw [tLog_54, tFindSlot_ne .equality .masked 2 9 _ _ _ _ tKey_53 (Or.inl (by decide))]
  rw [tLog_53, tFindSlot_ne .equality .copy 2 6 _ _ _ _ tKey_52 (Or.inl (by decide))]
  rw [tLog_52, tFindSlot_ne .equality .masked 2 8 _ _ _ _ tKey_51 (Or.inl (by decide))]
  rw [tLog_51, tFindSlot_ne .equality .copy 2 6 _ _ _ _ tKey_50 (Or.inl (by decide))]
  rw [tLog_50, tFindSlot_ne .equality .masked 2 7 _ _ _ _ tKey_49 (Or.inl (by decide))]
  rw [tLog_49, tFindSlot_ne .equality .copy 2 6 _ _ _ _ tKey_48 (Or.inl (by decide))]
  rw [tLog_48, tFindSlot_ne .equality .masked 2 6 _ _ _ _ tKey_47 (Or.inl (by decide))]
  rw [tLog_47, tFindSlot_ne .equality .copy 2 6 _ _ _ _ tKey_46 (Or.inl (by decide))]
  rw [tLog_46, tFindSlot_ne .equality .masked 2 5 _ _ _ _ tKey_45 (Or.inl (by decide))]
  rw [tLog_45, tFindSlot_ne .equality .copy 2 6 _ _ _ _ tKey_44 (Or.inl (by decide))]
  rw [tLog_44, tFindSlot_ne .equality .masked 2 4 _ _ _ _ tKey_43 (Or.inl (by decide))]
  rw [tLog_43, tFindSlot_ne .equality .copy 2 6 _ _ _ _ tKey_42 (Or.inl (by decide))]
  rw [tLog_42, tFindSlot_ne .equality .masked 2 3 _ _ _ _ tKey_41 (Or.inl (by decide))]
  rw [tLog_41, tFindSlot_ne .equality .copy 2 6 _ _ _ _ tKey_40 (Or.inl (by decide))]
  rw [tLog_40, tFindSlot_ne .equality .masked 2 2 _ _ _ _ tKey_39 (Or.inl (by decide))]
  rw [tLog_39, tFindSlot_ne .equality .copy 2 6 _ _ _ _ tKey_38 (Or.inl (by decide))]
  rw [tLog_38, tFindSlot_ne .equality .masked 2 1 _ _ _ _ tKey_37 (Or.inl (by decide))]
  rw [tLog_37, tFindSlot_ne .equality .copy 2 6 _ _ _ _ tKey_36 (Or.inl (by decide))]
  rw [tLog_36, tFindSlot_ne .equality .masked 2 0 _ _ _ _ tKey_35 (Or.inl (by decide))]
  rw [tLog_35, tFindSlot_ne .equality .copy 2 6 _ _ _ _ tKey_34 (Or.inl (by decide))]
  rw [tLog_34, tFindSlot_ne .equality .eta 2 0 _ _ _ _ tKey_33 (Or.inl (by decide))]
  rw [tLog_33, tFindSlot_ne .equality .copy 2 6 _ _ _ _ tKey_32 (Or.inl (by decide))]
  rw [tLog_32, tFindSlot_ne .equality .mu 2 0 _ _ _ _ tKey_31 (Or.inl (by decide))]
  rw [tLog_31, tFindSlot_ne .equality .copy 2 6 _ _ _ _ tKey_30 (Or.inl (by decide))]
  rw [tLog_30, tFindSlot_ne .equality .equality 2 9 _ _ _ _ tKey_29 (Or.inr (by decide))]
  rw [tLog_29, tFindSlot_ne .equality .copy 2 6 _ _ _ _ tKey_28 (Or.inl (by decide))]
  rw [tLog_28, tFindSlot_ne .equality .equality 2 8 _ _ _ _ tKey_27 (Or.inr (by decide))]
  rw [tLog_27, tFindSlot_ne .equality .copy 2 6 _ _ _ _ tKey_26 (Or.inl (by decide))]
  rw [tLog_26, tFindSlot_ne .equality .equality 2 7 _ _ _ _ tKey_25 (Or.inr (by decide))]
  rw [tLog_25, tFindSlot_ne .equality .copy 2 6 _ _ _ _ tKey_24 (Or.inl (by decide))]
  rw [tLog_24, tFindSlot_ne .equality .equality 2 6 _ _ _ _ tKey_23 (Or.inr (by decide))]
  rw [tLog_23, tFindSlot_ne .equality .copy 2 6 _ _ _ _ tKey_22 (Or.inl (by decide))]
  rw [tLog_22, tFindSlot_ne .equality .equality 2 5 _ _ _ _ tKey_21 (Or.inr (by decide))]
  rw [tLog_21, tFindSlot_ne .equality .copy 2 6 _ _ _ _ tKey_20 (Or.inl (by decide))]
  rw [tLog_20, tFindSlot_ne .equality .equality 2 4 _ _ _ _ tKey_19 (Or.inr (by decide))]
  rw [tLog_19, tFindSlot_ne .equality .copy 2 6 _ _ _ _ tKey_18 (Or.inl (by decide))]
  rw [tLog_18, tFindSlot_ne .equality .equality 2 3 _ _ _ _ tKey_17 (Or.inr (by decide))]
  rw [tLog_17, tFindSlot_ne .equality .copy 2 6 _ _ _ _ tKey_16 (Or.inl (by decide))]
  rw [tLog_16, tFindSlot_eq .equality 2 _ _ _ _ tKey_15]
theorem tFindSlot_equality_3 :
    findSlot tr .equality 3 tLog = some ⟨⟨25, by decide⟩, (transDig ⟨24, by decide⟩), 0, tLog_17⟩ := by
  change findSlot tr .equality 3 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .equality .copy 3 6 _ _ _ _ tKey_85 (Or.inl (by decide))]
  rw [tLog_85, tFindSlot_ne .equality .finalRounds 3 5 _ _ _ _ tKey_84 (Or.inl (by decide))]
  rw [tLog_84, tFindSlot_ne .equality .copy 3 6 _ _ _ _ tKey_83 (Or.inl (by decide))]
  rw [tLog_83, tFindSlot_ne .equality .finalRounds 3 4 _ _ _ _ tKey_82 (Or.inl (by decide))]
  rw [tLog_82, tFindSlot_ne .equality .copy 3 6 _ _ _ _ tKey_81 (Or.inl (by decide))]
  rw [tLog_81, tFindSlot_ne .equality .finalRounds 3 3 _ _ _ _ tKey_80 (Or.inl (by decide))]
  rw [tLog_80, tFindSlot_ne .equality .copy 3 6 _ _ _ _ tKey_79 (Or.inl (by decide))]
  rw [tLog_79, tFindSlot_ne .equality .finalRounds 3 2 _ _ _ _ tKey_78 (Or.inl (by decide))]
  rw [tLog_78, tFindSlot_ne .equality .copy 3 6 _ _ _ _ tKey_77 (Or.inl (by decide))]
  rw [tLog_77, tFindSlot_ne .equality .finalRounds 3 1 _ _ _ _ tKey_76 (Or.inl (by decide))]
  rw [tLog_76, tFindSlot_ne .equality .copy 3 6 _ _ _ _ tKey_75 (Or.inl (by decide))]
  rw [tLog_75, tFindSlot_ne .equality .finalRounds 3 0 _ _ _ _ tKey_74 (Or.inl (by decide))]
  rw [tLog_74, tFindSlot_ne .equality .copy 3 6 _ _ _ _ tKey_73 (Or.inl (by decide))]
  rw [tLog_73, tFindSlot_ne .equality .finalBatch 3 0 _ _ _ _ tKey_72 (Or.inl (by decide))]
  rw [tLog_72, tFindSlot_ne .equality .copy 3 6 _ _ _ _ tKey_71 (Or.inl (by decide))]
  rw [tLog_71, tFindSlot_ne .equality .residual 3 0 _ _ _ _ tKey_70 (Or.inl (by decide))]
  rw [tLog_70, tFindSlot_ne .equality .copy 3 6 _ _ _ _ tKey_69 (Or.inl (by decide))]
  rw [tLog_69, tFindSlot_ne .equality .copy 3 6 _ _ _ _ tKey_68 (Or.inl (by decide))]
  rw [tLog_68, tFindSlot_ne .equality .copy 3 6 _ _ _ _ tKey_67 (Or.inl (by decide))]
  rw [tLog_67, tFindSlot_ne .equality .queries 3 0 _ _ _ _ tKey_66 (Or.inl (by decide))]
  rw [tLog_66, tFindSlot_ne .equality .copy 3 6 _ _ _ _ tKey_65 (Or.inl (by decide))]
  rw [tLog_65, tFindSlot_ne .equality .fold₁ 3 0 _ _ _ _ tKey_64 (Or.inl (by decide))]
  rw [tLog_64, tFindSlot_ne .equality .copy 3 6 _ _ _ _ tKey_63 (Or.inl (by decide))]
  rw [tLog_63, tFindSlot_ne .equality .fold₀ 3 0 _ _ _ _ tKey_62 (Or.inl (by decide))]
  rw [tLog_62, tFindSlot_ne .equality .copy 3 6 _ _ _ _ tKey_61 (Or.inl (by decide))]
  rw [tLog_61, tFindSlot_ne .equality .kappa 3 0 _ _ _ _ tKey_60 (Or.inl (by decide))]
  rw [tLog_60, tFindSlot_ne .equality .copy 3 6 _ _ _ _ tKey_59 (Or.inl (by decide))]
  rw [tLog_59, tFindSlot_ne .equality .affineBatch 3 0 _ _ _ _ tKey_58 (Or.inl (by decide))]
  rw [tLog_58, tFindSlot_ne .equality .copy 3 5 _ _ _ _ tKey_57 (Or.inl (by decide))]
  rw [tLog_57, tFindSlot_ne .equality .copy 3 6 _ _ _ _ tKey_56 (Or.inl (by decide))]
  rw [tLog_56, tFindSlot_ne .equality .ood 3 0 _ _ _ _ tKey_55 (Or.inl (by decide))]
  rw [tLog_55, tFindSlot_ne .equality .copy 3 6 _ _ _ _ tKey_54 (Or.inl (by decide))]
  rw [tLog_54, tFindSlot_ne .equality .masked 3 9 _ _ _ _ tKey_53 (Or.inl (by decide))]
  rw [tLog_53, tFindSlot_ne .equality .copy 3 6 _ _ _ _ tKey_52 (Or.inl (by decide))]
  rw [tLog_52, tFindSlot_ne .equality .masked 3 8 _ _ _ _ tKey_51 (Or.inl (by decide))]
  rw [tLog_51, tFindSlot_ne .equality .copy 3 6 _ _ _ _ tKey_50 (Or.inl (by decide))]
  rw [tLog_50, tFindSlot_ne .equality .masked 3 7 _ _ _ _ tKey_49 (Or.inl (by decide))]
  rw [tLog_49, tFindSlot_ne .equality .copy 3 6 _ _ _ _ tKey_48 (Or.inl (by decide))]
  rw [tLog_48, tFindSlot_ne .equality .masked 3 6 _ _ _ _ tKey_47 (Or.inl (by decide))]
  rw [tLog_47, tFindSlot_ne .equality .copy 3 6 _ _ _ _ tKey_46 (Or.inl (by decide))]
  rw [tLog_46, tFindSlot_ne .equality .masked 3 5 _ _ _ _ tKey_45 (Or.inl (by decide))]
  rw [tLog_45, tFindSlot_ne .equality .copy 3 6 _ _ _ _ tKey_44 (Or.inl (by decide))]
  rw [tLog_44, tFindSlot_ne .equality .masked 3 4 _ _ _ _ tKey_43 (Or.inl (by decide))]
  rw [tLog_43, tFindSlot_ne .equality .copy 3 6 _ _ _ _ tKey_42 (Or.inl (by decide))]
  rw [tLog_42, tFindSlot_ne .equality .masked 3 3 _ _ _ _ tKey_41 (Or.inl (by decide))]
  rw [tLog_41, tFindSlot_ne .equality .copy 3 6 _ _ _ _ tKey_40 (Or.inl (by decide))]
  rw [tLog_40, tFindSlot_ne .equality .masked 3 2 _ _ _ _ tKey_39 (Or.inl (by decide))]
  rw [tLog_39, tFindSlot_ne .equality .copy 3 6 _ _ _ _ tKey_38 (Or.inl (by decide))]
  rw [tLog_38, tFindSlot_ne .equality .masked 3 1 _ _ _ _ tKey_37 (Or.inl (by decide))]
  rw [tLog_37, tFindSlot_ne .equality .copy 3 6 _ _ _ _ tKey_36 (Or.inl (by decide))]
  rw [tLog_36, tFindSlot_ne .equality .masked 3 0 _ _ _ _ tKey_35 (Or.inl (by decide))]
  rw [tLog_35, tFindSlot_ne .equality .copy 3 6 _ _ _ _ tKey_34 (Or.inl (by decide))]
  rw [tLog_34, tFindSlot_ne .equality .eta 3 0 _ _ _ _ tKey_33 (Or.inl (by decide))]
  rw [tLog_33, tFindSlot_ne .equality .copy 3 6 _ _ _ _ tKey_32 (Or.inl (by decide))]
  rw [tLog_32, tFindSlot_ne .equality .mu 3 0 _ _ _ _ tKey_31 (Or.inl (by decide))]
  rw [tLog_31, tFindSlot_ne .equality .copy 3 6 _ _ _ _ tKey_30 (Or.inl (by decide))]
  rw [tLog_30, tFindSlot_ne .equality .equality 3 9 _ _ _ _ tKey_29 (Or.inr (by decide))]
  rw [tLog_29, tFindSlot_ne .equality .copy 3 6 _ _ _ _ tKey_28 (Or.inl (by decide))]
  rw [tLog_28, tFindSlot_ne .equality .equality 3 8 _ _ _ _ tKey_27 (Or.inr (by decide))]
  rw [tLog_27, tFindSlot_ne .equality .copy 3 6 _ _ _ _ tKey_26 (Or.inl (by decide))]
  rw [tLog_26, tFindSlot_ne .equality .equality 3 7 _ _ _ _ tKey_25 (Or.inr (by decide))]
  rw [tLog_25, tFindSlot_ne .equality .copy 3 6 _ _ _ _ tKey_24 (Or.inl (by decide))]
  rw [tLog_24, tFindSlot_ne .equality .equality 3 6 _ _ _ _ tKey_23 (Or.inr (by decide))]
  rw [tLog_23, tFindSlot_ne .equality .copy 3 6 _ _ _ _ tKey_22 (Or.inl (by decide))]
  rw [tLog_22, tFindSlot_ne .equality .equality 3 5 _ _ _ _ tKey_21 (Or.inr (by decide))]
  rw [tLog_21, tFindSlot_ne .equality .copy 3 6 _ _ _ _ tKey_20 (Or.inl (by decide))]
  rw [tLog_20, tFindSlot_ne .equality .equality 3 4 _ _ _ _ tKey_19 (Or.inr (by decide))]
  rw [tLog_19, tFindSlot_ne .equality .copy 3 6 _ _ _ _ tKey_18 (Or.inl (by decide))]
  rw [tLog_18, tFindSlot_eq .equality 3 _ _ _ _ tKey_17]
theorem tFindSlot_equality_4 :
    findSlot tr .equality 4 tLog = some ⟨⟨28, by decide⟩, (transDig ⟨27, by decide⟩), 0, tLog_19⟩ := by
  change findSlot tr .equality 4 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .equality .copy 4 6 _ _ _ _ tKey_85 (Or.inl (by decide))]
  rw [tLog_85, tFindSlot_ne .equality .finalRounds 4 5 _ _ _ _ tKey_84 (Or.inl (by decide))]
  rw [tLog_84, tFindSlot_ne .equality .copy 4 6 _ _ _ _ tKey_83 (Or.inl (by decide))]
  rw [tLog_83, tFindSlot_ne .equality .finalRounds 4 4 _ _ _ _ tKey_82 (Or.inl (by decide))]
  rw [tLog_82, tFindSlot_ne .equality .copy 4 6 _ _ _ _ tKey_81 (Or.inl (by decide))]
  rw [tLog_81, tFindSlot_ne .equality .finalRounds 4 3 _ _ _ _ tKey_80 (Or.inl (by decide))]
  rw [tLog_80, tFindSlot_ne .equality .copy 4 6 _ _ _ _ tKey_79 (Or.inl (by decide))]
  rw [tLog_79, tFindSlot_ne .equality .finalRounds 4 2 _ _ _ _ tKey_78 (Or.inl (by decide))]
  rw [tLog_78, tFindSlot_ne .equality .copy 4 6 _ _ _ _ tKey_77 (Or.inl (by decide))]
  rw [tLog_77, tFindSlot_ne .equality .finalRounds 4 1 _ _ _ _ tKey_76 (Or.inl (by decide))]
  rw [tLog_76, tFindSlot_ne .equality .copy 4 6 _ _ _ _ tKey_75 (Or.inl (by decide))]
  rw [tLog_75, tFindSlot_ne .equality .finalRounds 4 0 _ _ _ _ tKey_74 (Or.inl (by decide))]
  rw [tLog_74, tFindSlot_ne .equality .copy 4 6 _ _ _ _ tKey_73 (Or.inl (by decide))]
  rw [tLog_73, tFindSlot_ne .equality .finalBatch 4 0 _ _ _ _ tKey_72 (Or.inl (by decide))]
  rw [tLog_72, tFindSlot_ne .equality .copy 4 6 _ _ _ _ tKey_71 (Or.inl (by decide))]
  rw [tLog_71, tFindSlot_ne .equality .residual 4 0 _ _ _ _ tKey_70 (Or.inl (by decide))]
  rw [tLog_70, tFindSlot_ne .equality .copy 4 6 _ _ _ _ tKey_69 (Or.inl (by decide))]
  rw [tLog_69, tFindSlot_ne .equality .copy 4 6 _ _ _ _ tKey_68 (Or.inl (by decide))]
  rw [tLog_68, tFindSlot_ne .equality .copy 4 6 _ _ _ _ tKey_67 (Or.inl (by decide))]
  rw [tLog_67, tFindSlot_ne .equality .queries 4 0 _ _ _ _ tKey_66 (Or.inl (by decide))]
  rw [tLog_66, tFindSlot_ne .equality .copy 4 6 _ _ _ _ tKey_65 (Or.inl (by decide))]
  rw [tLog_65, tFindSlot_ne .equality .fold₁ 4 0 _ _ _ _ tKey_64 (Or.inl (by decide))]
  rw [tLog_64, tFindSlot_ne .equality .copy 4 6 _ _ _ _ tKey_63 (Or.inl (by decide))]
  rw [tLog_63, tFindSlot_ne .equality .fold₀ 4 0 _ _ _ _ tKey_62 (Or.inl (by decide))]
  rw [tLog_62, tFindSlot_ne .equality .copy 4 6 _ _ _ _ tKey_61 (Or.inl (by decide))]
  rw [tLog_61, tFindSlot_ne .equality .kappa 4 0 _ _ _ _ tKey_60 (Or.inl (by decide))]
  rw [tLog_60, tFindSlot_ne .equality .copy 4 6 _ _ _ _ tKey_59 (Or.inl (by decide))]
  rw [tLog_59, tFindSlot_ne .equality .affineBatch 4 0 _ _ _ _ tKey_58 (Or.inl (by decide))]
  rw [tLog_58, tFindSlot_ne .equality .copy 4 5 _ _ _ _ tKey_57 (Or.inl (by decide))]
  rw [tLog_57, tFindSlot_ne .equality .copy 4 6 _ _ _ _ tKey_56 (Or.inl (by decide))]
  rw [tLog_56, tFindSlot_ne .equality .ood 4 0 _ _ _ _ tKey_55 (Or.inl (by decide))]
  rw [tLog_55, tFindSlot_ne .equality .copy 4 6 _ _ _ _ tKey_54 (Or.inl (by decide))]
  rw [tLog_54, tFindSlot_ne .equality .masked 4 9 _ _ _ _ tKey_53 (Or.inl (by decide))]
  rw [tLog_53, tFindSlot_ne .equality .copy 4 6 _ _ _ _ tKey_52 (Or.inl (by decide))]
  rw [tLog_52, tFindSlot_ne .equality .masked 4 8 _ _ _ _ tKey_51 (Or.inl (by decide))]
  rw [tLog_51, tFindSlot_ne .equality .copy 4 6 _ _ _ _ tKey_50 (Or.inl (by decide))]
  rw [tLog_50, tFindSlot_ne .equality .masked 4 7 _ _ _ _ tKey_49 (Or.inl (by decide))]
  rw [tLog_49, tFindSlot_ne .equality .copy 4 6 _ _ _ _ tKey_48 (Or.inl (by decide))]
  rw [tLog_48, tFindSlot_ne .equality .masked 4 6 _ _ _ _ tKey_47 (Or.inl (by decide))]
  rw [tLog_47, tFindSlot_ne .equality .copy 4 6 _ _ _ _ tKey_46 (Or.inl (by decide))]
  rw [tLog_46, tFindSlot_ne .equality .masked 4 5 _ _ _ _ tKey_45 (Or.inl (by decide))]
  rw [tLog_45, tFindSlot_ne .equality .copy 4 6 _ _ _ _ tKey_44 (Or.inl (by decide))]
  rw [tLog_44, tFindSlot_ne .equality .masked 4 4 _ _ _ _ tKey_43 (Or.inl (by decide))]
  rw [tLog_43, tFindSlot_ne .equality .copy 4 6 _ _ _ _ tKey_42 (Or.inl (by decide))]
  rw [tLog_42, tFindSlot_ne .equality .masked 4 3 _ _ _ _ tKey_41 (Or.inl (by decide))]
  rw [tLog_41, tFindSlot_ne .equality .copy 4 6 _ _ _ _ tKey_40 (Or.inl (by decide))]
  rw [tLog_40, tFindSlot_ne .equality .masked 4 2 _ _ _ _ tKey_39 (Or.inl (by decide))]
  rw [tLog_39, tFindSlot_ne .equality .copy 4 6 _ _ _ _ tKey_38 (Or.inl (by decide))]
  rw [tLog_38, tFindSlot_ne .equality .masked 4 1 _ _ _ _ tKey_37 (Or.inl (by decide))]
  rw [tLog_37, tFindSlot_ne .equality .copy 4 6 _ _ _ _ tKey_36 (Or.inl (by decide))]
  rw [tLog_36, tFindSlot_ne .equality .masked 4 0 _ _ _ _ tKey_35 (Or.inl (by decide))]
  rw [tLog_35, tFindSlot_ne .equality .copy 4 6 _ _ _ _ tKey_34 (Or.inl (by decide))]
  rw [tLog_34, tFindSlot_ne .equality .eta 4 0 _ _ _ _ tKey_33 (Or.inl (by decide))]
  rw [tLog_33, tFindSlot_ne .equality .copy 4 6 _ _ _ _ tKey_32 (Or.inl (by decide))]
  rw [tLog_32, tFindSlot_ne .equality .mu 4 0 _ _ _ _ tKey_31 (Or.inl (by decide))]
  rw [tLog_31, tFindSlot_ne .equality .copy 4 6 _ _ _ _ tKey_30 (Or.inl (by decide))]
  rw [tLog_30, tFindSlot_ne .equality .equality 4 9 _ _ _ _ tKey_29 (Or.inr (by decide))]
  rw [tLog_29, tFindSlot_ne .equality .copy 4 6 _ _ _ _ tKey_28 (Or.inl (by decide))]
  rw [tLog_28, tFindSlot_ne .equality .equality 4 8 _ _ _ _ tKey_27 (Or.inr (by decide))]
  rw [tLog_27, tFindSlot_ne .equality .copy 4 6 _ _ _ _ tKey_26 (Or.inl (by decide))]
  rw [tLog_26, tFindSlot_ne .equality .equality 4 7 _ _ _ _ tKey_25 (Or.inr (by decide))]
  rw [tLog_25, tFindSlot_ne .equality .copy 4 6 _ _ _ _ tKey_24 (Or.inl (by decide))]
  rw [tLog_24, tFindSlot_ne .equality .equality 4 6 _ _ _ _ tKey_23 (Or.inr (by decide))]
  rw [tLog_23, tFindSlot_ne .equality .copy 4 6 _ _ _ _ tKey_22 (Or.inl (by decide))]
  rw [tLog_22, tFindSlot_ne .equality .equality 4 5 _ _ _ _ tKey_21 (Or.inr (by decide))]
  rw [tLog_21, tFindSlot_ne .equality .copy 4 6 _ _ _ _ tKey_20 (Or.inl (by decide))]
  rw [tLog_20, tFindSlot_eq .equality 4 _ _ _ _ tKey_19]
theorem tFindSlot_equality_5 :
    findSlot tr .equality 5 tLog = some ⟨⟨31, by decide⟩, (transDig ⟨30, by decide⟩), 0, tLog_21⟩ := by
  change findSlot tr .equality 5 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .equality .copy 5 6 _ _ _ _ tKey_85 (Or.inl (by decide))]
  rw [tLog_85, tFindSlot_ne .equality .finalRounds 5 5 _ _ _ _ tKey_84 (Or.inl (by decide))]
  rw [tLog_84, tFindSlot_ne .equality .copy 5 6 _ _ _ _ tKey_83 (Or.inl (by decide))]
  rw [tLog_83, tFindSlot_ne .equality .finalRounds 5 4 _ _ _ _ tKey_82 (Or.inl (by decide))]
  rw [tLog_82, tFindSlot_ne .equality .copy 5 6 _ _ _ _ tKey_81 (Or.inl (by decide))]
  rw [tLog_81, tFindSlot_ne .equality .finalRounds 5 3 _ _ _ _ tKey_80 (Or.inl (by decide))]
  rw [tLog_80, tFindSlot_ne .equality .copy 5 6 _ _ _ _ tKey_79 (Or.inl (by decide))]
  rw [tLog_79, tFindSlot_ne .equality .finalRounds 5 2 _ _ _ _ tKey_78 (Or.inl (by decide))]
  rw [tLog_78, tFindSlot_ne .equality .copy 5 6 _ _ _ _ tKey_77 (Or.inl (by decide))]
  rw [tLog_77, tFindSlot_ne .equality .finalRounds 5 1 _ _ _ _ tKey_76 (Or.inl (by decide))]
  rw [tLog_76, tFindSlot_ne .equality .copy 5 6 _ _ _ _ tKey_75 (Or.inl (by decide))]
  rw [tLog_75, tFindSlot_ne .equality .finalRounds 5 0 _ _ _ _ tKey_74 (Or.inl (by decide))]
  rw [tLog_74, tFindSlot_ne .equality .copy 5 6 _ _ _ _ tKey_73 (Or.inl (by decide))]
  rw [tLog_73, tFindSlot_ne .equality .finalBatch 5 0 _ _ _ _ tKey_72 (Or.inl (by decide))]
  rw [tLog_72, tFindSlot_ne .equality .copy 5 6 _ _ _ _ tKey_71 (Or.inl (by decide))]
  rw [tLog_71, tFindSlot_ne .equality .residual 5 0 _ _ _ _ tKey_70 (Or.inl (by decide))]
  rw [tLog_70, tFindSlot_ne .equality .copy 5 6 _ _ _ _ tKey_69 (Or.inl (by decide))]
  rw [tLog_69, tFindSlot_ne .equality .copy 5 6 _ _ _ _ tKey_68 (Or.inl (by decide))]
  rw [tLog_68, tFindSlot_ne .equality .copy 5 6 _ _ _ _ tKey_67 (Or.inl (by decide))]
  rw [tLog_67, tFindSlot_ne .equality .queries 5 0 _ _ _ _ tKey_66 (Or.inl (by decide))]
  rw [tLog_66, tFindSlot_ne .equality .copy 5 6 _ _ _ _ tKey_65 (Or.inl (by decide))]
  rw [tLog_65, tFindSlot_ne .equality .fold₁ 5 0 _ _ _ _ tKey_64 (Or.inl (by decide))]
  rw [tLog_64, tFindSlot_ne .equality .copy 5 6 _ _ _ _ tKey_63 (Or.inl (by decide))]
  rw [tLog_63, tFindSlot_ne .equality .fold₀ 5 0 _ _ _ _ tKey_62 (Or.inl (by decide))]
  rw [tLog_62, tFindSlot_ne .equality .copy 5 6 _ _ _ _ tKey_61 (Or.inl (by decide))]
  rw [tLog_61, tFindSlot_ne .equality .kappa 5 0 _ _ _ _ tKey_60 (Or.inl (by decide))]
  rw [tLog_60, tFindSlot_ne .equality .copy 5 6 _ _ _ _ tKey_59 (Or.inl (by decide))]
  rw [tLog_59, tFindSlot_ne .equality .affineBatch 5 0 _ _ _ _ tKey_58 (Or.inl (by decide))]
  rw [tLog_58, tFindSlot_ne .equality .copy 5 5 _ _ _ _ tKey_57 (Or.inl (by decide))]
  rw [tLog_57, tFindSlot_ne .equality .copy 5 6 _ _ _ _ tKey_56 (Or.inl (by decide))]
  rw [tLog_56, tFindSlot_ne .equality .ood 5 0 _ _ _ _ tKey_55 (Or.inl (by decide))]
  rw [tLog_55, tFindSlot_ne .equality .copy 5 6 _ _ _ _ tKey_54 (Or.inl (by decide))]
  rw [tLog_54, tFindSlot_ne .equality .masked 5 9 _ _ _ _ tKey_53 (Or.inl (by decide))]
  rw [tLog_53, tFindSlot_ne .equality .copy 5 6 _ _ _ _ tKey_52 (Or.inl (by decide))]
  rw [tLog_52, tFindSlot_ne .equality .masked 5 8 _ _ _ _ tKey_51 (Or.inl (by decide))]
  rw [tLog_51, tFindSlot_ne .equality .copy 5 6 _ _ _ _ tKey_50 (Or.inl (by decide))]
  rw [tLog_50, tFindSlot_ne .equality .masked 5 7 _ _ _ _ tKey_49 (Or.inl (by decide))]
  rw [tLog_49, tFindSlot_ne .equality .copy 5 6 _ _ _ _ tKey_48 (Or.inl (by decide))]
  rw [tLog_48, tFindSlot_ne .equality .masked 5 6 _ _ _ _ tKey_47 (Or.inl (by decide))]
  rw [tLog_47, tFindSlot_ne .equality .copy 5 6 _ _ _ _ tKey_46 (Or.inl (by decide))]
  rw [tLog_46, tFindSlot_ne .equality .masked 5 5 _ _ _ _ tKey_45 (Or.inl (by decide))]
  rw [tLog_45, tFindSlot_ne .equality .copy 5 6 _ _ _ _ tKey_44 (Or.inl (by decide))]
  rw [tLog_44, tFindSlot_ne .equality .masked 5 4 _ _ _ _ tKey_43 (Or.inl (by decide))]
  rw [tLog_43, tFindSlot_ne .equality .copy 5 6 _ _ _ _ tKey_42 (Or.inl (by decide))]
  rw [tLog_42, tFindSlot_ne .equality .masked 5 3 _ _ _ _ tKey_41 (Or.inl (by decide))]
  rw [tLog_41, tFindSlot_ne .equality .copy 5 6 _ _ _ _ tKey_40 (Or.inl (by decide))]
  rw [tLog_40, tFindSlot_ne .equality .masked 5 2 _ _ _ _ tKey_39 (Or.inl (by decide))]
  rw [tLog_39, tFindSlot_ne .equality .copy 5 6 _ _ _ _ tKey_38 (Or.inl (by decide))]
  rw [tLog_38, tFindSlot_ne .equality .masked 5 1 _ _ _ _ tKey_37 (Or.inl (by decide))]
  rw [tLog_37, tFindSlot_ne .equality .copy 5 6 _ _ _ _ tKey_36 (Or.inl (by decide))]
  rw [tLog_36, tFindSlot_ne .equality .masked 5 0 _ _ _ _ tKey_35 (Or.inl (by decide))]
  rw [tLog_35, tFindSlot_ne .equality .copy 5 6 _ _ _ _ tKey_34 (Or.inl (by decide))]
  rw [tLog_34, tFindSlot_ne .equality .eta 5 0 _ _ _ _ tKey_33 (Or.inl (by decide))]
  rw [tLog_33, tFindSlot_ne .equality .copy 5 6 _ _ _ _ tKey_32 (Or.inl (by decide))]
  rw [tLog_32, tFindSlot_ne .equality .mu 5 0 _ _ _ _ tKey_31 (Or.inl (by decide))]
  rw [tLog_31, tFindSlot_ne .equality .copy 5 6 _ _ _ _ tKey_30 (Or.inl (by decide))]
  rw [tLog_30, tFindSlot_ne .equality .equality 5 9 _ _ _ _ tKey_29 (Or.inr (by decide))]
  rw [tLog_29, tFindSlot_ne .equality .copy 5 6 _ _ _ _ tKey_28 (Or.inl (by decide))]
  rw [tLog_28, tFindSlot_ne .equality .equality 5 8 _ _ _ _ tKey_27 (Or.inr (by decide))]
  rw [tLog_27, tFindSlot_ne .equality .copy 5 6 _ _ _ _ tKey_26 (Or.inl (by decide))]
  rw [tLog_26, tFindSlot_ne .equality .equality 5 7 _ _ _ _ tKey_25 (Or.inr (by decide))]
  rw [tLog_25, tFindSlot_ne .equality .copy 5 6 _ _ _ _ tKey_24 (Or.inl (by decide))]
  rw [tLog_24, tFindSlot_ne .equality .equality 5 6 _ _ _ _ tKey_23 (Or.inr (by decide))]
  rw [tLog_23, tFindSlot_ne .equality .copy 5 6 _ _ _ _ tKey_22 (Or.inl (by decide))]
  rw [tLog_22, tFindSlot_eq .equality 5 _ _ _ _ tKey_21]
theorem tFindSlot_equality_6 :
    findSlot tr .equality 6 tLog = some ⟨⟨34, by decide⟩, (transDig ⟨33, by decide⟩), 0, tLog_23⟩ := by
  change findSlot tr .equality 6 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .equality .copy 6 6 _ _ _ _ tKey_85 (Or.inl (by decide))]
  rw [tLog_85, tFindSlot_ne .equality .finalRounds 6 5 _ _ _ _ tKey_84 (Or.inl (by decide))]
  rw [tLog_84, tFindSlot_ne .equality .copy 6 6 _ _ _ _ tKey_83 (Or.inl (by decide))]
  rw [tLog_83, tFindSlot_ne .equality .finalRounds 6 4 _ _ _ _ tKey_82 (Or.inl (by decide))]
  rw [tLog_82, tFindSlot_ne .equality .copy 6 6 _ _ _ _ tKey_81 (Or.inl (by decide))]
  rw [tLog_81, tFindSlot_ne .equality .finalRounds 6 3 _ _ _ _ tKey_80 (Or.inl (by decide))]
  rw [tLog_80, tFindSlot_ne .equality .copy 6 6 _ _ _ _ tKey_79 (Or.inl (by decide))]
  rw [tLog_79, tFindSlot_ne .equality .finalRounds 6 2 _ _ _ _ tKey_78 (Or.inl (by decide))]
  rw [tLog_78, tFindSlot_ne .equality .copy 6 6 _ _ _ _ tKey_77 (Or.inl (by decide))]
  rw [tLog_77, tFindSlot_ne .equality .finalRounds 6 1 _ _ _ _ tKey_76 (Or.inl (by decide))]
  rw [tLog_76, tFindSlot_ne .equality .copy 6 6 _ _ _ _ tKey_75 (Or.inl (by decide))]
  rw [tLog_75, tFindSlot_ne .equality .finalRounds 6 0 _ _ _ _ tKey_74 (Or.inl (by decide))]
  rw [tLog_74, tFindSlot_ne .equality .copy 6 6 _ _ _ _ tKey_73 (Or.inl (by decide))]
  rw [tLog_73, tFindSlot_ne .equality .finalBatch 6 0 _ _ _ _ tKey_72 (Or.inl (by decide))]
  rw [tLog_72, tFindSlot_ne .equality .copy 6 6 _ _ _ _ tKey_71 (Or.inl (by decide))]
  rw [tLog_71, tFindSlot_ne .equality .residual 6 0 _ _ _ _ tKey_70 (Or.inl (by decide))]
  rw [tLog_70, tFindSlot_ne .equality .copy 6 6 _ _ _ _ tKey_69 (Or.inl (by decide))]
  rw [tLog_69, tFindSlot_ne .equality .copy 6 6 _ _ _ _ tKey_68 (Or.inl (by decide))]
  rw [tLog_68, tFindSlot_ne .equality .copy 6 6 _ _ _ _ tKey_67 (Or.inl (by decide))]
  rw [tLog_67, tFindSlot_ne .equality .queries 6 0 _ _ _ _ tKey_66 (Or.inl (by decide))]
  rw [tLog_66, tFindSlot_ne .equality .copy 6 6 _ _ _ _ tKey_65 (Or.inl (by decide))]
  rw [tLog_65, tFindSlot_ne .equality .fold₁ 6 0 _ _ _ _ tKey_64 (Or.inl (by decide))]
  rw [tLog_64, tFindSlot_ne .equality .copy 6 6 _ _ _ _ tKey_63 (Or.inl (by decide))]
  rw [tLog_63, tFindSlot_ne .equality .fold₀ 6 0 _ _ _ _ tKey_62 (Or.inl (by decide))]
  rw [tLog_62, tFindSlot_ne .equality .copy 6 6 _ _ _ _ tKey_61 (Or.inl (by decide))]
  rw [tLog_61, tFindSlot_ne .equality .kappa 6 0 _ _ _ _ tKey_60 (Or.inl (by decide))]
  rw [tLog_60, tFindSlot_ne .equality .copy 6 6 _ _ _ _ tKey_59 (Or.inl (by decide))]
  rw [tLog_59, tFindSlot_ne .equality .affineBatch 6 0 _ _ _ _ tKey_58 (Or.inl (by decide))]
  rw [tLog_58, tFindSlot_ne .equality .copy 6 5 _ _ _ _ tKey_57 (Or.inl (by decide))]
  rw [tLog_57, tFindSlot_ne .equality .copy 6 6 _ _ _ _ tKey_56 (Or.inl (by decide))]
  rw [tLog_56, tFindSlot_ne .equality .ood 6 0 _ _ _ _ tKey_55 (Or.inl (by decide))]
  rw [tLog_55, tFindSlot_ne .equality .copy 6 6 _ _ _ _ tKey_54 (Or.inl (by decide))]
  rw [tLog_54, tFindSlot_ne .equality .masked 6 9 _ _ _ _ tKey_53 (Or.inl (by decide))]
  rw [tLog_53, tFindSlot_ne .equality .copy 6 6 _ _ _ _ tKey_52 (Or.inl (by decide))]
  rw [tLog_52, tFindSlot_ne .equality .masked 6 8 _ _ _ _ tKey_51 (Or.inl (by decide))]
  rw [tLog_51, tFindSlot_ne .equality .copy 6 6 _ _ _ _ tKey_50 (Or.inl (by decide))]
  rw [tLog_50, tFindSlot_ne .equality .masked 6 7 _ _ _ _ tKey_49 (Or.inl (by decide))]
  rw [tLog_49, tFindSlot_ne .equality .copy 6 6 _ _ _ _ tKey_48 (Or.inl (by decide))]
  rw [tLog_48, tFindSlot_ne .equality .masked 6 6 _ _ _ _ tKey_47 (Or.inl (by decide))]
  rw [tLog_47, tFindSlot_ne .equality .copy 6 6 _ _ _ _ tKey_46 (Or.inl (by decide))]
  rw [tLog_46, tFindSlot_ne .equality .masked 6 5 _ _ _ _ tKey_45 (Or.inl (by decide))]
  rw [tLog_45, tFindSlot_ne .equality .copy 6 6 _ _ _ _ tKey_44 (Or.inl (by decide))]
  rw [tLog_44, tFindSlot_ne .equality .masked 6 4 _ _ _ _ tKey_43 (Or.inl (by decide))]
  rw [tLog_43, tFindSlot_ne .equality .copy 6 6 _ _ _ _ tKey_42 (Or.inl (by decide))]
  rw [tLog_42, tFindSlot_ne .equality .masked 6 3 _ _ _ _ tKey_41 (Or.inl (by decide))]
  rw [tLog_41, tFindSlot_ne .equality .copy 6 6 _ _ _ _ tKey_40 (Or.inl (by decide))]
  rw [tLog_40, tFindSlot_ne .equality .masked 6 2 _ _ _ _ tKey_39 (Or.inl (by decide))]
  rw [tLog_39, tFindSlot_ne .equality .copy 6 6 _ _ _ _ tKey_38 (Or.inl (by decide))]
  rw [tLog_38, tFindSlot_ne .equality .masked 6 1 _ _ _ _ tKey_37 (Or.inl (by decide))]
  rw [tLog_37, tFindSlot_ne .equality .copy 6 6 _ _ _ _ tKey_36 (Or.inl (by decide))]
  rw [tLog_36, tFindSlot_ne .equality .masked 6 0 _ _ _ _ tKey_35 (Or.inl (by decide))]
  rw [tLog_35, tFindSlot_ne .equality .copy 6 6 _ _ _ _ tKey_34 (Or.inl (by decide))]
  rw [tLog_34, tFindSlot_ne .equality .eta 6 0 _ _ _ _ tKey_33 (Or.inl (by decide))]
  rw [tLog_33, tFindSlot_ne .equality .copy 6 6 _ _ _ _ tKey_32 (Or.inl (by decide))]
  rw [tLog_32, tFindSlot_ne .equality .mu 6 0 _ _ _ _ tKey_31 (Or.inl (by decide))]
  rw [tLog_31, tFindSlot_ne .equality .copy 6 6 _ _ _ _ tKey_30 (Or.inl (by decide))]
  rw [tLog_30, tFindSlot_ne .equality .equality 6 9 _ _ _ _ tKey_29 (Or.inr (by decide))]
  rw [tLog_29, tFindSlot_ne .equality .copy 6 6 _ _ _ _ tKey_28 (Or.inl (by decide))]
  rw [tLog_28, tFindSlot_ne .equality .equality 6 8 _ _ _ _ tKey_27 (Or.inr (by decide))]
  rw [tLog_27, tFindSlot_ne .equality .copy 6 6 _ _ _ _ tKey_26 (Or.inl (by decide))]
  rw [tLog_26, tFindSlot_ne .equality .equality 6 7 _ _ _ _ tKey_25 (Or.inr (by decide))]
  rw [tLog_25, tFindSlot_ne .equality .copy 6 6 _ _ _ _ tKey_24 (Or.inl (by decide))]
  rw [tLog_24, tFindSlot_eq .equality 6 _ _ _ _ tKey_23]
theorem tFindSlot_equality_7 :
    findSlot tr .equality 7 tLog = some ⟨⟨37, by decide⟩, (transDig ⟨36, by decide⟩), 0, tLog_25⟩ := by
  change findSlot tr .equality 7 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .equality .copy 7 6 _ _ _ _ tKey_85 (Or.inl (by decide))]
  rw [tLog_85, tFindSlot_ne .equality .finalRounds 7 5 _ _ _ _ tKey_84 (Or.inl (by decide))]
  rw [tLog_84, tFindSlot_ne .equality .copy 7 6 _ _ _ _ tKey_83 (Or.inl (by decide))]
  rw [tLog_83, tFindSlot_ne .equality .finalRounds 7 4 _ _ _ _ tKey_82 (Or.inl (by decide))]
  rw [tLog_82, tFindSlot_ne .equality .copy 7 6 _ _ _ _ tKey_81 (Or.inl (by decide))]
  rw [tLog_81, tFindSlot_ne .equality .finalRounds 7 3 _ _ _ _ tKey_80 (Or.inl (by decide))]
  rw [tLog_80, tFindSlot_ne .equality .copy 7 6 _ _ _ _ tKey_79 (Or.inl (by decide))]
  rw [tLog_79, tFindSlot_ne .equality .finalRounds 7 2 _ _ _ _ tKey_78 (Or.inl (by decide))]
  rw [tLog_78, tFindSlot_ne .equality .copy 7 6 _ _ _ _ tKey_77 (Or.inl (by decide))]
  rw [tLog_77, tFindSlot_ne .equality .finalRounds 7 1 _ _ _ _ tKey_76 (Or.inl (by decide))]
  rw [tLog_76, tFindSlot_ne .equality .copy 7 6 _ _ _ _ tKey_75 (Or.inl (by decide))]
  rw [tLog_75, tFindSlot_ne .equality .finalRounds 7 0 _ _ _ _ tKey_74 (Or.inl (by decide))]
  rw [tLog_74, tFindSlot_ne .equality .copy 7 6 _ _ _ _ tKey_73 (Or.inl (by decide))]
  rw [tLog_73, tFindSlot_ne .equality .finalBatch 7 0 _ _ _ _ tKey_72 (Or.inl (by decide))]
  rw [tLog_72, tFindSlot_ne .equality .copy 7 6 _ _ _ _ tKey_71 (Or.inl (by decide))]
  rw [tLog_71, tFindSlot_ne .equality .residual 7 0 _ _ _ _ tKey_70 (Or.inl (by decide))]
  rw [tLog_70, tFindSlot_ne .equality .copy 7 6 _ _ _ _ tKey_69 (Or.inl (by decide))]
  rw [tLog_69, tFindSlot_ne .equality .copy 7 6 _ _ _ _ tKey_68 (Or.inl (by decide))]
  rw [tLog_68, tFindSlot_ne .equality .copy 7 6 _ _ _ _ tKey_67 (Or.inl (by decide))]
  rw [tLog_67, tFindSlot_ne .equality .queries 7 0 _ _ _ _ tKey_66 (Or.inl (by decide))]
  rw [tLog_66, tFindSlot_ne .equality .copy 7 6 _ _ _ _ tKey_65 (Or.inl (by decide))]
  rw [tLog_65, tFindSlot_ne .equality .fold₁ 7 0 _ _ _ _ tKey_64 (Or.inl (by decide))]
  rw [tLog_64, tFindSlot_ne .equality .copy 7 6 _ _ _ _ tKey_63 (Or.inl (by decide))]
  rw [tLog_63, tFindSlot_ne .equality .fold₀ 7 0 _ _ _ _ tKey_62 (Or.inl (by decide))]
  rw [tLog_62, tFindSlot_ne .equality .copy 7 6 _ _ _ _ tKey_61 (Or.inl (by decide))]
  rw [tLog_61, tFindSlot_ne .equality .kappa 7 0 _ _ _ _ tKey_60 (Or.inl (by decide))]
  rw [tLog_60, tFindSlot_ne .equality .copy 7 6 _ _ _ _ tKey_59 (Or.inl (by decide))]
  rw [tLog_59, tFindSlot_ne .equality .affineBatch 7 0 _ _ _ _ tKey_58 (Or.inl (by decide))]
  rw [tLog_58, tFindSlot_ne .equality .copy 7 5 _ _ _ _ tKey_57 (Or.inl (by decide))]
  rw [tLog_57, tFindSlot_ne .equality .copy 7 6 _ _ _ _ tKey_56 (Or.inl (by decide))]
  rw [tLog_56, tFindSlot_ne .equality .ood 7 0 _ _ _ _ tKey_55 (Or.inl (by decide))]
  rw [tLog_55, tFindSlot_ne .equality .copy 7 6 _ _ _ _ tKey_54 (Or.inl (by decide))]
  rw [tLog_54, tFindSlot_ne .equality .masked 7 9 _ _ _ _ tKey_53 (Or.inl (by decide))]
  rw [tLog_53, tFindSlot_ne .equality .copy 7 6 _ _ _ _ tKey_52 (Or.inl (by decide))]
  rw [tLog_52, tFindSlot_ne .equality .masked 7 8 _ _ _ _ tKey_51 (Or.inl (by decide))]
  rw [tLog_51, tFindSlot_ne .equality .copy 7 6 _ _ _ _ tKey_50 (Or.inl (by decide))]
  rw [tLog_50, tFindSlot_ne .equality .masked 7 7 _ _ _ _ tKey_49 (Or.inl (by decide))]
  rw [tLog_49, tFindSlot_ne .equality .copy 7 6 _ _ _ _ tKey_48 (Or.inl (by decide))]
  rw [tLog_48, tFindSlot_ne .equality .masked 7 6 _ _ _ _ tKey_47 (Or.inl (by decide))]
  rw [tLog_47, tFindSlot_ne .equality .copy 7 6 _ _ _ _ tKey_46 (Or.inl (by decide))]
  rw [tLog_46, tFindSlot_ne .equality .masked 7 5 _ _ _ _ tKey_45 (Or.inl (by decide))]
  rw [tLog_45, tFindSlot_ne .equality .copy 7 6 _ _ _ _ tKey_44 (Or.inl (by decide))]
  rw [tLog_44, tFindSlot_ne .equality .masked 7 4 _ _ _ _ tKey_43 (Or.inl (by decide))]
  rw [tLog_43, tFindSlot_ne .equality .copy 7 6 _ _ _ _ tKey_42 (Or.inl (by decide))]
  rw [tLog_42, tFindSlot_ne .equality .masked 7 3 _ _ _ _ tKey_41 (Or.inl (by decide))]
  rw [tLog_41, tFindSlot_ne .equality .copy 7 6 _ _ _ _ tKey_40 (Or.inl (by decide))]
  rw [tLog_40, tFindSlot_ne .equality .masked 7 2 _ _ _ _ tKey_39 (Or.inl (by decide))]
  rw [tLog_39, tFindSlot_ne .equality .copy 7 6 _ _ _ _ tKey_38 (Or.inl (by decide))]
  rw [tLog_38, tFindSlot_ne .equality .masked 7 1 _ _ _ _ tKey_37 (Or.inl (by decide))]
  rw [tLog_37, tFindSlot_ne .equality .copy 7 6 _ _ _ _ tKey_36 (Or.inl (by decide))]
  rw [tLog_36, tFindSlot_ne .equality .masked 7 0 _ _ _ _ tKey_35 (Or.inl (by decide))]
  rw [tLog_35, tFindSlot_ne .equality .copy 7 6 _ _ _ _ tKey_34 (Or.inl (by decide))]
  rw [tLog_34, tFindSlot_ne .equality .eta 7 0 _ _ _ _ tKey_33 (Or.inl (by decide))]
  rw [tLog_33, tFindSlot_ne .equality .copy 7 6 _ _ _ _ tKey_32 (Or.inl (by decide))]
  rw [tLog_32, tFindSlot_ne .equality .mu 7 0 _ _ _ _ tKey_31 (Or.inl (by decide))]
  rw [tLog_31, tFindSlot_ne .equality .copy 7 6 _ _ _ _ tKey_30 (Or.inl (by decide))]
  rw [tLog_30, tFindSlot_ne .equality .equality 7 9 _ _ _ _ tKey_29 (Or.inr (by decide))]
  rw [tLog_29, tFindSlot_ne .equality .copy 7 6 _ _ _ _ tKey_28 (Or.inl (by decide))]
  rw [tLog_28, tFindSlot_ne .equality .equality 7 8 _ _ _ _ tKey_27 (Or.inr (by decide))]
  rw [tLog_27, tFindSlot_ne .equality .copy 7 6 _ _ _ _ tKey_26 (Or.inl (by decide))]
  rw [tLog_26, tFindSlot_eq .equality 7 _ _ _ _ tKey_25]
theorem tFindSlot_equality_8 :
    findSlot tr .equality 8 tLog = some ⟨⟨40, by decide⟩, (transDig ⟨39, by decide⟩), 0, tLog_27⟩ := by
  change findSlot tr .equality 8 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .equality .copy 8 6 _ _ _ _ tKey_85 (Or.inl (by decide))]
  rw [tLog_85, tFindSlot_ne .equality .finalRounds 8 5 _ _ _ _ tKey_84 (Or.inl (by decide))]
  rw [tLog_84, tFindSlot_ne .equality .copy 8 6 _ _ _ _ tKey_83 (Or.inl (by decide))]
  rw [tLog_83, tFindSlot_ne .equality .finalRounds 8 4 _ _ _ _ tKey_82 (Or.inl (by decide))]
  rw [tLog_82, tFindSlot_ne .equality .copy 8 6 _ _ _ _ tKey_81 (Or.inl (by decide))]
  rw [tLog_81, tFindSlot_ne .equality .finalRounds 8 3 _ _ _ _ tKey_80 (Or.inl (by decide))]
  rw [tLog_80, tFindSlot_ne .equality .copy 8 6 _ _ _ _ tKey_79 (Or.inl (by decide))]
  rw [tLog_79, tFindSlot_ne .equality .finalRounds 8 2 _ _ _ _ tKey_78 (Or.inl (by decide))]
  rw [tLog_78, tFindSlot_ne .equality .copy 8 6 _ _ _ _ tKey_77 (Or.inl (by decide))]
  rw [tLog_77, tFindSlot_ne .equality .finalRounds 8 1 _ _ _ _ tKey_76 (Or.inl (by decide))]
  rw [tLog_76, tFindSlot_ne .equality .copy 8 6 _ _ _ _ tKey_75 (Or.inl (by decide))]
  rw [tLog_75, tFindSlot_ne .equality .finalRounds 8 0 _ _ _ _ tKey_74 (Or.inl (by decide))]
  rw [tLog_74, tFindSlot_ne .equality .copy 8 6 _ _ _ _ tKey_73 (Or.inl (by decide))]
  rw [tLog_73, tFindSlot_ne .equality .finalBatch 8 0 _ _ _ _ tKey_72 (Or.inl (by decide))]
  rw [tLog_72, tFindSlot_ne .equality .copy 8 6 _ _ _ _ tKey_71 (Or.inl (by decide))]
  rw [tLog_71, tFindSlot_ne .equality .residual 8 0 _ _ _ _ tKey_70 (Or.inl (by decide))]
  rw [tLog_70, tFindSlot_ne .equality .copy 8 6 _ _ _ _ tKey_69 (Or.inl (by decide))]
  rw [tLog_69, tFindSlot_ne .equality .copy 8 6 _ _ _ _ tKey_68 (Or.inl (by decide))]
  rw [tLog_68, tFindSlot_ne .equality .copy 8 6 _ _ _ _ tKey_67 (Or.inl (by decide))]
  rw [tLog_67, tFindSlot_ne .equality .queries 8 0 _ _ _ _ tKey_66 (Or.inl (by decide))]
  rw [tLog_66, tFindSlot_ne .equality .copy 8 6 _ _ _ _ tKey_65 (Or.inl (by decide))]
  rw [tLog_65, tFindSlot_ne .equality .fold₁ 8 0 _ _ _ _ tKey_64 (Or.inl (by decide))]
  rw [tLog_64, tFindSlot_ne .equality .copy 8 6 _ _ _ _ tKey_63 (Or.inl (by decide))]
  rw [tLog_63, tFindSlot_ne .equality .fold₀ 8 0 _ _ _ _ tKey_62 (Or.inl (by decide))]
  rw [tLog_62, tFindSlot_ne .equality .copy 8 6 _ _ _ _ tKey_61 (Or.inl (by decide))]
  rw [tLog_61, tFindSlot_ne .equality .kappa 8 0 _ _ _ _ tKey_60 (Or.inl (by decide))]
  rw [tLog_60, tFindSlot_ne .equality .copy 8 6 _ _ _ _ tKey_59 (Or.inl (by decide))]
  rw [tLog_59, tFindSlot_ne .equality .affineBatch 8 0 _ _ _ _ tKey_58 (Or.inl (by decide))]
  rw [tLog_58, tFindSlot_ne .equality .copy 8 5 _ _ _ _ tKey_57 (Or.inl (by decide))]
  rw [tLog_57, tFindSlot_ne .equality .copy 8 6 _ _ _ _ tKey_56 (Or.inl (by decide))]
  rw [tLog_56, tFindSlot_ne .equality .ood 8 0 _ _ _ _ tKey_55 (Or.inl (by decide))]
  rw [tLog_55, tFindSlot_ne .equality .copy 8 6 _ _ _ _ tKey_54 (Or.inl (by decide))]
  rw [tLog_54, tFindSlot_ne .equality .masked 8 9 _ _ _ _ tKey_53 (Or.inl (by decide))]
  rw [tLog_53, tFindSlot_ne .equality .copy 8 6 _ _ _ _ tKey_52 (Or.inl (by decide))]
  rw [tLog_52, tFindSlot_ne .equality .masked 8 8 _ _ _ _ tKey_51 (Or.inl (by decide))]
  rw [tLog_51, tFindSlot_ne .equality .copy 8 6 _ _ _ _ tKey_50 (Or.inl (by decide))]
  rw [tLog_50, tFindSlot_ne .equality .masked 8 7 _ _ _ _ tKey_49 (Or.inl (by decide))]
  rw [tLog_49, tFindSlot_ne .equality .copy 8 6 _ _ _ _ tKey_48 (Or.inl (by decide))]
  rw [tLog_48, tFindSlot_ne .equality .masked 8 6 _ _ _ _ tKey_47 (Or.inl (by decide))]
  rw [tLog_47, tFindSlot_ne .equality .copy 8 6 _ _ _ _ tKey_46 (Or.inl (by decide))]
  rw [tLog_46, tFindSlot_ne .equality .masked 8 5 _ _ _ _ tKey_45 (Or.inl (by decide))]
  rw [tLog_45, tFindSlot_ne .equality .copy 8 6 _ _ _ _ tKey_44 (Or.inl (by decide))]
  rw [tLog_44, tFindSlot_ne .equality .masked 8 4 _ _ _ _ tKey_43 (Or.inl (by decide))]
  rw [tLog_43, tFindSlot_ne .equality .copy 8 6 _ _ _ _ tKey_42 (Or.inl (by decide))]
  rw [tLog_42, tFindSlot_ne .equality .masked 8 3 _ _ _ _ tKey_41 (Or.inl (by decide))]
  rw [tLog_41, tFindSlot_ne .equality .copy 8 6 _ _ _ _ tKey_40 (Or.inl (by decide))]
  rw [tLog_40, tFindSlot_ne .equality .masked 8 2 _ _ _ _ tKey_39 (Or.inl (by decide))]
  rw [tLog_39, tFindSlot_ne .equality .copy 8 6 _ _ _ _ tKey_38 (Or.inl (by decide))]
  rw [tLog_38, tFindSlot_ne .equality .masked 8 1 _ _ _ _ tKey_37 (Or.inl (by decide))]
  rw [tLog_37, tFindSlot_ne .equality .copy 8 6 _ _ _ _ tKey_36 (Or.inl (by decide))]
  rw [tLog_36, tFindSlot_ne .equality .masked 8 0 _ _ _ _ tKey_35 (Or.inl (by decide))]
  rw [tLog_35, tFindSlot_ne .equality .copy 8 6 _ _ _ _ tKey_34 (Or.inl (by decide))]
  rw [tLog_34, tFindSlot_ne .equality .eta 8 0 _ _ _ _ tKey_33 (Or.inl (by decide))]
  rw [tLog_33, tFindSlot_ne .equality .copy 8 6 _ _ _ _ tKey_32 (Or.inl (by decide))]
  rw [tLog_32, tFindSlot_ne .equality .mu 8 0 _ _ _ _ tKey_31 (Or.inl (by decide))]
  rw [tLog_31, tFindSlot_ne .equality .copy 8 6 _ _ _ _ tKey_30 (Or.inl (by decide))]
  rw [tLog_30, tFindSlot_ne .equality .equality 8 9 _ _ _ _ tKey_29 (Or.inr (by decide))]
  rw [tLog_29, tFindSlot_ne .equality .copy 8 6 _ _ _ _ tKey_28 (Or.inl (by decide))]
  rw [tLog_28, tFindSlot_eq .equality 8 _ _ _ _ tKey_27]
theorem tFindSlot_equality_9 :
    findSlot tr .equality 9 tLog = some ⟨⟨43, by decide⟩, (transDig ⟨42, by decide⟩), 0, tLog_29⟩ := by
  change findSlot tr .equality 9 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .equality .copy 9 6 _ _ _ _ tKey_85 (Or.inl (by decide))]
  rw [tLog_85, tFindSlot_ne .equality .finalRounds 9 5 _ _ _ _ tKey_84 (Or.inl (by decide))]
  rw [tLog_84, tFindSlot_ne .equality .copy 9 6 _ _ _ _ tKey_83 (Or.inl (by decide))]
  rw [tLog_83, tFindSlot_ne .equality .finalRounds 9 4 _ _ _ _ tKey_82 (Or.inl (by decide))]
  rw [tLog_82, tFindSlot_ne .equality .copy 9 6 _ _ _ _ tKey_81 (Or.inl (by decide))]
  rw [tLog_81, tFindSlot_ne .equality .finalRounds 9 3 _ _ _ _ tKey_80 (Or.inl (by decide))]
  rw [tLog_80, tFindSlot_ne .equality .copy 9 6 _ _ _ _ tKey_79 (Or.inl (by decide))]
  rw [tLog_79, tFindSlot_ne .equality .finalRounds 9 2 _ _ _ _ tKey_78 (Or.inl (by decide))]
  rw [tLog_78, tFindSlot_ne .equality .copy 9 6 _ _ _ _ tKey_77 (Or.inl (by decide))]
  rw [tLog_77, tFindSlot_ne .equality .finalRounds 9 1 _ _ _ _ tKey_76 (Or.inl (by decide))]
  rw [tLog_76, tFindSlot_ne .equality .copy 9 6 _ _ _ _ tKey_75 (Or.inl (by decide))]
  rw [tLog_75, tFindSlot_ne .equality .finalRounds 9 0 _ _ _ _ tKey_74 (Or.inl (by decide))]
  rw [tLog_74, tFindSlot_ne .equality .copy 9 6 _ _ _ _ tKey_73 (Or.inl (by decide))]
  rw [tLog_73, tFindSlot_ne .equality .finalBatch 9 0 _ _ _ _ tKey_72 (Or.inl (by decide))]
  rw [tLog_72, tFindSlot_ne .equality .copy 9 6 _ _ _ _ tKey_71 (Or.inl (by decide))]
  rw [tLog_71, tFindSlot_ne .equality .residual 9 0 _ _ _ _ tKey_70 (Or.inl (by decide))]
  rw [tLog_70, tFindSlot_ne .equality .copy 9 6 _ _ _ _ tKey_69 (Or.inl (by decide))]
  rw [tLog_69, tFindSlot_ne .equality .copy 9 6 _ _ _ _ tKey_68 (Or.inl (by decide))]
  rw [tLog_68, tFindSlot_ne .equality .copy 9 6 _ _ _ _ tKey_67 (Or.inl (by decide))]
  rw [tLog_67, tFindSlot_ne .equality .queries 9 0 _ _ _ _ tKey_66 (Or.inl (by decide))]
  rw [tLog_66, tFindSlot_ne .equality .copy 9 6 _ _ _ _ tKey_65 (Or.inl (by decide))]
  rw [tLog_65, tFindSlot_ne .equality .fold₁ 9 0 _ _ _ _ tKey_64 (Or.inl (by decide))]
  rw [tLog_64, tFindSlot_ne .equality .copy 9 6 _ _ _ _ tKey_63 (Or.inl (by decide))]
  rw [tLog_63, tFindSlot_ne .equality .fold₀ 9 0 _ _ _ _ tKey_62 (Or.inl (by decide))]
  rw [tLog_62, tFindSlot_ne .equality .copy 9 6 _ _ _ _ tKey_61 (Or.inl (by decide))]
  rw [tLog_61, tFindSlot_ne .equality .kappa 9 0 _ _ _ _ tKey_60 (Or.inl (by decide))]
  rw [tLog_60, tFindSlot_ne .equality .copy 9 6 _ _ _ _ tKey_59 (Or.inl (by decide))]
  rw [tLog_59, tFindSlot_ne .equality .affineBatch 9 0 _ _ _ _ tKey_58 (Or.inl (by decide))]
  rw [tLog_58, tFindSlot_ne .equality .copy 9 5 _ _ _ _ tKey_57 (Or.inl (by decide))]
  rw [tLog_57, tFindSlot_ne .equality .copy 9 6 _ _ _ _ tKey_56 (Or.inl (by decide))]
  rw [tLog_56, tFindSlot_ne .equality .ood 9 0 _ _ _ _ tKey_55 (Or.inl (by decide))]
  rw [tLog_55, tFindSlot_ne .equality .copy 9 6 _ _ _ _ tKey_54 (Or.inl (by decide))]
  rw [tLog_54, tFindSlot_ne .equality .masked 9 9 _ _ _ _ tKey_53 (Or.inl (by decide))]
  rw [tLog_53, tFindSlot_ne .equality .copy 9 6 _ _ _ _ tKey_52 (Or.inl (by decide))]
  rw [tLog_52, tFindSlot_ne .equality .masked 9 8 _ _ _ _ tKey_51 (Or.inl (by decide))]
  rw [tLog_51, tFindSlot_ne .equality .copy 9 6 _ _ _ _ tKey_50 (Or.inl (by decide))]
  rw [tLog_50, tFindSlot_ne .equality .masked 9 7 _ _ _ _ tKey_49 (Or.inl (by decide))]
  rw [tLog_49, tFindSlot_ne .equality .copy 9 6 _ _ _ _ tKey_48 (Or.inl (by decide))]
  rw [tLog_48, tFindSlot_ne .equality .masked 9 6 _ _ _ _ tKey_47 (Or.inl (by decide))]
  rw [tLog_47, tFindSlot_ne .equality .copy 9 6 _ _ _ _ tKey_46 (Or.inl (by decide))]
  rw [tLog_46, tFindSlot_ne .equality .masked 9 5 _ _ _ _ tKey_45 (Or.inl (by decide))]
  rw [tLog_45, tFindSlot_ne .equality .copy 9 6 _ _ _ _ tKey_44 (Or.inl (by decide))]
  rw [tLog_44, tFindSlot_ne .equality .masked 9 4 _ _ _ _ tKey_43 (Or.inl (by decide))]
  rw [tLog_43, tFindSlot_ne .equality .copy 9 6 _ _ _ _ tKey_42 (Or.inl (by decide))]
  rw [tLog_42, tFindSlot_ne .equality .masked 9 3 _ _ _ _ tKey_41 (Or.inl (by decide))]
  rw [tLog_41, tFindSlot_ne .equality .copy 9 6 _ _ _ _ tKey_40 (Or.inl (by decide))]
  rw [tLog_40, tFindSlot_ne .equality .masked 9 2 _ _ _ _ tKey_39 (Or.inl (by decide))]
  rw [tLog_39, tFindSlot_ne .equality .copy 9 6 _ _ _ _ tKey_38 (Or.inl (by decide))]
  rw [tLog_38, tFindSlot_ne .equality .masked 9 1 _ _ _ _ tKey_37 (Or.inl (by decide))]
  rw [tLog_37, tFindSlot_ne .equality .copy 9 6 _ _ _ _ tKey_36 (Or.inl (by decide))]
  rw [tLog_36, tFindSlot_ne .equality .masked 9 0 _ _ _ _ tKey_35 (Or.inl (by decide))]
  rw [tLog_35, tFindSlot_ne .equality .copy 9 6 _ _ _ _ tKey_34 (Or.inl (by decide))]
  rw [tLog_34, tFindSlot_ne .equality .eta 9 0 _ _ _ _ tKey_33 (Or.inl (by decide))]
  rw [tLog_33, tFindSlot_ne .equality .copy 9 6 _ _ _ _ tKey_32 (Or.inl (by decide))]
  rw [tLog_32, tFindSlot_ne .equality .mu 9 0 _ _ _ _ tKey_31 (Or.inl (by decide))]
  rw [tLog_31, tFindSlot_ne .equality .copy 9 6 _ _ _ _ tKey_30 (Or.inl (by decide))]
  rw [tLog_30, tFindSlot_eq .equality 9 _ _ _ _ tKey_29]
theorem tFindSlot_mu_0 :
    findSlot tr .mu 0 tLog = some ⟨⟨46, by decide⟩, (transDig ⟨45, by decide⟩), 0, tLog_31⟩ := by
  change findSlot tr .mu 0 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .mu .copy 0 6 _ _ _ _ tKey_85 (Or.inl (by decide))]
  rw [tLog_85, tFindSlot_ne .mu .finalRounds 0 5 _ _ _ _ tKey_84 (Or.inl (by decide))]
  rw [tLog_84, tFindSlot_ne .mu .copy 0 6 _ _ _ _ tKey_83 (Or.inl (by decide))]
  rw [tLog_83, tFindSlot_ne .mu .finalRounds 0 4 _ _ _ _ tKey_82 (Or.inl (by decide))]
  rw [tLog_82, tFindSlot_ne .mu .copy 0 6 _ _ _ _ tKey_81 (Or.inl (by decide))]
  rw [tLog_81, tFindSlot_ne .mu .finalRounds 0 3 _ _ _ _ tKey_80 (Or.inl (by decide))]
  rw [tLog_80, tFindSlot_ne .mu .copy 0 6 _ _ _ _ tKey_79 (Or.inl (by decide))]
  rw [tLog_79, tFindSlot_ne .mu .finalRounds 0 2 _ _ _ _ tKey_78 (Or.inl (by decide))]
  rw [tLog_78, tFindSlot_ne .mu .copy 0 6 _ _ _ _ tKey_77 (Or.inl (by decide))]
  rw [tLog_77, tFindSlot_ne .mu .finalRounds 0 1 _ _ _ _ tKey_76 (Or.inl (by decide))]
  rw [tLog_76, tFindSlot_ne .mu .copy 0 6 _ _ _ _ tKey_75 (Or.inl (by decide))]
  rw [tLog_75, tFindSlot_ne .mu .finalRounds 0 0 _ _ _ _ tKey_74 (Or.inl (by decide))]
  rw [tLog_74, tFindSlot_ne .mu .copy 0 6 _ _ _ _ tKey_73 (Or.inl (by decide))]
  rw [tLog_73, tFindSlot_ne .mu .finalBatch 0 0 _ _ _ _ tKey_72 (Or.inl (by decide))]
  rw [tLog_72, tFindSlot_ne .mu .copy 0 6 _ _ _ _ tKey_71 (Or.inl (by decide))]
  rw [tLog_71, tFindSlot_ne .mu .residual 0 0 _ _ _ _ tKey_70 (Or.inl (by decide))]
  rw [tLog_70, tFindSlot_ne .mu .copy 0 6 _ _ _ _ tKey_69 (Or.inl (by decide))]
  rw [tLog_69, tFindSlot_ne .mu .copy 0 6 _ _ _ _ tKey_68 (Or.inl (by decide))]
  rw [tLog_68, tFindSlot_ne .mu .copy 0 6 _ _ _ _ tKey_67 (Or.inl (by decide))]
  rw [tLog_67, tFindSlot_ne .mu .queries 0 0 _ _ _ _ tKey_66 (Or.inl (by decide))]
  rw [tLog_66, tFindSlot_ne .mu .copy 0 6 _ _ _ _ tKey_65 (Or.inl (by decide))]
  rw [tLog_65, tFindSlot_ne .mu .fold₁ 0 0 _ _ _ _ tKey_64 (Or.inl (by decide))]
  rw [tLog_64, tFindSlot_ne .mu .copy 0 6 _ _ _ _ tKey_63 (Or.inl (by decide))]
  rw [tLog_63, tFindSlot_ne .mu .fold₀ 0 0 _ _ _ _ tKey_62 (Or.inl (by decide))]
  rw [tLog_62, tFindSlot_ne .mu .copy 0 6 _ _ _ _ tKey_61 (Or.inl (by decide))]
  rw [tLog_61, tFindSlot_ne .mu .kappa 0 0 _ _ _ _ tKey_60 (Or.inl (by decide))]
  rw [tLog_60, tFindSlot_ne .mu .copy 0 6 _ _ _ _ tKey_59 (Or.inl (by decide))]
  rw [tLog_59, tFindSlot_ne .mu .affineBatch 0 0 _ _ _ _ tKey_58 (Or.inl (by decide))]
  rw [tLog_58, tFindSlot_ne .mu .copy 0 5 _ _ _ _ tKey_57 (Or.inl (by decide))]
  rw [tLog_57, tFindSlot_ne .mu .copy 0 6 _ _ _ _ tKey_56 (Or.inl (by decide))]
  rw [tLog_56, tFindSlot_ne .mu .ood 0 0 _ _ _ _ tKey_55 (Or.inl (by decide))]
  rw [tLog_55, tFindSlot_ne .mu .copy 0 6 _ _ _ _ tKey_54 (Or.inl (by decide))]
  rw [tLog_54, tFindSlot_ne .mu .masked 0 9 _ _ _ _ tKey_53 (Or.inl (by decide))]
  rw [tLog_53, tFindSlot_ne .mu .copy 0 6 _ _ _ _ tKey_52 (Or.inl (by decide))]
  rw [tLog_52, tFindSlot_ne .mu .masked 0 8 _ _ _ _ tKey_51 (Or.inl (by decide))]
  rw [tLog_51, tFindSlot_ne .mu .copy 0 6 _ _ _ _ tKey_50 (Or.inl (by decide))]
  rw [tLog_50, tFindSlot_ne .mu .masked 0 7 _ _ _ _ tKey_49 (Or.inl (by decide))]
  rw [tLog_49, tFindSlot_ne .mu .copy 0 6 _ _ _ _ tKey_48 (Or.inl (by decide))]
  rw [tLog_48, tFindSlot_ne .mu .masked 0 6 _ _ _ _ tKey_47 (Or.inl (by decide))]
  rw [tLog_47, tFindSlot_ne .mu .copy 0 6 _ _ _ _ tKey_46 (Or.inl (by decide))]
  rw [tLog_46, tFindSlot_ne .mu .masked 0 5 _ _ _ _ tKey_45 (Or.inl (by decide))]
  rw [tLog_45, tFindSlot_ne .mu .copy 0 6 _ _ _ _ tKey_44 (Or.inl (by decide))]
  rw [tLog_44, tFindSlot_ne .mu .masked 0 4 _ _ _ _ tKey_43 (Or.inl (by decide))]
  rw [tLog_43, tFindSlot_ne .mu .copy 0 6 _ _ _ _ tKey_42 (Or.inl (by decide))]
  rw [tLog_42, tFindSlot_ne .mu .masked 0 3 _ _ _ _ tKey_41 (Or.inl (by decide))]
  rw [tLog_41, tFindSlot_ne .mu .copy 0 6 _ _ _ _ tKey_40 (Or.inl (by decide))]
  rw [tLog_40, tFindSlot_ne .mu .masked 0 2 _ _ _ _ tKey_39 (Or.inl (by decide))]
  rw [tLog_39, tFindSlot_ne .mu .copy 0 6 _ _ _ _ tKey_38 (Or.inl (by decide))]
  rw [tLog_38, tFindSlot_ne .mu .masked 0 1 _ _ _ _ tKey_37 (Or.inl (by decide))]
  rw [tLog_37, tFindSlot_ne .mu .copy 0 6 _ _ _ _ tKey_36 (Or.inl (by decide))]
  rw [tLog_36, tFindSlot_ne .mu .masked 0 0 _ _ _ _ tKey_35 (Or.inl (by decide))]
  rw [tLog_35, tFindSlot_ne .mu .copy 0 6 _ _ _ _ tKey_34 (Or.inl (by decide))]
  rw [tLog_34, tFindSlot_ne .mu .eta 0 0 _ _ _ _ tKey_33 (Or.inl (by decide))]
  rw [tLog_33, tFindSlot_ne .mu .copy 0 6 _ _ _ _ tKey_32 (Or.inl (by decide))]
  rw [tLog_32, tFindSlot_eq .mu 0 _ _ _ _ tKey_31]
theorem tFindSlot_eta_0 :
    findSlot tr .eta 0 tLog = some ⟨⟨49, by decide⟩, (transDig ⟨48, by decide⟩), 0, tLog_33⟩ := by
  change findSlot tr .eta 0 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .eta .copy 0 6 _ _ _ _ tKey_85 (Or.inl (by decide))]
  rw [tLog_85, tFindSlot_ne .eta .finalRounds 0 5 _ _ _ _ tKey_84 (Or.inl (by decide))]
  rw [tLog_84, tFindSlot_ne .eta .copy 0 6 _ _ _ _ tKey_83 (Or.inl (by decide))]
  rw [tLog_83, tFindSlot_ne .eta .finalRounds 0 4 _ _ _ _ tKey_82 (Or.inl (by decide))]
  rw [tLog_82, tFindSlot_ne .eta .copy 0 6 _ _ _ _ tKey_81 (Or.inl (by decide))]
  rw [tLog_81, tFindSlot_ne .eta .finalRounds 0 3 _ _ _ _ tKey_80 (Or.inl (by decide))]
  rw [tLog_80, tFindSlot_ne .eta .copy 0 6 _ _ _ _ tKey_79 (Or.inl (by decide))]
  rw [tLog_79, tFindSlot_ne .eta .finalRounds 0 2 _ _ _ _ tKey_78 (Or.inl (by decide))]
  rw [tLog_78, tFindSlot_ne .eta .copy 0 6 _ _ _ _ tKey_77 (Or.inl (by decide))]
  rw [tLog_77, tFindSlot_ne .eta .finalRounds 0 1 _ _ _ _ tKey_76 (Or.inl (by decide))]
  rw [tLog_76, tFindSlot_ne .eta .copy 0 6 _ _ _ _ tKey_75 (Or.inl (by decide))]
  rw [tLog_75, tFindSlot_ne .eta .finalRounds 0 0 _ _ _ _ tKey_74 (Or.inl (by decide))]
  rw [tLog_74, tFindSlot_ne .eta .copy 0 6 _ _ _ _ tKey_73 (Or.inl (by decide))]
  rw [tLog_73, tFindSlot_ne .eta .finalBatch 0 0 _ _ _ _ tKey_72 (Or.inl (by decide))]
  rw [tLog_72, tFindSlot_ne .eta .copy 0 6 _ _ _ _ tKey_71 (Or.inl (by decide))]
  rw [tLog_71, tFindSlot_ne .eta .residual 0 0 _ _ _ _ tKey_70 (Or.inl (by decide))]
  rw [tLog_70, tFindSlot_ne .eta .copy 0 6 _ _ _ _ tKey_69 (Or.inl (by decide))]
  rw [tLog_69, tFindSlot_ne .eta .copy 0 6 _ _ _ _ tKey_68 (Or.inl (by decide))]
  rw [tLog_68, tFindSlot_ne .eta .copy 0 6 _ _ _ _ tKey_67 (Or.inl (by decide))]
  rw [tLog_67, tFindSlot_ne .eta .queries 0 0 _ _ _ _ tKey_66 (Or.inl (by decide))]
  rw [tLog_66, tFindSlot_ne .eta .copy 0 6 _ _ _ _ tKey_65 (Or.inl (by decide))]
  rw [tLog_65, tFindSlot_ne .eta .fold₁ 0 0 _ _ _ _ tKey_64 (Or.inl (by decide))]
  rw [tLog_64, tFindSlot_ne .eta .copy 0 6 _ _ _ _ tKey_63 (Or.inl (by decide))]
  rw [tLog_63, tFindSlot_ne .eta .fold₀ 0 0 _ _ _ _ tKey_62 (Or.inl (by decide))]
  rw [tLog_62, tFindSlot_ne .eta .copy 0 6 _ _ _ _ tKey_61 (Or.inl (by decide))]
  rw [tLog_61, tFindSlot_ne .eta .kappa 0 0 _ _ _ _ tKey_60 (Or.inl (by decide))]
  rw [tLog_60, tFindSlot_ne .eta .copy 0 6 _ _ _ _ tKey_59 (Or.inl (by decide))]
  rw [tLog_59, tFindSlot_ne .eta .affineBatch 0 0 _ _ _ _ tKey_58 (Or.inl (by decide))]
  rw [tLog_58, tFindSlot_ne .eta .copy 0 5 _ _ _ _ tKey_57 (Or.inl (by decide))]
  rw [tLog_57, tFindSlot_ne .eta .copy 0 6 _ _ _ _ tKey_56 (Or.inl (by decide))]
  rw [tLog_56, tFindSlot_ne .eta .ood 0 0 _ _ _ _ tKey_55 (Or.inl (by decide))]
  rw [tLog_55, tFindSlot_ne .eta .copy 0 6 _ _ _ _ tKey_54 (Or.inl (by decide))]
  rw [tLog_54, tFindSlot_ne .eta .masked 0 9 _ _ _ _ tKey_53 (Or.inl (by decide))]
  rw [tLog_53, tFindSlot_ne .eta .copy 0 6 _ _ _ _ tKey_52 (Or.inl (by decide))]
  rw [tLog_52, tFindSlot_ne .eta .masked 0 8 _ _ _ _ tKey_51 (Or.inl (by decide))]
  rw [tLog_51, tFindSlot_ne .eta .copy 0 6 _ _ _ _ tKey_50 (Or.inl (by decide))]
  rw [tLog_50, tFindSlot_ne .eta .masked 0 7 _ _ _ _ tKey_49 (Or.inl (by decide))]
  rw [tLog_49, tFindSlot_ne .eta .copy 0 6 _ _ _ _ tKey_48 (Or.inl (by decide))]
  rw [tLog_48, tFindSlot_ne .eta .masked 0 6 _ _ _ _ tKey_47 (Or.inl (by decide))]
  rw [tLog_47, tFindSlot_ne .eta .copy 0 6 _ _ _ _ tKey_46 (Or.inl (by decide))]
  rw [tLog_46, tFindSlot_ne .eta .masked 0 5 _ _ _ _ tKey_45 (Or.inl (by decide))]
  rw [tLog_45, tFindSlot_ne .eta .copy 0 6 _ _ _ _ tKey_44 (Or.inl (by decide))]
  rw [tLog_44, tFindSlot_ne .eta .masked 0 4 _ _ _ _ tKey_43 (Or.inl (by decide))]
  rw [tLog_43, tFindSlot_ne .eta .copy 0 6 _ _ _ _ tKey_42 (Or.inl (by decide))]
  rw [tLog_42, tFindSlot_ne .eta .masked 0 3 _ _ _ _ tKey_41 (Or.inl (by decide))]
  rw [tLog_41, tFindSlot_ne .eta .copy 0 6 _ _ _ _ tKey_40 (Or.inl (by decide))]
  rw [tLog_40, tFindSlot_ne .eta .masked 0 2 _ _ _ _ tKey_39 (Or.inl (by decide))]
  rw [tLog_39, tFindSlot_ne .eta .copy 0 6 _ _ _ _ tKey_38 (Or.inl (by decide))]
  rw [tLog_38, tFindSlot_ne .eta .masked 0 1 _ _ _ _ tKey_37 (Or.inl (by decide))]
  rw [tLog_37, tFindSlot_ne .eta .copy 0 6 _ _ _ _ tKey_36 (Or.inl (by decide))]
  rw [tLog_36, tFindSlot_ne .eta .masked 0 0 _ _ _ _ tKey_35 (Or.inl (by decide))]
  rw [tLog_35, tFindSlot_ne .eta .copy 0 6 _ _ _ _ tKey_34 (Or.inl (by decide))]
  rw [tLog_34, tFindSlot_eq .eta 0 _ _ _ _ tKey_33]
theorem tFindSlot_masked_0 :
    findSlot tr .masked 0 tLog = some ⟨⟨52, by decide⟩, (transDig ⟨51, by decide⟩), 0, tLog_35⟩ := by
  change findSlot tr .masked 0 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .masked .copy 0 6 _ _ _ _ tKey_85 (Or.inl (by decide))]
  rw [tLog_85, tFindSlot_ne .masked .finalRounds 0 5 _ _ _ _ tKey_84 (Or.inl (by decide))]
  rw [tLog_84, tFindSlot_ne .masked .copy 0 6 _ _ _ _ tKey_83 (Or.inl (by decide))]
  rw [tLog_83, tFindSlot_ne .masked .finalRounds 0 4 _ _ _ _ tKey_82 (Or.inl (by decide))]
  rw [tLog_82, tFindSlot_ne .masked .copy 0 6 _ _ _ _ tKey_81 (Or.inl (by decide))]
  rw [tLog_81, tFindSlot_ne .masked .finalRounds 0 3 _ _ _ _ tKey_80 (Or.inl (by decide))]
  rw [tLog_80, tFindSlot_ne .masked .copy 0 6 _ _ _ _ tKey_79 (Or.inl (by decide))]
  rw [tLog_79, tFindSlot_ne .masked .finalRounds 0 2 _ _ _ _ tKey_78 (Or.inl (by decide))]
  rw [tLog_78, tFindSlot_ne .masked .copy 0 6 _ _ _ _ tKey_77 (Or.inl (by decide))]
  rw [tLog_77, tFindSlot_ne .masked .finalRounds 0 1 _ _ _ _ tKey_76 (Or.inl (by decide))]
  rw [tLog_76, tFindSlot_ne .masked .copy 0 6 _ _ _ _ tKey_75 (Or.inl (by decide))]
  rw [tLog_75, tFindSlot_ne .masked .finalRounds 0 0 _ _ _ _ tKey_74 (Or.inl (by decide))]
  rw [tLog_74, tFindSlot_ne .masked .copy 0 6 _ _ _ _ tKey_73 (Or.inl (by decide))]
  rw [tLog_73, tFindSlot_ne .masked .finalBatch 0 0 _ _ _ _ tKey_72 (Or.inl (by decide))]
  rw [tLog_72, tFindSlot_ne .masked .copy 0 6 _ _ _ _ tKey_71 (Or.inl (by decide))]
  rw [tLog_71, tFindSlot_ne .masked .residual 0 0 _ _ _ _ tKey_70 (Or.inl (by decide))]
  rw [tLog_70, tFindSlot_ne .masked .copy 0 6 _ _ _ _ tKey_69 (Or.inl (by decide))]
  rw [tLog_69, tFindSlot_ne .masked .copy 0 6 _ _ _ _ tKey_68 (Or.inl (by decide))]
  rw [tLog_68, tFindSlot_ne .masked .copy 0 6 _ _ _ _ tKey_67 (Or.inl (by decide))]
  rw [tLog_67, tFindSlot_ne .masked .queries 0 0 _ _ _ _ tKey_66 (Or.inl (by decide))]
  rw [tLog_66, tFindSlot_ne .masked .copy 0 6 _ _ _ _ tKey_65 (Or.inl (by decide))]
  rw [tLog_65, tFindSlot_ne .masked .fold₁ 0 0 _ _ _ _ tKey_64 (Or.inl (by decide))]
  rw [tLog_64, tFindSlot_ne .masked .copy 0 6 _ _ _ _ tKey_63 (Or.inl (by decide))]
  rw [tLog_63, tFindSlot_ne .masked .fold₀ 0 0 _ _ _ _ tKey_62 (Or.inl (by decide))]
  rw [tLog_62, tFindSlot_ne .masked .copy 0 6 _ _ _ _ tKey_61 (Or.inl (by decide))]
  rw [tLog_61, tFindSlot_ne .masked .kappa 0 0 _ _ _ _ tKey_60 (Or.inl (by decide))]
  rw [tLog_60, tFindSlot_ne .masked .copy 0 6 _ _ _ _ tKey_59 (Or.inl (by decide))]
  rw [tLog_59, tFindSlot_ne .masked .affineBatch 0 0 _ _ _ _ tKey_58 (Or.inl (by decide))]
  rw [tLog_58, tFindSlot_ne .masked .copy 0 5 _ _ _ _ tKey_57 (Or.inl (by decide))]
  rw [tLog_57, tFindSlot_ne .masked .copy 0 6 _ _ _ _ tKey_56 (Or.inl (by decide))]
  rw [tLog_56, tFindSlot_ne .masked .ood 0 0 _ _ _ _ tKey_55 (Or.inl (by decide))]
  rw [tLog_55, tFindSlot_ne .masked .copy 0 6 _ _ _ _ tKey_54 (Or.inl (by decide))]
  rw [tLog_54, tFindSlot_ne .masked .masked 0 9 _ _ _ _ tKey_53 (Or.inr (by decide))]
  rw [tLog_53, tFindSlot_ne .masked .copy 0 6 _ _ _ _ tKey_52 (Or.inl (by decide))]
  rw [tLog_52, tFindSlot_ne .masked .masked 0 8 _ _ _ _ tKey_51 (Or.inr (by decide))]
  rw [tLog_51, tFindSlot_ne .masked .copy 0 6 _ _ _ _ tKey_50 (Or.inl (by decide))]
  rw [tLog_50, tFindSlot_ne .masked .masked 0 7 _ _ _ _ tKey_49 (Or.inr (by decide))]
  rw [tLog_49, tFindSlot_ne .masked .copy 0 6 _ _ _ _ tKey_48 (Or.inl (by decide))]
  rw [tLog_48, tFindSlot_ne .masked .masked 0 6 _ _ _ _ tKey_47 (Or.inr (by decide))]
  rw [tLog_47, tFindSlot_ne .masked .copy 0 6 _ _ _ _ tKey_46 (Or.inl (by decide))]
  rw [tLog_46, tFindSlot_ne .masked .masked 0 5 _ _ _ _ tKey_45 (Or.inr (by decide))]
  rw [tLog_45, tFindSlot_ne .masked .copy 0 6 _ _ _ _ tKey_44 (Or.inl (by decide))]
  rw [tLog_44, tFindSlot_ne .masked .masked 0 4 _ _ _ _ tKey_43 (Or.inr (by decide))]
  rw [tLog_43, tFindSlot_ne .masked .copy 0 6 _ _ _ _ tKey_42 (Or.inl (by decide))]
  rw [tLog_42, tFindSlot_ne .masked .masked 0 3 _ _ _ _ tKey_41 (Or.inr (by decide))]
  rw [tLog_41, tFindSlot_ne .masked .copy 0 6 _ _ _ _ tKey_40 (Or.inl (by decide))]
  rw [tLog_40, tFindSlot_ne .masked .masked 0 2 _ _ _ _ tKey_39 (Or.inr (by decide))]
  rw [tLog_39, tFindSlot_ne .masked .copy 0 6 _ _ _ _ tKey_38 (Or.inl (by decide))]
  rw [tLog_38, tFindSlot_ne .masked .masked 0 1 _ _ _ _ tKey_37 (Or.inr (by decide))]
  rw [tLog_37, tFindSlot_ne .masked .copy 0 6 _ _ _ _ tKey_36 (Or.inl (by decide))]
  rw [tLog_36, tFindSlot_eq .masked 0 _ _ _ _ tKey_35]
theorem tFindSlot_masked_1 :
    findSlot tr .masked 1 tLog = some ⟨⟨55, by decide⟩, (transDig ⟨54, by decide⟩), 0, tLog_37⟩ := by
  change findSlot tr .masked 1 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .masked .copy 1 6 _ _ _ _ tKey_85 (Or.inl (by decide))]
  rw [tLog_85, tFindSlot_ne .masked .finalRounds 1 5 _ _ _ _ tKey_84 (Or.inl (by decide))]
  rw [tLog_84, tFindSlot_ne .masked .copy 1 6 _ _ _ _ tKey_83 (Or.inl (by decide))]
  rw [tLog_83, tFindSlot_ne .masked .finalRounds 1 4 _ _ _ _ tKey_82 (Or.inl (by decide))]
  rw [tLog_82, tFindSlot_ne .masked .copy 1 6 _ _ _ _ tKey_81 (Or.inl (by decide))]
  rw [tLog_81, tFindSlot_ne .masked .finalRounds 1 3 _ _ _ _ tKey_80 (Or.inl (by decide))]
  rw [tLog_80, tFindSlot_ne .masked .copy 1 6 _ _ _ _ tKey_79 (Or.inl (by decide))]
  rw [tLog_79, tFindSlot_ne .masked .finalRounds 1 2 _ _ _ _ tKey_78 (Or.inl (by decide))]
  rw [tLog_78, tFindSlot_ne .masked .copy 1 6 _ _ _ _ tKey_77 (Or.inl (by decide))]
  rw [tLog_77, tFindSlot_ne .masked .finalRounds 1 1 _ _ _ _ tKey_76 (Or.inl (by decide))]
  rw [tLog_76, tFindSlot_ne .masked .copy 1 6 _ _ _ _ tKey_75 (Or.inl (by decide))]
  rw [tLog_75, tFindSlot_ne .masked .finalRounds 1 0 _ _ _ _ tKey_74 (Or.inl (by decide))]
  rw [tLog_74, tFindSlot_ne .masked .copy 1 6 _ _ _ _ tKey_73 (Or.inl (by decide))]
  rw [tLog_73, tFindSlot_ne .masked .finalBatch 1 0 _ _ _ _ tKey_72 (Or.inl (by decide))]
  rw [tLog_72, tFindSlot_ne .masked .copy 1 6 _ _ _ _ tKey_71 (Or.inl (by decide))]
  rw [tLog_71, tFindSlot_ne .masked .residual 1 0 _ _ _ _ tKey_70 (Or.inl (by decide))]
  rw [tLog_70, tFindSlot_ne .masked .copy 1 6 _ _ _ _ tKey_69 (Or.inl (by decide))]
  rw [tLog_69, tFindSlot_ne .masked .copy 1 6 _ _ _ _ tKey_68 (Or.inl (by decide))]
  rw [tLog_68, tFindSlot_ne .masked .copy 1 6 _ _ _ _ tKey_67 (Or.inl (by decide))]
  rw [tLog_67, tFindSlot_ne .masked .queries 1 0 _ _ _ _ tKey_66 (Or.inl (by decide))]
  rw [tLog_66, tFindSlot_ne .masked .copy 1 6 _ _ _ _ tKey_65 (Or.inl (by decide))]
  rw [tLog_65, tFindSlot_ne .masked .fold₁ 1 0 _ _ _ _ tKey_64 (Or.inl (by decide))]
  rw [tLog_64, tFindSlot_ne .masked .copy 1 6 _ _ _ _ tKey_63 (Or.inl (by decide))]
  rw [tLog_63, tFindSlot_ne .masked .fold₀ 1 0 _ _ _ _ tKey_62 (Or.inl (by decide))]
  rw [tLog_62, tFindSlot_ne .masked .copy 1 6 _ _ _ _ tKey_61 (Or.inl (by decide))]
  rw [tLog_61, tFindSlot_ne .masked .kappa 1 0 _ _ _ _ tKey_60 (Or.inl (by decide))]
  rw [tLog_60, tFindSlot_ne .masked .copy 1 6 _ _ _ _ tKey_59 (Or.inl (by decide))]
  rw [tLog_59, tFindSlot_ne .masked .affineBatch 1 0 _ _ _ _ tKey_58 (Or.inl (by decide))]
  rw [tLog_58, tFindSlot_ne .masked .copy 1 5 _ _ _ _ tKey_57 (Or.inl (by decide))]
  rw [tLog_57, tFindSlot_ne .masked .copy 1 6 _ _ _ _ tKey_56 (Or.inl (by decide))]
  rw [tLog_56, tFindSlot_ne .masked .ood 1 0 _ _ _ _ tKey_55 (Or.inl (by decide))]
  rw [tLog_55, tFindSlot_ne .masked .copy 1 6 _ _ _ _ tKey_54 (Or.inl (by decide))]
  rw [tLog_54, tFindSlot_ne .masked .masked 1 9 _ _ _ _ tKey_53 (Or.inr (by decide))]
  rw [tLog_53, tFindSlot_ne .masked .copy 1 6 _ _ _ _ tKey_52 (Or.inl (by decide))]
  rw [tLog_52, tFindSlot_ne .masked .masked 1 8 _ _ _ _ tKey_51 (Or.inr (by decide))]
  rw [tLog_51, tFindSlot_ne .masked .copy 1 6 _ _ _ _ tKey_50 (Or.inl (by decide))]
  rw [tLog_50, tFindSlot_ne .masked .masked 1 7 _ _ _ _ tKey_49 (Or.inr (by decide))]
  rw [tLog_49, tFindSlot_ne .masked .copy 1 6 _ _ _ _ tKey_48 (Or.inl (by decide))]
  rw [tLog_48, tFindSlot_ne .masked .masked 1 6 _ _ _ _ tKey_47 (Or.inr (by decide))]
  rw [tLog_47, tFindSlot_ne .masked .copy 1 6 _ _ _ _ tKey_46 (Or.inl (by decide))]
  rw [tLog_46, tFindSlot_ne .masked .masked 1 5 _ _ _ _ tKey_45 (Or.inr (by decide))]
  rw [tLog_45, tFindSlot_ne .masked .copy 1 6 _ _ _ _ tKey_44 (Or.inl (by decide))]
  rw [tLog_44, tFindSlot_ne .masked .masked 1 4 _ _ _ _ tKey_43 (Or.inr (by decide))]
  rw [tLog_43, tFindSlot_ne .masked .copy 1 6 _ _ _ _ tKey_42 (Or.inl (by decide))]
  rw [tLog_42, tFindSlot_ne .masked .masked 1 3 _ _ _ _ tKey_41 (Or.inr (by decide))]
  rw [tLog_41, tFindSlot_ne .masked .copy 1 6 _ _ _ _ tKey_40 (Or.inl (by decide))]
  rw [tLog_40, tFindSlot_ne .masked .masked 1 2 _ _ _ _ tKey_39 (Or.inr (by decide))]
  rw [tLog_39, tFindSlot_ne .masked .copy 1 6 _ _ _ _ tKey_38 (Or.inl (by decide))]
  rw [tLog_38, tFindSlot_eq .masked 1 _ _ _ _ tKey_37]
theorem tFindSlot_masked_2 :
    findSlot tr .masked 2 tLog = some ⟨⟨58, by decide⟩, (transDig ⟨57, by decide⟩), 0, tLog_39⟩ := by
  change findSlot tr .masked 2 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .masked .copy 2 6 _ _ _ _ tKey_85 (Or.inl (by decide))]
  rw [tLog_85, tFindSlot_ne .masked .finalRounds 2 5 _ _ _ _ tKey_84 (Or.inl (by decide))]
  rw [tLog_84, tFindSlot_ne .masked .copy 2 6 _ _ _ _ tKey_83 (Or.inl (by decide))]
  rw [tLog_83, tFindSlot_ne .masked .finalRounds 2 4 _ _ _ _ tKey_82 (Or.inl (by decide))]
  rw [tLog_82, tFindSlot_ne .masked .copy 2 6 _ _ _ _ tKey_81 (Or.inl (by decide))]
  rw [tLog_81, tFindSlot_ne .masked .finalRounds 2 3 _ _ _ _ tKey_80 (Or.inl (by decide))]
  rw [tLog_80, tFindSlot_ne .masked .copy 2 6 _ _ _ _ tKey_79 (Or.inl (by decide))]
  rw [tLog_79, tFindSlot_ne .masked .finalRounds 2 2 _ _ _ _ tKey_78 (Or.inl (by decide))]
  rw [tLog_78, tFindSlot_ne .masked .copy 2 6 _ _ _ _ tKey_77 (Or.inl (by decide))]
  rw [tLog_77, tFindSlot_ne .masked .finalRounds 2 1 _ _ _ _ tKey_76 (Or.inl (by decide))]
  rw [tLog_76, tFindSlot_ne .masked .copy 2 6 _ _ _ _ tKey_75 (Or.inl (by decide))]
  rw [tLog_75, tFindSlot_ne .masked .finalRounds 2 0 _ _ _ _ tKey_74 (Or.inl (by decide))]
  rw [tLog_74, tFindSlot_ne .masked .copy 2 6 _ _ _ _ tKey_73 (Or.inl (by decide))]
  rw [tLog_73, tFindSlot_ne .masked .finalBatch 2 0 _ _ _ _ tKey_72 (Or.inl (by decide))]
  rw [tLog_72, tFindSlot_ne .masked .copy 2 6 _ _ _ _ tKey_71 (Or.inl (by decide))]
  rw [tLog_71, tFindSlot_ne .masked .residual 2 0 _ _ _ _ tKey_70 (Or.inl (by decide))]
  rw [tLog_70, tFindSlot_ne .masked .copy 2 6 _ _ _ _ tKey_69 (Or.inl (by decide))]
  rw [tLog_69, tFindSlot_ne .masked .copy 2 6 _ _ _ _ tKey_68 (Or.inl (by decide))]
  rw [tLog_68, tFindSlot_ne .masked .copy 2 6 _ _ _ _ tKey_67 (Or.inl (by decide))]
  rw [tLog_67, tFindSlot_ne .masked .queries 2 0 _ _ _ _ tKey_66 (Or.inl (by decide))]
  rw [tLog_66, tFindSlot_ne .masked .copy 2 6 _ _ _ _ tKey_65 (Or.inl (by decide))]
  rw [tLog_65, tFindSlot_ne .masked .fold₁ 2 0 _ _ _ _ tKey_64 (Or.inl (by decide))]
  rw [tLog_64, tFindSlot_ne .masked .copy 2 6 _ _ _ _ tKey_63 (Or.inl (by decide))]
  rw [tLog_63, tFindSlot_ne .masked .fold₀ 2 0 _ _ _ _ tKey_62 (Or.inl (by decide))]
  rw [tLog_62, tFindSlot_ne .masked .copy 2 6 _ _ _ _ tKey_61 (Or.inl (by decide))]
  rw [tLog_61, tFindSlot_ne .masked .kappa 2 0 _ _ _ _ tKey_60 (Or.inl (by decide))]
  rw [tLog_60, tFindSlot_ne .masked .copy 2 6 _ _ _ _ tKey_59 (Or.inl (by decide))]
  rw [tLog_59, tFindSlot_ne .masked .affineBatch 2 0 _ _ _ _ tKey_58 (Or.inl (by decide))]
  rw [tLog_58, tFindSlot_ne .masked .copy 2 5 _ _ _ _ tKey_57 (Or.inl (by decide))]
  rw [tLog_57, tFindSlot_ne .masked .copy 2 6 _ _ _ _ tKey_56 (Or.inl (by decide))]
  rw [tLog_56, tFindSlot_ne .masked .ood 2 0 _ _ _ _ tKey_55 (Or.inl (by decide))]
  rw [tLog_55, tFindSlot_ne .masked .copy 2 6 _ _ _ _ tKey_54 (Or.inl (by decide))]
  rw [tLog_54, tFindSlot_ne .masked .masked 2 9 _ _ _ _ tKey_53 (Or.inr (by decide))]
  rw [tLog_53, tFindSlot_ne .masked .copy 2 6 _ _ _ _ tKey_52 (Or.inl (by decide))]
  rw [tLog_52, tFindSlot_ne .masked .masked 2 8 _ _ _ _ tKey_51 (Or.inr (by decide))]
  rw [tLog_51, tFindSlot_ne .masked .copy 2 6 _ _ _ _ tKey_50 (Or.inl (by decide))]
  rw [tLog_50, tFindSlot_ne .masked .masked 2 7 _ _ _ _ tKey_49 (Or.inr (by decide))]
  rw [tLog_49, tFindSlot_ne .masked .copy 2 6 _ _ _ _ tKey_48 (Or.inl (by decide))]
  rw [tLog_48, tFindSlot_ne .masked .masked 2 6 _ _ _ _ tKey_47 (Or.inr (by decide))]
  rw [tLog_47, tFindSlot_ne .masked .copy 2 6 _ _ _ _ tKey_46 (Or.inl (by decide))]
  rw [tLog_46, tFindSlot_ne .masked .masked 2 5 _ _ _ _ tKey_45 (Or.inr (by decide))]
  rw [tLog_45, tFindSlot_ne .masked .copy 2 6 _ _ _ _ tKey_44 (Or.inl (by decide))]
  rw [tLog_44, tFindSlot_ne .masked .masked 2 4 _ _ _ _ tKey_43 (Or.inr (by decide))]
  rw [tLog_43, tFindSlot_ne .masked .copy 2 6 _ _ _ _ tKey_42 (Or.inl (by decide))]
  rw [tLog_42, tFindSlot_ne .masked .masked 2 3 _ _ _ _ tKey_41 (Or.inr (by decide))]
  rw [tLog_41, tFindSlot_ne .masked .copy 2 6 _ _ _ _ tKey_40 (Or.inl (by decide))]
  rw [tLog_40, tFindSlot_eq .masked 2 _ _ _ _ tKey_39]
theorem tFindSlot_masked_3 :
    findSlot tr .masked 3 tLog = some ⟨⟨61, by decide⟩, (transDig ⟨60, by decide⟩), 0, tLog_41⟩ := by
  change findSlot tr .masked 3 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .masked .copy 3 6 _ _ _ _ tKey_85 (Or.inl (by decide))]
  rw [tLog_85, tFindSlot_ne .masked .finalRounds 3 5 _ _ _ _ tKey_84 (Or.inl (by decide))]
  rw [tLog_84, tFindSlot_ne .masked .copy 3 6 _ _ _ _ tKey_83 (Or.inl (by decide))]
  rw [tLog_83, tFindSlot_ne .masked .finalRounds 3 4 _ _ _ _ tKey_82 (Or.inl (by decide))]
  rw [tLog_82, tFindSlot_ne .masked .copy 3 6 _ _ _ _ tKey_81 (Or.inl (by decide))]
  rw [tLog_81, tFindSlot_ne .masked .finalRounds 3 3 _ _ _ _ tKey_80 (Or.inl (by decide))]
  rw [tLog_80, tFindSlot_ne .masked .copy 3 6 _ _ _ _ tKey_79 (Or.inl (by decide))]
  rw [tLog_79, tFindSlot_ne .masked .finalRounds 3 2 _ _ _ _ tKey_78 (Or.inl (by decide))]
  rw [tLog_78, tFindSlot_ne .masked .copy 3 6 _ _ _ _ tKey_77 (Or.inl (by decide))]
  rw [tLog_77, tFindSlot_ne .masked .finalRounds 3 1 _ _ _ _ tKey_76 (Or.inl (by decide))]
  rw [tLog_76, tFindSlot_ne .masked .copy 3 6 _ _ _ _ tKey_75 (Or.inl (by decide))]
  rw [tLog_75, tFindSlot_ne .masked .finalRounds 3 0 _ _ _ _ tKey_74 (Or.inl (by decide))]
  rw [tLog_74, tFindSlot_ne .masked .copy 3 6 _ _ _ _ tKey_73 (Or.inl (by decide))]
  rw [tLog_73, tFindSlot_ne .masked .finalBatch 3 0 _ _ _ _ tKey_72 (Or.inl (by decide))]
  rw [tLog_72, tFindSlot_ne .masked .copy 3 6 _ _ _ _ tKey_71 (Or.inl (by decide))]
  rw [tLog_71, tFindSlot_ne .masked .residual 3 0 _ _ _ _ tKey_70 (Or.inl (by decide))]
  rw [tLog_70, tFindSlot_ne .masked .copy 3 6 _ _ _ _ tKey_69 (Or.inl (by decide))]
  rw [tLog_69, tFindSlot_ne .masked .copy 3 6 _ _ _ _ tKey_68 (Or.inl (by decide))]
  rw [tLog_68, tFindSlot_ne .masked .copy 3 6 _ _ _ _ tKey_67 (Or.inl (by decide))]
  rw [tLog_67, tFindSlot_ne .masked .queries 3 0 _ _ _ _ tKey_66 (Or.inl (by decide))]
  rw [tLog_66, tFindSlot_ne .masked .copy 3 6 _ _ _ _ tKey_65 (Or.inl (by decide))]
  rw [tLog_65, tFindSlot_ne .masked .fold₁ 3 0 _ _ _ _ tKey_64 (Or.inl (by decide))]
  rw [tLog_64, tFindSlot_ne .masked .copy 3 6 _ _ _ _ tKey_63 (Or.inl (by decide))]
  rw [tLog_63, tFindSlot_ne .masked .fold₀ 3 0 _ _ _ _ tKey_62 (Or.inl (by decide))]
  rw [tLog_62, tFindSlot_ne .masked .copy 3 6 _ _ _ _ tKey_61 (Or.inl (by decide))]
  rw [tLog_61, tFindSlot_ne .masked .kappa 3 0 _ _ _ _ tKey_60 (Or.inl (by decide))]
  rw [tLog_60, tFindSlot_ne .masked .copy 3 6 _ _ _ _ tKey_59 (Or.inl (by decide))]
  rw [tLog_59, tFindSlot_ne .masked .affineBatch 3 0 _ _ _ _ tKey_58 (Or.inl (by decide))]
  rw [tLog_58, tFindSlot_ne .masked .copy 3 5 _ _ _ _ tKey_57 (Or.inl (by decide))]
  rw [tLog_57, tFindSlot_ne .masked .copy 3 6 _ _ _ _ tKey_56 (Or.inl (by decide))]
  rw [tLog_56, tFindSlot_ne .masked .ood 3 0 _ _ _ _ tKey_55 (Or.inl (by decide))]
  rw [tLog_55, tFindSlot_ne .masked .copy 3 6 _ _ _ _ tKey_54 (Or.inl (by decide))]
  rw [tLog_54, tFindSlot_ne .masked .masked 3 9 _ _ _ _ tKey_53 (Or.inr (by decide))]
  rw [tLog_53, tFindSlot_ne .masked .copy 3 6 _ _ _ _ tKey_52 (Or.inl (by decide))]
  rw [tLog_52, tFindSlot_ne .masked .masked 3 8 _ _ _ _ tKey_51 (Or.inr (by decide))]
  rw [tLog_51, tFindSlot_ne .masked .copy 3 6 _ _ _ _ tKey_50 (Or.inl (by decide))]
  rw [tLog_50, tFindSlot_ne .masked .masked 3 7 _ _ _ _ tKey_49 (Or.inr (by decide))]
  rw [tLog_49, tFindSlot_ne .masked .copy 3 6 _ _ _ _ tKey_48 (Or.inl (by decide))]
  rw [tLog_48, tFindSlot_ne .masked .masked 3 6 _ _ _ _ tKey_47 (Or.inr (by decide))]
  rw [tLog_47, tFindSlot_ne .masked .copy 3 6 _ _ _ _ tKey_46 (Or.inl (by decide))]
  rw [tLog_46, tFindSlot_ne .masked .masked 3 5 _ _ _ _ tKey_45 (Or.inr (by decide))]
  rw [tLog_45, tFindSlot_ne .masked .copy 3 6 _ _ _ _ tKey_44 (Or.inl (by decide))]
  rw [tLog_44, tFindSlot_ne .masked .masked 3 4 _ _ _ _ tKey_43 (Or.inr (by decide))]
  rw [tLog_43, tFindSlot_ne .masked .copy 3 6 _ _ _ _ tKey_42 (Or.inl (by decide))]
  rw [tLog_42, tFindSlot_eq .masked 3 _ _ _ _ tKey_41]
theorem tFindSlot_masked_4 :
    findSlot tr .masked 4 tLog = some ⟨⟨64, by decide⟩, (transDig ⟨63, by decide⟩), 0, tLog_43⟩ := by
  change findSlot tr .masked 4 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .masked .copy 4 6 _ _ _ _ tKey_85 (Or.inl (by decide))]
  rw [tLog_85, tFindSlot_ne .masked .finalRounds 4 5 _ _ _ _ tKey_84 (Or.inl (by decide))]
  rw [tLog_84, tFindSlot_ne .masked .copy 4 6 _ _ _ _ tKey_83 (Or.inl (by decide))]
  rw [tLog_83, tFindSlot_ne .masked .finalRounds 4 4 _ _ _ _ tKey_82 (Or.inl (by decide))]
  rw [tLog_82, tFindSlot_ne .masked .copy 4 6 _ _ _ _ tKey_81 (Or.inl (by decide))]
  rw [tLog_81, tFindSlot_ne .masked .finalRounds 4 3 _ _ _ _ tKey_80 (Or.inl (by decide))]
  rw [tLog_80, tFindSlot_ne .masked .copy 4 6 _ _ _ _ tKey_79 (Or.inl (by decide))]
  rw [tLog_79, tFindSlot_ne .masked .finalRounds 4 2 _ _ _ _ tKey_78 (Or.inl (by decide))]
  rw [tLog_78, tFindSlot_ne .masked .copy 4 6 _ _ _ _ tKey_77 (Or.inl (by decide))]
  rw [tLog_77, tFindSlot_ne .masked .finalRounds 4 1 _ _ _ _ tKey_76 (Or.inl (by decide))]
  rw [tLog_76, tFindSlot_ne .masked .copy 4 6 _ _ _ _ tKey_75 (Or.inl (by decide))]
  rw [tLog_75, tFindSlot_ne .masked .finalRounds 4 0 _ _ _ _ tKey_74 (Or.inl (by decide))]
  rw [tLog_74, tFindSlot_ne .masked .copy 4 6 _ _ _ _ tKey_73 (Or.inl (by decide))]
  rw [tLog_73, tFindSlot_ne .masked .finalBatch 4 0 _ _ _ _ tKey_72 (Or.inl (by decide))]
  rw [tLog_72, tFindSlot_ne .masked .copy 4 6 _ _ _ _ tKey_71 (Or.inl (by decide))]
  rw [tLog_71, tFindSlot_ne .masked .residual 4 0 _ _ _ _ tKey_70 (Or.inl (by decide))]
  rw [tLog_70, tFindSlot_ne .masked .copy 4 6 _ _ _ _ tKey_69 (Or.inl (by decide))]
  rw [tLog_69, tFindSlot_ne .masked .copy 4 6 _ _ _ _ tKey_68 (Or.inl (by decide))]
  rw [tLog_68, tFindSlot_ne .masked .copy 4 6 _ _ _ _ tKey_67 (Or.inl (by decide))]
  rw [tLog_67, tFindSlot_ne .masked .queries 4 0 _ _ _ _ tKey_66 (Or.inl (by decide))]
  rw [tLog_66, tFindSlot_ne .masked .copy 4 6 _ _ _ _ tKey_65 (Or.inl (by decide))]
  rw [tLog_65, tFindSlot_ne .masked .fold₁ 4 0 _ _ _ _ tKey_64 (Or.inl (by decide))]
  rw [tLog_64, tFindSlot_ne .masked .copy 4 6 _ _ _ _ tKey_63 (Or.inl (by decide))]
  rw [tLog_63, tFindSlot_ne .masked .fold₀ 4 0 _ _ _ _ tKey_62 (Or.inl (by decide))]
  rw [tLog_62, tFindSlot_ne .masked .copy 4 6 _ _ _ _ tKey_61 (Or.inl (by decide))]
  rw [tLog_61, tFindSlot_ne .masked .kappa 4 0 _ _ _ _ tKey_60 (Or.inl (by decide))]
  rw [tLog_60, tFindSlot_ne .masked .copy 4 6 _ _ _ _ tKey_59 (Or.inl (by decide))]
  rw [tLog_59, tFindSlot_ne .masked .affineBatch 4 0 _ _ _ _ tKey_58 (Or.inl (by decide))]
  rw [tLog_58, tFindSlot_ne .masked .copy 4 5 _ _ _ _ tKey_57 (Or.inl (by decide))]
  rw [tLog_57, tFindSlot_ne .masked .copy 4 6 _ _ _ _ tKey_56 (Or.inl (by decide))]
  rw [tLog_56, tFindSlot_ne .masked .ood 4 0 _ _ _ _ tKey_55 (Or.inl (by decide))]
  rw [tLog_55, tFindSlot_ne .masked .copy 4 6 _ _ _ _ tKey_54 (Or.inl (by decide))]
  rw [tLog_54, tFindSlot_ne .masked .masked 4 9 _ _ _ _ tKey_53 (Or.inr (by decide))]
  rw [tLog_53, tFindSlot_ne .masked .copy 4 6 _ _ _ _ tKey_52 (Or.inl (by decide))]
  rw [tLog_52, tFindSlot_ne .masked .masked 4 8 _ _ _ _ tKey_51 (Or.inr (by decide))]
  rw [tLog_51, tFindSlot_ne .masked .copy 4 6 _ _ _ _ tKey_50 (Or.inl (by decide))]
  rw [tLog_50, tFindSlot_ne .masked .masked 4 7 _ _ _ _ tKey_49 (Or.inr (by decide))]
  rw [tLog_49, tFindSlot_ne .masked .copy 4 6 _ _ _ _ tKey_48 (Or.inl (by decide))]
  rw [tLog_48, tFindSlot_ne .masked .masked 4 6 _ _ _ _ tKey_47 (Or.inr (by decide))]
  rw [tLog_47, tFindSlot_ne .masked .copy 4 6 _ _ _ _ tKey_46 (Or.inl (by decide))]
  rw [tLog_46, tFindSlot_ne .masked .masked 4 5 _ _ _ _ tKey_45 (Or.inr (by decide))]
  rw [tLog_45, tFindSlot_ne .masked .copy 4 6 _ _ _ _ tKey_44 (Or.inl (by decide))]
  rw [tLog_44, tFindSlot_eq .masked 4 _ _ _ _ tKey_43]
theorem tFindSlot_masked_5 :
    findSlot tr .masked 5 tLog = some ⟨⟨67, by decide⟩, (transDig ⟨66, by decide⟩), 0, tLog_45⟩ := by
  change findSlot tr .masked 5 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .masked .copy 5 6 _ _ _ _ tKey_85 (Or.inl (by decide))]
  rw [tLog_85, tFindSlot_ne .masked .finalRounds 5 5 _ _ _ _ tKey_84 (Or.inl (by decide))]
  rw [tLog_84, tFindSlot_ne .masked .copy 5 6 _ _ _ _ tKey_83 (Or.inl (by decide))]
  rw [tLog_83, tFindSlot_ne .masked .finalRounds 5 4 _ _ _ _ tKey_82 (Or.inl (by decide))]
  rw [tLog_82, tFindSlot_ne .masked .copy 5 6 _ _ _ _ tKey_81 (Or.inl (by decide))]
  rw [tLog_81, tFindSlot_ne .masked .finalRounds 5 3 _ _ _ _ tKey_80 (Or.inl (by decide))]
  rw [tLog_80, tFindSlot_ne .masked .copy 5 6 _ _ _ _ tKey_79 (Or.inl (by decide))]
  rw [tLog_79, tFindSlot_ne .masked .finalRounds 5 2 _ _ _ _ tKey_78 (Or.inl (by decide))]
  rw [tLog_78, tFindSlot_ne .masked .copy 5 6 _ _ _ _ tKey_77 (Or.inl (by decide))]
  rw [tLog_77, tFindSlot_ne .masked .finalRounds 5 1 _ _ _ _ tKey_76 (Or.inl (by decide))]
  rw [tLog_76, tFindSlot_ne .masked .copy 5 6 _ _ _ _ tKey_75 (Or.inl (by decide))]
  rw [tLog_75, tFindSlot_ne .masked .finalRounds 5 0 _ _ _ _ tKey_74 (Or.inl (by decide))]
  rw [tLog_74, tFindSlot_ne .masked .copy 5 6 _ _ _ _ tKey_73 (Or.inl (by decide))]
  rw [tLog_73, tFindSlot_ne .masked .finalBatch 5 0 _ _ _ _ tKey_72 (Or.inl (by decide))]
  rw [tLog_72, tFindSlot_ne .masked .copy 5 6 _ _ _ _ tKey_71 (Or.inl (by decide))]
  rw [tLog_71, tFindSlot_ne .masked .residual 5 0 _ _ _ _ tKey_70 (Or.inl (by decide))]
  rw [tLog_70, tFindSlot_ne .masked .copy 5 6 _ _ _ _ tKey_69 (Or.inl (by decide))]
  rw [tLog_69, tFindSlot_ne .masked .copy 5 6 _ _ _ _ tKey_68 (Or.inl (by decide))]
  rw [tLog_68, tFindSlot_ne .masked .copy 5 6 _ _ _ _ tKey_67 (Or.inl (by decide))]
  rw [tLog_67, tFindSlot_ne .masked .queries 5 0 _ _ _ _ tKey_66 (Or.inl (by decide))]
  rw [tLog_66, tFindSlot_ne .masked .copy 5 6 _ _ _ _ tKey_65 (Or.inl (by decide))]
  rw [tLog_65, tFindSlot_ne .masked .fold₁ 5 0 _ _ _ _ tKey_64 (Or.inl (by decide))]
  rw [tLog_64, tFindSlot_ne .masked .copy 5 6 _ _ _ _ tKey_63 (Or.inl (by decide))]
  rw [tLog_63, tFindSlot_ne .masked .fold₀ 5 0 _ _ _ _ tKey_62 (Or.inl (by decide))]
  rw [tLog_62, tFindSlot_ne .masked .copy 5 6 _ _ _ _ tKey_61 (Or.inl (by decide))]
  rw [tLog_61, tFindSlot_ne .masked .kappa 5 0 _ _ _ _ tKey_60 (Or.inl (by decide))]
  rw [tLog_60, tFindSlot_ne .masked .copy 5 6 _ _ _ _ tKey_59 (Or.inl (by decide))]
  rw [tLog_59, tFindSlot_ne .masked .affineBatch 5 0 _ _ _ _ tKey_58 (Or.inl (by decide))]
  rw [tLog_58, tFindSlot_ne .masked .copy 5 5 _ _ _ _ tKey_57 (Or.inl (by decide))]
  rw [tLog_57, tFindSlot_ne .masked .copy 5 6 _ _ _ _ tKey_56 (Or.inl (by decide))]
  rw [tLog_56, tFindSlot_ne .masked .ood 5 0 _ _ _ _ tKey_55 (Or.inl (by decide))]
  rw [tLog_55, tFindSlot_ne .masked .copy 5 6 _ _ _ _ tKey_54 (Or.inl (by decide))]
  rw [tLog_54, tFindSlot_ne .masked .masked 5 9 _ _ _ _ tKey_53 (Or.inr (by decide))]
  rw [tLog_53, tFindSlot_ne .masked .copy 5 6 _ _ _ _ tKey_52 (Or.inl (by decide))]
  rw [tLog_52, tFindSlot_ne .masked .masked 5 8 _ _ _ _ tKey_51 (Or.inr (by decide))]
  rw [tLog_51, tFindSlot_ne .masked .copy 5 6 _ _ _ _ tKey_50 (Or.inl (by decide))]
  rw [tLog_50, tFindSlot_ne .masked .masked 5 7 _ _ _ _ tKey_49 (Or.inr (by decide))]
  rw [tLog_49, tFindSlot_ne .masked .copy 5 6 _ _ _ _ tKey_48 (Or.inl (by decide))]
  rw [tLog_48, tFindSlot_ne .masked .masked 5 6 _ _ _ _ tKey_47 (Or.inr (by decide))]
  rw [tLog_47, tFindSlot_ne .masked .copy 5 6 _ _ _ _ tKey_46 (Or.inl (by decide))]
  rw [tLog_46, tFindSlot_eq .masked 5 _ _ _ _ tKey_45]
theorem tFindSlot_masked_6 :
    findSlot tr .masked 6 tLog = some ⟨⟨70, by decide⟩, (transDig ⟨69, by decide⟩), 0, tLog_47⟩ := by
  change findSlot tr .masked 6 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .masked .copy 6 6 _ _ _ _ tKey_85 (Or.inl (by decide))]
  rw [tLog_85, tFindSlot_ne .masked .finalRounds 6 5 _ _ _ _ tKey_84 (Or.inl (by decide))]
  rw [tLog_84, tFindSlot_ne .masked .copy 6 6 _ _ _ _ tKey_83 (Or.inl (by decide))]
  rw [tLog_83, tFindSlot_ne .masked .finalRounds 6 4 _ _ _ _ tKey_82 (Or.inl (by decide))]
  rw [tLog_82, tFindSlot_ne .masked .copy 6 6 _ _ _ _ tKey_81 (Or.inl (by decide))]
  rw [tLog_81, tFindSlot_ne .masked .finalRounds 6 3 _ _ _ _ tKey_80 (Or.inl (by decide))]
  rw [tLog_80, tFindSlot_ne .masked .copy 6 6 _ _ _ _ tKey_79 (Or.inl (by decide))]
  rw [tLog_79, tFindSlot_ne .masked .finalRounds 6 2 _ _ _ _ tKey_78 (Or.inl (by decide))]
  rw [tLog_78, tFindSlot_ne .masked .copy 6 6 _ _ _ _ tKey_77 (Or.inl (by decide))]
  rw [tLog_77, tFindSlot_ne .masked .finalRounds 6 1 _ _ _ _ tKey_76 (Or.inl (by decide))]
  rw [tLog_76, tFindSlot_ne .masked .copy 6 6 _ _ _ _ tKey_75 (Or.inl (by decide))]
  rw [tLog_75, tFindSlot_ne .masked .finalRounds 6 0 _ _ _ _ tKey_74 (Or.inl (by decide))]
  rw [tLog_74, tFindSlot_ne .masked .copy 6 6 _ _ _ _ tKey_73 (Or.inl (by decide))]
  rw [tLog_73, tFindSlot_ne .masked .finalBatch 6 0 _ _ _ _ tKey_72 (Or.inl (by decide))]
  rw [tLog_72, tFindSlot_ne .masked .copy 6 6 _ _ _ _ tKey_71 (Or.inl (by decide))]
  rw [tLog_71, tFindSlot_ne .masked .residual 6 0 _ _ _ _ tKey_70 (Or.inl (by decide))]
  rw [tLog_70, tFindSlot_ne .masked .copy 6 6 _ _ _ _ tKey_69 (Or.inl (by decide))]
  rw [tLog_69, tFindSlot_ne .masked .copy 6 6 _ _ _ _ tKey_68 (Or.inl (by decide))]
  rw [tLog_68, tFindSlot_ne .masked .copy 6 6 _ _ _ _ tKey_67 (Or.inl (by decide))]
  rw [tLog_67, tFindSlot_ne .masked .queries 6 0 _ _ _ _ tKey_66 (Or.inl (by decide))]
  rw [tLog_66, tFindSlot_ne .masked .copy 6 6 _ _ _ _ tKey_65 (Or.inl (by decide))]
  rw [tLog_65, tFindSlot_ne .masked .fold₁ 6 0 _ _ _ _ tKey_64 (Or.inl (by decide))]
  rw [tLog_64, tFindSlot_ne .masked .copy 6 6 _ _ _ _ tKey_63 (Or.inl (by decide))]
  rw [tLog_63, tFindSlot_ne .masked .fold₀ 6 0 _ _ _ _ tKey_62 (Or.inl (by decide))]
  rw [tLog_62, tFindSlot_ne .masked .copy 6 6 _ _ _ _ tKey_61 (Or.inl (by decide))]
  rw [tLog_61, tFindSlot_ne .masked .kappa 6 0 _ _ _ _ tKey_60 (Or.inl (by decide))]
  rw [tLog_60, tFindSlot_ne .masked .copy 6 6 _ _ _ _ tKey_59 (Or.inl (by decide))]
  rw [tLog_59, tFindSlot_ne .masked .affineBatch 6 0 _ _ _ _ tKey_58 (Or.inl (by decide))]
  rw [tLog_58, tFindSlot_ne .masked .copy 6 5 _ _ _ _ tKey_57 (Or.inl (by decide))]
  rw [tLog_57, tFindSlot_ne .masked .copy 6 6 _ _ _ _ tKey_56 (Or.inl (by decide))]
  rw [tLog_56, tFindSlot_ne .masked .ood 6 0 _ _ _ _ tKey_55 (Or.inl (by decide))]
  rw [tLog_55, tFindSlot_ne .masked .copy 6 6 _ _ _ _ tKey_54 (Or.inl (by decide))]
  rw [tLog_54, tFindSlot_ne .masked .masked 6 9 _ _ _ _ tKey_53 (Or.inr (by decide))]
  rw [tLog_53, tFindSlot_ne .masked .copy 6 6 _ _ _ _ tKey_52 (Or.inl (by decide))]
  rw [tLog_52, tFindSlot_ne .masked .masked 6 8 _ _ _ _ tKey_51 (Or.inr (by decide))]
  rw [tLog_51, tFindSlot_ne .masked .copy 6 6 _ _ _ _ tKey_50 (Or.inl (by decide))]
  rw [tLog_50, tFindSlot_ne .masked .masked 6 7 _ _ _ _ tKey_49 (Or.inr (by decide))]
  rw [tLog_49, tFindSlot_ne .masked .copy 6 6 _ _ _ _ tKey_48 (Or.inl (by decide))]
  rw [tLog_48, tFindSlot_eq .masked 6 _ _ _ _ tKey_47]
theorem tFindSlot_masked_7 :
    findSlot tr .masked 7 tLog = some ⟨⟨73, by decide⟩, (transDig ⟨72, by decide⟩), 0, tLog_49⟩ := by
  change findSlot tr .masked 7 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .masked .copy 7 6 _ _ _ _ tKey_85 (Or.inl (by decide))]
  rw [tLog_85, tFindSlot_ne .masked .finalRounds 7 5 _ _ _ _ tKey_84 (Or.inl (by decide))]
  rw [tLog_84, tFindSlot_ne .masked .copy 7 6 _ _ _ _ tKey_83 (Or.inl (by decide))]
  rw [tLog_83, tFindSlot_ne .masked .finalRounds 7 4 _ _ _ _ tKey_82 (Or.inl (by decide))]
  rw [tLog_82, tFindSlot_ne .masked .copy 7 6 _ _ _ _ tKey_81 (Or.inl (by decide))]
  rw [tLog_81, tFindSlot_ne .masked .finalRounds 7 3 _ _ _ _ tKey_80 (Or.inl (by decide))]
  rw [tLog_80, tFindSlot_ne .masked .copy 7 6 _ _ _ _ tKey_79 (Or.inl (by decide))]
  rw [tLog_79, tFindSlot_ne .masked .finalRounds 7 2 _ _ _ _ tKey_78 (Or.inl (by decide))]
  rw [tLog_78, tFindSlot_ne .masked .copy 7 6 _ _ _ _ tKey_77 (Or.inl (by decide))]
  rw [tLog_77, tFindSlot_ne .masked .finalRounds 7 1 _ _ _ _ tKey_76 (Or.inl (by decide))]
  rw [tLog_76, tFindSlot_ne .masked .copy 7 6 _ _ _ _ tKey_75 (Or.inl (by decide))]
  rw [tLog_75, tFindSlot_ne .masked .finalRounds 7 0 _ _ _ _ tKey_74 (Or.inl (by decide))]
  rw [tLog_74, tFindSlot_ne .masked .copy 7 6 _ _ _ _ tKey_73 (Or.inl (by decide))]
  rw [tLog_73, tFindSlot_ne .masked .finalBatch 7 0 _ _ _ _ tKey_72 (Or.inl (by decide))]
  rw [tLog_72, tFindSlot_ne .masked .copy 7 6 _ _ _ _ tKey_71 (Or.inl (by decide))]
  rw [tLog_71, tFindSlot_ne .masked .residual 7 0 _ _ _ _ tKey_70 (Or.inl (by decide))]
  rw [tLog_70, tFindSlot_ne .masked .copy 7 6 _ _ _ _ tKey_69 (Or.inl (by decide))]
  rw [tLog_69, tFindSlot_ne .masked .copy 7 6 _ _ _ _ tKey_68 (Or.inl (by decide))]
  rw [tLog_68, tFindSlot_ne .masked .copy 7 6 _ _ _ _ tKey_67 (Or.inl (by decide))]
  rw [tLog_67, tFindSlot_ne .masked .queries 7 0 _ _ _ _ tKey_66 (Or.inl (by decide))]
  rw [tLog_66, tFindSlot_ne .masked .copy 7 6 _ _ _ _ tKey_65 (Or.inl (by decide))]
  rw [tLog_65, tFindSlot_ne .masked .fold₁ 7 0 _ _ _ _ tKey_64 (Or.inl (by decide))]
  rw [tLog_64, tFindSlot_ne .masked .copy 7 6 _ _ _ _ tKey_63 (Or.inl (by decide))]
  rw [tLog_63, tFindSlot_ne .masked .fold₀ 7 0 _ _ _ _ tKey_62 (Or.inl (by decide))]
  rw [tLog_62, tFindSlot_ne .masked .copy 7 6 _ _ _ _ tKey_61 (Or.inl (by decide))]
  rw [tLog_61, tFindSlot_ne .masked .kappa 7 0 _ _ _ _ tKey_60 (Or.inl (by decide))]
  rw [tLog_60, tFindSlot_ne .masked .copy 7 6 _ _ _ _ tKey_59 (Or.inl (by decide))]
  rw [tLog_59, tFindSlot_ne .masked .affineBatch 7 0 _ _ _ _ tKey_58 (Or.inl (by decide))]
  rw [tLog_58, tFindSlot_ne .masked .copy 7 5 _ _ _ _ tKey_57 (Or.inl (by decide))]
  rw [tLog_57, tFindSlot_ne .masked .copy 7 6 _ _ _ _ tKey_56 (Or.inl (by decide))]
  rw [tLog_56, tFindSlot_ne .masked .ood 7 0 _ _ _ _ tKey_55 (Or.inl (by decide))]
  rw [tLog_55, tFindSlot_ne .masked .copy 7 6 _ _ _ _ tKey_54 (Or.inl (by decide))]
  rw [tLog_54, tFindSlot_ne .masked .masked 7 9 _ _ _ _ tKey_53 (Or.inr (by decide))]
  rw [tLog_53, tFindSlot_ne .masked .copy 7 6 _ _ _ _ tKey_52 (Or.inl (by decide))]
  rw [tLog_52, tFindSlot_ne .masked .masked 7 8 _ _ _ _ tKey_51 (Or.inr (by decide))]
  rw [tLog_51, tFindSlot_ne .masked .copy 7 6 _ _ _ _ tKey_50 (Or.inl (by decide))]
  rw [tLog_50, tFindSlot_eq .masked 7 _ _ _ _ tKey_49]
theorem tFindSlot_masked_8 :
    findSlot tr .masked 8 tLog = some ⟨⟨76, by decide⟩, (transDig ⟨75, by decide⟩), 0, tLog_51⟩ := by
  change findSlot tr .masked 8 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .masked .copy 8 6 _ _ _ _ tKey_85 (Or.inl (by decide))]
  rw [tLog_85, tFindSlot_ne .masked .finalRounds 8 5 _ _ _ _ tKey_84 (Or.inl (by decide))]
  rw [tLog_84, tFindSlot_ne .masked .copy 8 6 _ _ _ _ tKey_83 (Or.inl (by decide))]
  rw [tLog_83, tFindSlot_ne .masked .finalRounds 8 4 _ _ _ _ tKey_82 (Or.inl (by decide))]
  rw [tLog_82, tFindSlot_ne .masked .copy 8 6 _ _ _ _ tKey_81 (Or.inl (by decide))]
  rw [tLog_81, tFindSlot_ne .masked .finalRounds 8 3 _ _ _ _ tKey_80 (Or.inl (by decide))]
  rw [tLog_80, tFindSlot_ne .masked .copy 8 6 _ _ _ _ tKey_79 (Or.inl (by decide))]
  rw [tLog_79, tFindSlot_ne .masked .finalRounds 8 2 _ _ _ _ tKey_78 (Or.inl (by decide))]
  rw [tLog_78, tFindSlot_ne .masked .copy 8 6 _ _ _ _ tKey_77 (Or.inl (by decide))]
  rw [tLog_77, tFindSlot_ne .masked .finalRounds 8 1 _ _ _ _ tKey_76 (Or.inl (by decide))]
  rw [tLog_76, tFindSlot_ne .masked .copy 8 6 _ _ _ _ tKey_75 (Or.inl (by decide))]
  rw [tLog_75, tFindSlot_ne .masked .finalRounds 8 0 _ _ _ _ tKey_74 (Or.inl (by decide))]
  rw [tLog_74, tFindSlot_ne .masked .copy 8 6 _ _ _ _ tKey_73 (Or.inl (by decide))]
  rw [tLog_73, tFindSlot_ne .masked .finalBatch 8 0 _ _ _ _ tKey_72 (Or.inl (by decide))]
  rw [tLog_72, tFindSlot_ne .masked .copy 8 6 _ _ _ _ tKey_71 (Or.inl (by decide))]
  rw [tLog_71, tFindSlot_ne .masked .residual 8 0 _ _ _ _ tKey_70 (Or.inl (by decide))]
  rw [tLog_70, tFindSlot_ne .masked .copy 8 6 _ _ _ _ tKey_69 (Or.inl (by decide))]
  rw [tLog_69, tFindSlot_ne .masked .copy 8 6 _ _ _ _ tKey_68 (Or.inl (by decide))]
  rw [tLog_68, tFindSlot_ne .masked .copy 8 6 _ _ _ _ tKey_67 (Or.inl (by decide))]
  rw [tLog_67, tFindSlot_ne .masked .queries 8 0 _ _ _ _ tKey_66 (Or.inl (by decide))]
  rw [tLog_66, tFindSlot_ne .masked .copy 8 6 _ _ _ _ tKey_65 (Or.inl (by decide))]
  rw [tLog_65, tFindSlot_ne .masked .fold₁ 8 0 _ _ _ _ tKey_64 (Or.inl (by decide))]
  rw [tLog_64, tFindSlot_ne .masked .copy 8 6 _ _ _ _ tKey_63 (Or.inl (by decide))]
  rw [tLog_63, tFindSlot_ne .masked .fold₀ 8 0 _ _ _ _ tKey_62 (Or.inl (by decide))]
  rw [tLog_62, tFindSlot_ne .masked .copy 8 6 _ _ _ _ tKey_61 (Or.inl (by decide))]
  rw [tLog_61, tFindSlot_ne .masked .kappa 8 0 _ _ _ _ tKey_60 (Or.inl (by decide))]
  rw [tLog_60, tFindSlot_ne .masked .copy 8 6 _ _ _ _ tKey_59 (Or.inl (by decide))]
  rw [tLog_59, tFindSlot_ne .masked .affineBatch 8 0 _ _ _ _ tKey_58 (Or.inl (by decide))]
  rw [tLog_58, tFindSlot_ne .masked .copy 8 5 _ _ _ _ tKey_57 (Or.inl (by decide))]
  rw [tLog_57, tFindSlot_ne .masked .copy 8 6 _ _ _ _ tKey_56 (Or.inl (by decide))]
  rw [tLog_56, tFindSlot_ne .masked .ood 8 0 _ _ _ _ tKey_55 (Or.inl (by decide))]
  rw [tLog_55, tFindSlot_ne .masked .copy 8 6 _ _ _ _ tKey_54 (Or.inl (by decide))]
  rw [tLog_54, tFindSlot_ne .masked .masked 8 9 _ _ _ _ tKey_53 (Or.inr (by decide))]
  rw [tLog_53, tFindSlot_ne .masked .copy 8 6 _ _ _ _ tKey_52 (Or.inl (by decide))]
  rw [tLog_52, tFindSlot_eq .masked 8 _ _ _ _ tKey_51]
theorem tFindSlot_masked_9 :
    findSlot tr .masked 9 tLog = some ⟨⟨79, by decide⟩, (transDig ⟨78, by decide⟩), 0, tLog_53⟩ := by
  change findSlot tr .masked 9 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .masked .copy 9 6 _ _ _ _ tKey_85 (Or.inl (by decide))]
  rw [tLog_85, tFindSlot_ne .masked .finalRounds 9 5 _ _ _ _ tKey_84 (Or.inl (by decide))]
  rw [tLog_84, tFindSlot_ne .masked .copy 9 6 _ _ _ _ tKey_83 (Or.inl (by decide))]
  rw [tLog_83, tFindSlot_ne .masked .finalRounds 9 4 _ _ _ _ tKey_82 (Or.inl (by decide))]
  rw [tLog_82, tFindSlot_ne .masked .copy 9 6 _ _ _ _ tKey_81 (Or.inl (by decide))]
  rw [tLog_81, tFindSlot_ne .masked .finalRounds 9 3 _ _ _ _ tKey_80 (Or.inl (by decide))]
  rw [tLog_80, tFindSlot_ne .masked .copy 9 6 _ _ _ _ tKey_79 (Or.inl (by decide))]
  rw [tLog_79, tFindSlot_ne .masked .finalRounds 9 2 _ _ _ _ tKey_78 (Or.inl (by decide))]
  rw [tLog_78, tFindSlot_ne .masked .copy 9 6 _ _ _ _ tKey_77 (Or.inl (by decide))]
  rw [tLog_77, tFindSlot_ne .masked .finalRounds 9 1 _ _ _ _ tKey_76 (Or.inl (by decide))]
  rw [tLog_76, tFindSlot_ne .masked .copy 9 6 _ _ _ _ tKey_75 (Or.inl (by decide))]
  rw [tLog_75, tFindSlot_ne .masked .finalRounds 9 0 _ _ _ _ tKey_74 (Or.inl (by decide))]
  rw [tLog_74, tFindSlot_ne .masked .copy 9 6 _ _ _ _ tKey_73 (Or.inl (by decide))]
  rw [tLog_73, tFindSlot_ne .masked .finalBatch 9 0 _ _ _ _ tKey_72 (Or.inl (by decide))]
  rw [tLog_72, tFindSlot_ne .masked .copy 9 6 _ _ _ _ tKey_71 (Or.inl (by decide))]
  rw [tLog_71, tFindSlot_ne .masked .residual 9 0 _ _ _ _ tKey_70 (Or.inl (by decide))]
  rw [tLog_70, tFindSlot_ne .masked .copy 9 6 _ _ _ _ tKey_69 (Or.inl (by decide))]
  rw [tLog_69, tFindSlot_ne .masked .copy 9 6 _ _ _ _ tKey_68 (Or.inl (by decide))]
  rw [tLog_68, tFindSlot_ne .masked .copy 9 6 _ _ _ _ tKey_67 (Or.inl (by decide))]
  rw [tLog_67, tFindSlot_ne .masked .queries 9 0 _ _ _ _ tKey_66 (Or.inl (by decide))]
  rw [tLog_66, tFindSlot_ne .masked .copy 9 6 _ _ _ _ tKey_65 (Or.inl (by decide))]
  rw [tLog_65, tFindSlot_ne .masked .fold₁ 9 0 _ _ _ _ tKey_64 (Or.inl (by decide))]
  rw [tLog_64, tFindSlot_ne .masked .copy 9 6 _ _ _ _ tKey_63 (Or.inl (by decide))]
  rw [tLog_63, tFindSlot_ne .masked .fold₀ 9 0 _ _ _ _ tKey_62 (Or.inl (by decide))]
  rw [tLog_62, tFindSlot_ne .masked .copy 9 6 _ _ _ _ tKey_61 (Or.inl (by decide))]
  rw [tLog_61, tFindSlot_ne .masked .kappa 9 0 _ _ _ _ tKey_60 (Or.inl (by decide))]
  rw [tLog_60, tFindSlot_ne .masked .copy 9 6 _ _ _ _ tKey_59 (Or.inl (by decide))]
  rw [tLog_59, tFindSlot_ne .masked .affineBatch 9 0 _ _ _ _ tKey_58 (Or.inl (by decide))]
  rw [tLog_58, tFindSlot_ne .masked .copy 9 5 _ _ _ _ tKey_57 (Or.inl (by decide))]
  rw [tLog_57, tFindSlot_ne .masked .copy 9 6 _ _ _ _ tKey_56 (Or.inl (by decide))]
  rw [tLog_56, tFindSlot_ne .masked .ood 9 0 _ _ _ _ tKey_55 (Or.inl (by decide))]
  rw [tLog_55, tFindSlot_ne .masked .copy 9 6 _ _ _ _ tKey_54 (Or.inl (by decide))]
  rw [tLog_54, tFindSlot_eq .masked 9 _ _ _ _ tKey_53]
theorem tFindSlot_ood_0 :
    findSlot tr .ood 0 tLog = some ⟨⟨82, by decide⟩, (transDig ⟨81, by decide⟩), 0, tLog_55⟩ := by
  change findSlot tr .ood 0 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .ood .copy 0 6 _ _ _ _ tKey_85 (Or.inl (by decide))]
  rw [tLog_85, tFindSlot_ne .ood .finalRounds 0 5 _ _ _ _ tKey_84 (Or.inl (by decide))]
  rw [tLog_84, tFindSlot_ne .ood .copy 0 6 _ _ _ _ tKey_83 (Or.inl (by decide))]
  rw [tLog_83, tFindSlot_ne .ood .finalRounds 0 4 _ _ _ _ tKey_82 (Or.inl (by decide))]
  rw [tLog_82, tFindSlot_ne .ood .copy 0 6 _ _ _ _ tKey_81 (Or.inl (by decide))]
  rw [tLog_81, tFindSlot_ne .ood .finalRounds 0 3 _ _ _ _ tKey_80 (Or.inl (by decide))]
  rw [tLog_80, tFindSlot_ne .ood .copy 0 6 _ _ _ _ tKey_79 (Or.inl (by decide))]
  rw [tLog_79, tFindSlot_ne .ood .finalRounds 0 2 _ _ _ _ tKey_78 (Or.inl (by decide))]
  rw [tLog_78, tFindSlot_ne .ood .copy 0 6 _ _ _ _ tKey_77 (Or.inl (by decide))]
  rw [tLog_77, tFindSlot_ne .ood .finalRounds 0 1 _ _ _ _ tKey_76 (Or.inl (by decide))]
  rw [tLog_76, tFindSlot_ne .ood .copy 0 6 _ _ _ _ tKey_75 (Or.inl (by decide))]
  rw [tLog_75, tFindSlot_ne .ood .finalRounds 0 0 _ _ _ _ tKey_74 (Or.inl (by decide))]
  rw [tLog_74, tFindSlot_ne .ood .copy 0 6 _ _ _ _ tKey_73 (Or.inl (by decide))]
  rw [tLog_73, tFindSlot_ne .ood .finalBatch 0 0 _ _ _ _ tKey_72 (Or.inl (by decide))]
  rw [tLog_72, tFindSlot_ne .ood .copy 0 6 _ _ _ _ tKey_71 (Or.inl (by decide))]
  rw [tLog_71, tFindSlot_ne .ood .residual 0 0 _ _ _ _ tKey_70 (Or.inl (by decide))]
  rw [tLog_70, tFindSlot_ne .ood .copy 0 6 _ _ _ _ tKey_69 (Or.inl (by decide))]
  rw [tLog_69, tFindSlot_ne .ood .copy 0 6 _ _ _ _ tKey_68 (Or.inl (by decide))]
  rw [tLog_68, tFindSlot_ne .ood .copy 0 6 _ _ _ _ tKey_67 (Or.inl (by decide))]
  rw [tLog_67, tFindSlot_ne .ood .queries 0 0 _ _ _ _ tKey_66 (Or.inl (by decide))]
  rw [tLog_66, tFindSlot_ne .ood .copy 0 6 _ _ _ _ tKey_65 (Or.inl (by decide))]
  rw [tLog_65, tFindSlot_ne .ood .fold₁ 0 0 _ _ _ _ tKey_64 (Or.inl (by decide))]
  rw [tLog_64, tFindSlot_ne .ood .copy 0 6 _ _ _ _ tKey_63 (Or.inl (by decide))]
  rw [tLog_63, tFindSlot_ne .ood .fold₀ 0 0 _ _ _ _ tKey_62 (Or.inl (by decide))]
  rw [tLog_62, tFindSlot_ne .ood .copy 0 6 _ _ _ _ tKey_61 (Or.inl (by decide))]
  rw [tLog_61, tFindSlot_ne .ood .kappa 0 0 _ _ _ _ tKey_60 (Or.inl (by decide))]
  rw [tLog_60, tFindSlot_ne .ood .copy 0 6 _ _ _ _ tKey_59 (Or.inl (by decide))]
  rw [tLog_59, tFindSlot_ne .ood .affineBatch 0 0 _ _ _ _ tKey_58 (Or.inl (by decide))]
  rw [tLog_58, tFindSlot_ne .ood .copy 0 5 _ _ _ _ tKey_57 (Or.inl (by decide))]
  rw [tLog_57, tFindSlot_ne .ood .copy 0 6 _ _ _ _ tKey_56 (Or.inl (by decide))]
  rw [tLog_56, tFindSlot_eq .ood 0 _ _ _ _ tKey_55]
theorem tFindSlot_affineBatch_0 :
    findSlot tr .affineBatch 0 tLog = some ⟨⟨88, by decide⟩, (transDig ⟨87, by decide⟩), 0, tLog_58⟩ := by
  change findSlot tr .affineBatch 0 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .affineBatch .copy 0 6 _ _ _ _ tKey_85 (Or.inl (by decide))]
  rw [tLog_85, tFindSlot_ne .affineBatch .finalRounds 0 5 _ _ _ _ tKey_84 (Or.inl (by decide))]
  rw [tLog_84, tFindSlot_ne .affineBatch .copy 0 6 _ _ _ _ tKey_83 (Or.inl (by decide))]
  rw [tLog_83, tFindSlot_ne .affineBatch .finalRounds 0 4 _ _ _ _ tKey_82 (Or.inl (by decide))]
  rw [tLog_82, tFindSlot_ne .affineBatch .copy 0 6 _ _ _ _ tKey_81 (Or.inl (by decide))]
  rw [tLog_81, tFindSlot_ne .affineBatch .finalRounds 0 3 _ _ _ _ tKey_80 (Or.inl (by decide))]
  rw [tLog_80, tFindSlot_ne .affineBatch .copy 0 6 _ _ _ _ tKey_79 (Or.inl (by decide))]
  rw [tLog_79, tFindSlot_ne .affineBatch .finalRounds 0 2 _ _ _ _ tKey_78 (Or.inl (by decide))]
  rw [tLog_78, tFindSlot_ne .affineBatch .copy 0 6 _ _ _ _ tKey_77 (Or.inl (by decide))]
  rw [tLog_77, tFindSlot_ne .affineBatch .finalRounds 0 1 _ _ _ _ tKey_76 (Or.inl (by decide))]
  rw [tLog_76, tFindSlot_ne .affineBatch .copy 0 6 _ _ _ _ tKey_75 (Or.inl (by decide))]
  rw [tLog_75, tFindSlot_ne .affineBatch .finalRounds 0 0 _ _ _ _ tKey_74 (Or.inl (by decide))]
  rw [tLog_74, tFindSlot_ne .affineBatch .copy 0 6 _ _ _ _ tKey_73 (Or.inl (by decide))]
  rw [tLog_73, tFindSlot_ne .affineBatch .finalBatch 0 0 _ _ _ _ tKey_72 (Or.inl (by decide))]
  rw [tLog_72, tFindSlot_ne .affineBatch .copy 0 6 _ _ _ _ tKey_71 (Or.inl (by decide))]
  rw [tLog_71, tFindSlot_ne .affineBatch .residual 0 0 _ _ _ _ tKey_70 (Or.inl (by decide))]
  rw [tLog_70, tFindSlot_ne .affineBatch .copy 0 6 _ _ _ _ tKey_69 (Or.inl (by decide))]
  rw [tLog_69, tFindSlot_ne .affineBatch .copy 0 6 _ _ _ _ tKey_68 (Or.inl (by decide))]
  rw [tLog_68, tFindSlot_ne .affineBatch .copy 0 6 _ _ _ _ tKey_67 (Or.inl (by decide))]
  rw [tLog_67, tFindSlot_ne .affineBatch .queries 0 0 _ _ _ _ tKey_66 (Or.inl (by decide))]
  rw [tLog_66, tFindSlot_ne .affineBatch .copy 0 6 _ _ _ _ tKey_65 (Or.inl (by decide))]
  rw [tLog_65, tFindSlot_ne .affineBatch .fold₁ 0 0 _ _ _ _ tKey_64 (Or.inl (by decide))]
  rw [tLog_64, tFindSlot_ne .affineBatch .copy 0 6 _ _ _ _ tKey_63 (Or.inl (by decide))]
  rw [tLog_63, tFindSlot_ne .affineBatch .fold₀ 0 0 _ _ _ _ tKey_62 (Or.inl (by decide))]
  rw [tLog_62, tFindSlot_ne .affineBatch .copy 0 6 _ _ _ _ tKey_61 (Or.inl (by decide))]
  rw [tLog_61, tFindSlot_ne .affineBatch .kappa 0 0 _ _ _ _ tKey_60 (Or.inl (by decide))]
  rw [tLog_60, tFindSlot_ne .affineBatch .copy 0 6 _ _ _ _ tKey_59 (Or.inl (by decide))]
  rw [tLog_59, tFindSlot_eq .affineBatch 0 _ _ _ _ tKey_58]
theorem tFindSlot_kappa_0 :
    findSlot tr .kappa 0 tLog = some ⟨⟨148, by decide⟩, (transDig ⟨147, by decide⟩), 0, tLog_60⟩ := by
  change findSlot tr .kappa 0 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .kappa .copy 0 6 _ _ _ _ tKey_85 (Or.inl (by decide))]
  rw [tLog_85, tFindSlot_ne .kappa .finalRounds 0 5 _ _ _ _ tKey_84 (Or.inl (by decide))]
  rw [tLog_84, tFindSlot_ne .kappa .copy 0 6 _ _ _ _ tKey_83 (Or.inl (by decide))]
  rw [tLog_83, tFindSlot_ne .kappa .finalRounds 0 4 _ _ _ _ tKey_82 (Or.inl (by decide))]
  rw [tLog_82, tFindSlot_ne .kappa .copy 0 6 _ _ _ _ tKey_81 (Or.inl (by decide))]
  rw [tLog_81, tFindSlot_ne .kappa .finalRounds 0 3 _ _ _ _ tKey_80 (Or.inl (by decide))]
  rw [tLog_80, tFindSlot_ne .kappa .copy 0 6 _ _ _ _ tKey_79 (Or.inl (by decide))]
  rw [tLog_79, tFindSlot_ne .kappa .finalRounds 0 2 _ _ _ _ tKey_78 (Or.inl (by decide))]
  rw [tLog_78, tFindSlot_ne .kappa .copy 0 6 _ _ _ _ tKey_77 (Or.inl (by decide))]
  rw [tLog_77, tFindSlot_ne .kappa .finalRounds 0 1 _ _ _ _ tKey_76 (Or.inl (by decide))]
  rw [tLog_76, tFindSlot_ne .kappa .copy 0 6 _ _ _ _ tKey_75 (Or.inl (by decide))]
  rw [tLog_75, tFindSlot_ne .kappa .finalRounds 0 0 _ _ _ _ tKey_74 (Or.inl (by decide))]
  rw [tLog_74, tFindSlot_ne .kappa .copy 0 6 _ _ _ _ tKey_73 (Or.inl (by decide))]
  rw [tLog_73, tFindSlot_ne .kappa .finalBatch 0 0 _ _ _ _ tKey_72 (Or.inl (by decide))]
  rw [tLog_72, tFindSlot_ne .kappa .copy 0 6 _ _ _ _ tKey_71 (Or.inl (by decide))]
  rw [tLog_71, tFindSlot_ne .kappa .residual 0 0 _ _ _ _ tKey_70 (Or.inl (by decide))]
  rw [tLog_70, tFindSlot_ne .kappa .copy 0 6 _ _ _ _ tKey_69 (Or.inl (by decide))]
  rw [tLog_69, tFindSlot_ne .kappa .copy 0 6 _ _ _ _ tKey_68 (Or.inl (by decide))]
  rw [tLog_68, tFindSlot_ne .kappa .copy 0 6 _ _ _ _ tKey_67 (Or.inl (by decide))]
  rw [tLog_67, tFindSlot_ne .kappa .queries 0 0 _ _ _ _ tKey_66 (Or.inl (by decide))]
  rw [tLog_66, tFindSlot_ne .kappa .copy 0 6 _ _ _ _ tKey_65 (Or.inl (by decide))]
  rw [tLog_65, tFindSlot_ne .kappa .fold₁ 0 0 _ _ _ _ tKey_64 (Or.inl (by decide))]
  rw [tLog_64, tFindSlot_ne .kappa .copy 0 6 _ _ _ _ tKey_63 (Or.inl (by decide))]
  rw [tLog_63, tFindSlot_ne .kappa .fold₀ 0 0 _ _ _ _ tKey_62 (Or.inl (by decide))]
  rw [tLog_62, tFindSlot_ne .kappa .copy 0 6 _ _ _ _ tKey_61 (Or.inl (by decide))]
  rw [tLog_61, tFindSlot_eq .kappa 0 _ _ _ _ tKey_60]
theorem tFindSlot_fold₀_0 :
    findSlot tr .fold₀ 0 tLog = some ⟨⟨151, by decide⟩, (transDig ⟨150, by decide⟩), 0, tLog_62⟩ := by
  change findSlot tr .fold₀ 0 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .fold₀ .copy 0 6 _ _ _ _ tKey_85 (Or.inl (by decide))]
  rw [tLog_85, tFindSlot_ne .fold₀ .finalRounds 0 5 _ _ _ _ tKey_84 (Or.inl (by decide))]
  rw [tLog_84, tFindSlot_ne .fold₀ .copy 0 6 _ _ _ _ tKey_83 (Or.inl (by decide))]
  rw [tLog_83, tFindSlot_ne .fold₀ .finalRounds 0 4 _ _ _ _ tKey_82 (Or.inl (by decide))]
  rw [tLog_82, tFindSlot_ne .fold₀ .copy 0 6 _ _ _ _ tKey_81 (Or.inl (by decide))]
  rw [tLog_81, tFindSlot_ne .fold₀ .finalRounds 0 3 _ _ _ _ tKey_80 (Or.inl (by decide))]
  rw [tLog_80, tFindSlot_ne .fold₀ .copy 0 6 _ _ _ _ tKey_79 (Or.inl (by decide))]
  rw [tLog_79, tFindSlot_ne .fold₀ .finalRounds 0 2 _ _ _ _ tKey_78 (Or.inl (by decide))]
  rw [tLog_78, tFindSlot_ne .fold₀ .copy 0 6 _ _ _ _ tKey_77 (Or.inl (by decide))]
  rw [tLog_77, tFindSlot_ne .fold₀ .finalRounds 0 1 _ _ _ _ tKey_76 (Or.inl (by decide))]
  rw [tLog_76, tFindSlot_ne .fold₀ .copy 0 6 _ _ _ _ tKey_75 (Or.inl (by decide))]
  rw [tLog_75, tFindSlot_ne .fold₀ .finalRounds 0 0 _ _ _ _ tKey_74 (Or.inl (by decide))]
  rw [tLog_74, tFindSlot_ne .fold₀ .copy 0 6 _ _ _ _ tKey_73 (Or.inl (by decide))]
  rw [tLog_73, tFindSlot_ne .fold₀ .finalBatch 0 0 _ _ _ _ tKey_72 (Or.inl (by decide))]
  rw [tLog_72, tFindSlot_ne .fold₀ .copy 0 6 _ _ _ _ tKey_71 (Or.inl (by decide))]
  rw [tLog_71, tFindSlot_ne .fold₀ .residual 0 0 _ _ _ _ tKey_70 (Or.inl (by decide))]
  rw [tLog_70, tFindSlot_ne .fold₀ .copy 0 6 _ _ _ _ tKey_69 (Or.inl (by decide))]
  rw [tLog_69, tFindSlot_ne .fold₀ .copy 0 6 _ _ _ _ tKey_68 (Or.inl (by decide))]
  rw [tLog_68, tFindSlot_ne .fold₀ .copy 0 6 _ _ _ _ tKey_67 (Or.inl (by decide))]
  rw [tLog_67, tFindSlot_ne .fold₀ .queries 0 0 _ _ _ _ tKey_66 (Or.inl (by decide))]
  rw [tLog_66, tFindSlot_ne .fold₀ .copy 0 6 _ _ _ _ tKey_65 (Or.inl (by decide))]
  rw [tLog_65, tFindSlot_ne .fold₀ .fold₁ 0 0 _ _ _ _ tKey_64 (Or.inl (by decide))]
  rw [tLog_64, tFindSlot_ne .fold₀ .copy 0 6 _ _ _ _ tKey_63 (Or.inl (by decide))]
  rw [tLog_63, tFindSlot_eq .fold₀ 0 _ _ _ _ tKey_62]
theorem tFindSlot_fold₁_0 :
    findSlot tr .fold₁ 0 tLog = some ⟨⟨155, by decide⟩, (transDig ⟨154, by decide⟩), tRootV, tLog_64⟩ := by
  change findSlot tr .fold₁ 0 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .fold₁ .copy 0 6 _ _ _ _ tKey_85 (Or.inl (by decide))]
  rw [tLog_85, tFindSlot_ne .fold₁ .finalRounds 0 5 _ _ _ _ tKey_84 (Or.inl (by decide))]
  rw [tLog_84, tFindSlot_ne .fold₁ .copy 0 6 _ _ _ _ tKey_83 (Or.inl (by decide))]
  rw [tLog_83, tFindSlot_ne .fold₁ .finalRounds 0 4 _ _ _ _ tKey_82 (Or.inl (by decide))]
  rw [tLog_82, tFindSlot_ne .fold₁ .copy 0 6 _ _ _ _ tKey_81 (Or.inl (by decide))]
  rw [tLog_81, tFindSlot_ne .fold₁ .finalRounds 0 3 _ _ _ _ tKey_80 (Or.inl (by decide))]
  rw [tLog_80, tFindSlot_ne .fold₁ .copy 0 6 _ _ _ _ tKey_79 (Or.inl (by decide))]
  rw [tLog_79, tFindSlot_ne .fold₁ .finalRounds 0 2 _ _ _ _ tKey_78 (Or.inl (by decide))]
  rw [tLog_78, tFindSlot_ne .fold₁ .copy 0 6 _ _ _ _ tKey_77 (Or.inl (by decide))]
  rw [tLog_77, tFindSlot_ne .fold₁ .finalRounds 0 1 _ _ _ _ tKey_76 (Or.inl (by decide))]
  rw [tLog_76, tFindSlot_ne .fold₁ .copy 0 6 _ _ _ _ tKey_75 (Or.inl (by decide))]
  rw [tLog_75, tFindSlot_ne .fold₁ .finalRounds 0 0 _ _ _ _ tKey_74 (Or.inl (by decide))]
  rw [tLog_74, tFindSlot_ne .fold₁ .copy 0 6 _ _ _ _ tKey_73 (Or.inl (by decide))]
  rw [tLog_73, tFindSlot_ne .fold₁ .finalBatch 0 0 _ _ _ _ tKey_72 (Or.inl (by decide))]
  rw [tLog_72, tFindSlot_ne .fold₁ .copy 0 6 _ _ _ _ tKey_71 (Or.inl (by decide))]
  rw [tLog_71, tFindSlot_ne .fold₁ .residual 0 0 _ _ _ _ tKey_70 (Or.inl (by decide))]
  rw [tLog_70, tFindSlot_ne .fold₁ .copy 0 6 _ _ _ _ tKey_69 (Or.inl (by decide))]
  rw [tLog_69, tFindSlot_ne .fold₁ .copy 0 6 _ _ _ _ tKey_68 (Or.inl (by decide))]
  rw [tLog_68, tFindSlot_ne .fold₁ .copy 0 6 _ _ _ _ tKey_67 (Or.inl (by decide))]
  rw [tLog_67, tFindSlot_ne .fold₁ .queries 0 0 _ _ _ _ tKey_66 (Or.inl (by decide))]
  rw [tLog_66, tFindSlot_ne .fold₁ .copy 0 6 _ _ _ _ tKey_65 (Or.inl (by decide))]
  rw [tLog_65, tFindSlot_eq .fold₁ 0 _ _ _ _ tKey_64]
theorem tFindSlot_queries_0 :
    findSlot tr .queries 0 tLog = some ⟨⟨159, by decide⟩, (transDig ⟨158, by decide⟩), 0, tLog_66⟩ := by
  change findSlot tr .queries 0 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .queries .copy 0 6 _ _ _ _ tKey_85 (Or.inl (by decide))]
  rw [tLog_85, tFindSlot_ne .queries .finalRounds 0 5 _ _ _ _ tKey_84 (Or.inl (by decide))]
  rw [tLog_84, tFindSlot_ne .queries .copy 0 6 _ _ _ _ tKey_83 (Or.inl (by decide))]
  rw [tLog_83, tFindSlot_ne .queries .finalRounds 0 4 _ _ _ _ tKey_82 (Or.inl (by decide))]
  rw [tLog_82, tFindSlot_ne .queries .copy 0 6 _ _ _ _ tKey_81 (Or.inl (by decide))]
  rw [tLog_81, tFindSlot_ne .queries .finalRounds 0 3 _ _ _ _ tKey_80 (Or.inl (by decide))]
  rw [tLog_80, tFindSlot_ne .queries .copy 0 6 _ _ _ _ tKey_79 (Or.inl (by decide))]
  rw [tLog_79, tFindSlot_ne .queries .finalRounds 0 2 _ _ _ _ tKey_78 (Or.inl (by decide))]
  rw [tLog_78, tFindSlot_ne .queries .copy 0 6 _ _ _ _ tKey_77 (Or.inl (by decide))]
  rw [tLog_77, tFindSlot_ne .queries .finalRounds 0 1 _ _ _ _ tKey_76 (Or.inl (by decide))]
  rw [tLog_76, tFindSlot_ne .queries .copy 0 6 _ _ _ _ tKey_75 (Or.inl (by decide))]
  rw [tLog_75, tFindSlot_ne .queries .finalRounds 0 0 _ _ _ _ tKey_74 (Or.inl (by decide))]
  rw [tLog_74, tFindSlot_ne .queries .copy 0 6 _ _ _ _ tKey_73 (Or.inl (by decide))]
  rw [tLog_73, tFindSlot_ne .queries .finalBatch 0 0 _ _ _ _ tKey_72 (Or.inl (by decide))]
  rw [tLog_72, tFindSlot_ne .queries .copy 0 6 _ _ _ _ tKey_71 (Or.inl (by decide))]
  rw [tLog_71, tFindSlot_ne .queries .residual 0 0 _ _ _ _ tKey_70 (Or.inl (by decide))]
  rw [tLog_70, tFindSlot_ne .queries .copy 0 6 _ _ _ _ tKey_69 (Or.inl (by decide))]
  rw [tLog_69, tFindSlot_ne .queries .copy 0 6 _ _ _ _ tKey_68 (Or.inl (by decide))]
  rw [tLog_68, tFindSlot_ne .queries .copy 0 6 _ _ _ _ tKey_67 (Or.inl (by decide))]
  rw [tLog_67, tFindSlot_eq .queries 0 _ _ _ _ tKey_66]
theorem tFindSlot_residual_0 :
    findSlot tr .residual 0 tLog = some ⟨⟨166, by decide⟩, (transDig ⟨165, by decide⟩), 0, tLog_70⟩ := by
  change findSlot tr .residual 0 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .residual .copy 0 6 _ _ _ _ tKey_85 (Or.inl (by decide))]
  rw [tLog_85, tFindSlot_ne .residual .finalRounds 0 5 _ _ _ _ tKey_84 (Or.inl (by decide))]
  rw [tLog_84, tFindSlot_ne .residual .copy 0 6 _ _ _ _ tKey_83 (Or.inl (by decide))]
  rw [tLog_83, tFindSlot_ne .residual .finalRounds 0 4 _ _ _ _ tKey_82 (Or.inl (by decide))]
  rw [tLog_82, tFindSlot_ne .residual .copy 0 6 _ _ _ _ tKey_81 (Or.inl (by decide))]
  rw [tLog_81, tFindSlot_ne .residual .finalRounds 0 3 _ _ _ _ tKey_80 (Or.inl (by decide))]
  rw [tLog_80, tFindSlot_ne .residual .copy 0 6 _ _ _ _ tKey_79 (Or.inl (by decide))]
  rw [tLog_79, tFindSlot_ne .residual .finalRounds 0 2 _ _ _ _ tKey_78 (Or.inl (by decide))]
  rw [tLog_78, tFindSlot_ne .residual .copy 0 6 _ _ _ _ tKey_77 (Or.inl (by decide))]
  rw [tLog_77, tFindSlot_ne .residual .finalRounds 0 1 _ _ _ _ tKey_76 (Or.inl (by decide))]
  rw [tLog_76, tFindSlot_ne .residual .copy 0 6 _ _ _ _ tKey_75 (Or.inl (by decide))]
  rw [tLog_75, tFindSlot_ne .residual .finalRounds 0 0 _ _ _ _ tKey_74 (Or.inl (by decide))]
  rw [tLog_74, tFindSlot_ne .residual .copy 0 6 _ _ _ _ tKey_73 (Or.inl (by decide))]
  rw [tLog_73, tFindSlot_ne .residual .finalBatch 0 0 _ _ _ _ tKey_72 (Or.inl (by decide))]
  rw [tLog_72, tFindSlot_ne .residual .copy 0 6 _ _ _ _ tKey_71 (Or.inl (by decide))]
  rw [tLog_71, tFindSlot_eq .residual 0 _ _ _ _ tKey_70]
theorem tFindSlot_finalBatch_0 :
    findSlot tr .finalBatch 0 tLog = some ⟨⟨169, by decide⟩, (transDig ⟨168, by decide⟩), 0, tLog_72⟩ := by
  change findSlot tr .finalBatch 0 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .finalBatch .copy 0 6 _ _ _ _ tKey_85 (Or.inl (by decide))]
  rw [tLog_85, tFindSlot_ne .finalBatch .finalRounds 0 5 _ _ _ _ tKey_84 (Or.inl (by decide))]
  rw [tLog_84, tFindSlot_ne .finalBatch .copy 0 6 _ _ _ _ tKey_83 (Or.inl (by decide))]
  rw [tLog_83, tFindSlot_ne .finalBatch .finalRounds 0 4 _ _ _ _ tKey_82 (Or.inl (by decide))]
  rw [tLog_82, tFindSlot_ne .finalBatch .copy 0 6 _ _ _ _ tKey_81 (Or.inl (by decide))]
  rw [tLog_81, tFindSlot_ne .finalBatch .finalRounds 0 3 _ _ _ _ tKey_80 (Or.inl (by decide))]
  rw [tLog_80, tFindSlot_ne .finalBatch .copy 0 6 _ _ _ _ tKey_79 (Or.inl (by decide))]
  rw [tLog_79, tFindSlot_ne .finalBatch .finalRounds 0 2 _ _ _ _ tKey_78 (Or.inl (by decide))]
  rw [tLog_78, tFindSlot_ne .finalBatch .copy 0 6 _ _ _ _ tKey_77 (Or.inl (by decide))]
  rw [tLog_77, tFindSlot_ne .finalBatch .finalRounds 0 1 _ _ _ _ tKey_76 (Or.inl (by decide))]
  rw [tLog_76, tFindSlot_ne .finalBatch .copy 0 6 _ _ _ _ tKey_75 (Or.inl (by decide))]
  rw [tLog_75, tFindSlot_ne .finalBatch .finalRounds 0 0 _ _ _ _ tKey_74 (Or.inl (by decide))]
  rw [tLog_74, tFindSlot_ne .finalBatch .copy 0 6 _ _ _ _ tKey_73 (Or.inl (by decide))]
  rw [tLog_73, tFindSlot_eq .finalBatch 0 _ _ _ _ tKey_72]
theorem tFindSlot_finalRounds_0 :
    findSlot tr .finalRounds 0 tLog = some ⟨⟨172, by decide⟩, (transDig ⟨171, by decide⟩), 0, tLog_74⟩ := by
  change findSlot tr .finalRounds 0 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .finalRounds .copy 0 6 _ _ _ _ tKey_85 (Or.inl (by decide))]
  rw [tLog_85, tFindSlot_ne .finalRounds .finalRounds 0 5 _ _ _ _ tKey_84 (Or.inr (by decide))]
  rw [tLog_84, tFindSlot_ne .finalRounds .copy 0 6 _ _ _ _ tKey_83 (Or.inl (by decide))]
  rw [tLog_83, tFindSlot_ne .finalRounds .finalRounds 0 4 _ _ _ _ tKey_82 (Or.inr (by decide))]
  rw [tLog_82, tFindSlot_ne .finalRounds .copy 0 6 _ _ _ _ tKey_81 (Or.inl (by decide))]
  rw [tLog_81, tFindSlot_ne .finalRounds .finalRounds 0 3 _ _ _ _ tKey_80 (Or.inr (by decide))]
  rw [tLog_80, tFindSlot_ne .finalRounds .copy 0 6 _ _ _ _ tKey_79 (Or.inl (by decide))]
  rw [tLog_79, tFindSlot_ne .finalRounds .finalRounds 0 2 _ _ _ _ tKey_78 (Or.inr (by decide))]
  rw [tLog_78, tFindSlot_ne .finalRounds .copy 0 6 _ _ _ _ tKey_77 (Or.inl (by decide))]
  rw [tLog_77, tFindSlot_ne .finalRounds .finalRounds 0 1 _ _ _ _ tKey_76 (Or.inr (by decide))]
  rw [tLog_76, tFindSlot_ne .finalRounds .copy 0 6 _ _ _ _ tKey_75 (Or.inl (by decide))]
  rw [tLog_75, tFindSlot_eq .finalRounds 0 _ _ _ _ tKey_74]
theorem tFindSlot_finalRounds_1 :
    findSlot tr .finalRounds 1 tLog = some ⟨⟨175, by decide⟩, (transDig ⟨174, by decide⟩), 0, tLog_76⟩ := by
  change findSlot tr .finalRounds 1 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .finalRounds .copy 1 6 _ _ _ _ tKey_85 (Or.inl (by decide))]
  rw [tLog_85, tFindSlot_ne .finalRounds .finalRounds 1 5 _ _ _ _ tKey_84 (Or.inr (by decide))]
  rw [tLog_84, tFindSlot_ne .finalRounds .copy 1 6 _ _ _ _ tKey_83 (Or.inl (by decide))]
  rw [tLog_83, tFindSlot_ne .finalRounds .finalRounds 1 4 _ _ _ _ tKey_82 (Or.inr (by decide))]
  rw [tLog_82, tFindSlot_ne .finalRounds .copy 1 6 _ _ _ _ tKey_81 (Or.inl (by decide))]
  rw [tLog_81, tFindSlot_ne .finalRounds .finalRounds 1 3 _ _ _ _ tKey_80 (Or.inr (by decide))]
  rw [tLog_80, tFindSlot_ne .finalRounds .copy 1 6 _ _ _ _ tKey_79 (Or.inl (by decide))]
  rw [tLog_79, tFindSlot_ne .finalRounds .finalRounds 1 2 _ _ _ _ tKey_78 (Or.inr (by decide))]
  rw [tLog_78, tFindSlot_ne .finalRounds .copy 1 6 _ _ _ _ tKey_77 (Or.inl (by decide))]
  rw [tLog_77, tFindSlot_eq .finalRounds 1 _ _ _ _ tKey_76]
theorem tFindSlot_finalRounds_2 :
    findSlot tr .finalRounds 2 tLog = some ⟨⟨178, by decide⟩, (transDig ⟨177, by decide⟩), 0, tLog_78⟩ := by
  change findSlot tr .finalRounds 2 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .finalRounds .copy 2 6 _ _ _ _ tKey_85 (Or.inl (by decide))]
  rw [tLog_85, tFindSlot_ne .finalRounds .finalRounds 2 5 _ _ _ _ tKey_84 (Or.inr (by decide))]
  rw [tLog_84, tFindSlot_ne .finalRounds .copy 2 6 _ _ _ _ tKey_83 (Or.inl (by decide))]
  rw [tLog_83, tFindSlot_ne .finalRounds .finalRounds 2 4 _ _ _ _ tKey_82 (Or.inr (by decide))]
  rw [tLog_82, tFindSlot_ne .finalRounds .copy 2 6 _ _ _ _ tKey_81 (Or.inl (by decide))]
  rw [tLog_81, tFindSlot_ne .finalRounds .finalRounds 2 3 _ _ _ _ tKey_80 (Or.inr (by decide))]
  rw [tLog_80, tFindSlot_ne .finalRounds .copy 2 6 _ _ _ _ tKey_79 (Or.inl (by decide))]
  rw [tLog_79, tFindSlot_eq .finalRounds 2 _ _ _ _ tKey_78]
theorem tFindSlot_finalRounds_3 :
    findSlot tr .finalRounds 3 tLog = some ⟨⟨181, by decide⟩, (transDig ⟨180, by decide⟩), 0, tLog_80⟩ := by
  change findSlot tr .finalRounds 3 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .finalRounds .copy 3 6 _ _ _ _ tKey_85 (Or.inl (by decide))]
  rw [tLog_85, tFindSlot_ne .finalRounds .finalRounds 3 5 _ _ _ _ tKey_84 (Or.inr (by decide))]
  rw [tLog_84, tFindSlot_ne .finalRounds .copy 3 6 _ _ _ _ tKey_83 (Or.inl (by decide))]
  rw [tLog_83, tFindSlot_ne .finalRounds .finalRounds 3 4 _ _ _ _ tKey_82 (Or.inr (by decide))]
  rw [tLog_82, tFindSlot_ne .finalRounds .copy 3 6 _ _ _ _ tKey_81 (Or.inl (by decide))]
  rw [tLog_81, tFindSlot_eq .finalRounds 3 _ _ _ _ tKey_80]
theorem tFindSlot_finalRounds_4 :
    findSlot tr .finalRounds 4 tLog = some ⟨⟨184, by decide⟩, (transDig ⟨183, by decide⟩), 0, tLog_82⟩ := by
  change findSlot tr .finalRounds 4 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .finalRounds .copy 4 6 _ _ _ _ tKey_85 (Or.inl (by decide))]
  rw [tLog_85, tFindSlot_ne .finalRounds .finalRounds 4 5 _ _ _ _ tKey_84 (Or.inr (by decide))]
  rw [tLog_84, tFindSlot_ne .finalRounds .copy 4 6 _ _ _ _ tKey_83 (Or.inl (by decide))]
  rw [tLog_83, tFindSlot_eq .finalRounds 4 _ _ _ _ tKey_82]
theorem tFindSlot_finalRounds_5 :
    findSlot tr .finalRounds 5 tLog = some ⟨⟨187, by decide⟩, (transDig ⟨186, by decide⟩), 0, tLog_84⟩ := by
  change findSlot tr .finalRounds 5 tLog_86 = _
  rw [tLog_86, tFindSlot_ne .finalRounds .copy 5 6 _ _ _ _ tKey_85 (Or.inl (by decide))]
  rw [tLog_85, tFindSlot_eq .finalRounds 5 _ _ _ _ tKey_84]

theorem tRecorded : Run.Recorded tr v2EquivF_comp tLog where
  clock := ⟨146, tSteps_86⟩
  capacity := by decide
  complete := by
    intro i k hk
    cases i
    case copy =>
      have hk' : k < 1 := hk
      interval_cases k
      · rw [tFindSlot_copy_0]; rfl
    case theta =>
      have hk' : k < 1 := hk
      interval_cases k
      · rw [tFindSlot_theta_0]; rfl
    case equality =>
      have hk' : k < 1 := hk
      interval_cases k
      · rw [tFindSlot_equality_0]; rfl
    case mu =>
      have hk' : k < 1 := hk
      interval_cases k
      · rw [tFindSlot_mu_0]; rfl
    case eta =>
      have hk' : k < 1 := hk
      interval_cases k
      · rw [tFindSlot_eta_0]; rfl
    case masked =>
      have hk' : k < 10 := hk
      interval_cases k
      · rw [tFindSlot_masked_0]; rfl
      · rw [tFindSlot_masked_1]; rfl
      · rw [tFindSlot_masked_2]; rfl
      · rw [tFindSlot_masked_3]; rfl
      · rw [tFindSlot_masked_4]; rfl
      · rw [tFindSlot_masked_5]; rfl
      · rw [tFindSlot_masked_6]; rfl
      · rw [tFindSlot_masked_7]; rfl
      · rw [tFindSlot_masked_8]; rfl
      · rw [tFindSlot_masked_9]; rfl
    case ood =>
      have hk' : k < 1 := hk
      interval_cases k
      · rw [tFindSlot_ood_0]; rfl
    case affineBatch =>
      have hk' : k < 1 := hk
      interval_cases k
      · rw [tFindSlot_affineBatch_0]; rfl
    case kappa =>
      have hk' : k < 1 := hk
      interval_cases k
      · rw [tFindSlot_kappa_0]; rfl
    case fold₀ =>
      have hk' : k < 1 := hk
      interval_cases k
      · rw [tFindSlot_fold₀_0]; rfl
    case fold₁ =>
      have hk' : k < 1 := hk
      interval_cases k
      · rw [tFindSlot_fold₁_0]; rfl
    case queries =>
      have hk' : k < 1 := hk
      interval_cases k
      · rw [tFindSlot_queries_0]; rfl
    case residual =>
      have hk' : k < 1 := hk
      interval_cases k
      · rw [tFindSlot_residual_0]; rfl
    case finalBatch =>
      have hk' : k < 1 := hk
      interval_cases k
      · rw [tFindSlot_finalBatch_0]; rfl
    case finalRounds =>
      have hk' : k < 6 := hk
      interval_cases k
      · rw [tFindSlot_finalRounds_0]; rfl
      · rw [tFindSlot_finalRounds_1]; rfl
      · rw [tFindSlot_finalRounds_2]; rfl
      · rw [tFindSlot_finalRounds_3]; rfl
      · rw [tFindSlot_finalRounds_4]; rfl
      · rw [tFindSlot_finalRounds_5]; rfl

private theorem tScript_of_findSlot (i : Test) (k : ℕ) (r : SlotRecord 2535)
    (h : findSlot tr i k tLog = some r) :
    Run.script tRecorded i k = r := by
  unfold Run.script
  generalize findSlot tr i k tLog = o at h ⊢
  subst h; rfl

theorem tScript_copy_0 :
    Run.script tRecorded .copy 0 = ⟨⟨0, by decide⟩, 0, tRoot1, tLog_0⟩ :=
  tScript_of_findSlot .copy 0 _ tFindSlot_copy_0
theorem tScript_copy_1 :
    Run.script tRecorded .copy 1 = ⟨⟨1, by decide⟩, (transDig ⟨0, by decide⟩), 0, tLog_1⟩ :=
  tScript_of_findSlot .copy 1 _ tFindSlot_copy_1
theorem tScript_copy_2 :
    Run.script tRecorded .copy 2 = ⟨⟨4, by decide⟩, (transDig ⟨3, by decide⟩), 0, tLog_3⟩ :=
  tScript_of_findSlot .copy 2 _ tFindSlot_copy_2
theorem tScript_copy_3 :
    Run.script tRecorded .copy 3 = ⟨⟨7, by decide⟩, (transDig ⟨6, by decide⟩), 0, tLog_5⟩ :=
  tScript_of_findSlot .copy 3 _ tFindSlot_copy_3
theorem tScript_copy_4 :
    Run.script tRecorded .copy 4 = ⟨⟨10, by decide⟩, (transDig ⟨9, by decide⟩), 0, tLog_7⟩ :=
  tScript_of_findSlot .copy 4 _ tFindSlot_copy_4
theorem tScript_theta_0 :
    Run.script tRecorded .theta 0 = ⟨⟨13, by decide⟩, (transDig ⟨12, by decide⟩), tRoot2, tLog_9⟩ :=
  tScript_of_findSlot .theta 0 _ tFindSlot_theta_0
theorem tScript_equality_0 :
    Run.script tRecorded .equality 0 = ⟨⟨16, by decide⟩, (transDig ⟨15, by decide⟩), 0, tLog_11⟩ :=
  tScript_of_findSlot .equality 0 _ tFindSlot_equality_0
theorem tScript_equality_1 :
    Run.script tRecorded .equality 1 = ⟨⟨19, by decide⟩, (transDig ⟨18, by decide⟩), 0, tLog_13⟩ :=
  tScript_of_findSlot .equality 1 _ tFindSlot_equality_1
theorem tScript_equality_2 :
    Run.script tRecorded .equality 2 = ⟨⟨22, by decide⟩, (transDig ⟨21, by decide⟩), 0, tLog_15⟩ :=
  tScript_of_findSlot .equality 2 _ tFindSlot_equality_2
theorem tScript_equality_3 :
    Run.script tRecorded .equality 3 = ⟨⟨25, by decide⟩, (transDig ⟨24, by decide⟩), 0, tLog_17⟩ :=
  tScript_of_findSlot .equality 3 _ tFindSlot_equality_3
theorem tScript_equality_4 :
    Run.script tRecorded .equality 4 = ⟨⟨28, by decide⟩, (transDig ⟨27, by decide⟩), 0, tLog_19⟩ :=
  tScript_of_findSlot .equality 4 _ tFindSlot_equality_4
theorem tScript_equality_5 :
    Run.script tRecorded .equality 5 = ⟨⟨31, by decide⟩, (transDig ⟨30, by decide⟩), 0, tLog_21⟩ :=
  tScript_of_findSlot .equality 5 _ tFindSlot_equality_5
theorem tScript_equality_6 :
    Run.script tRecorded .equality 6 = ⟨⟨34, by decide⟩, (transDig ⟨33, by decide⟩), 0, tLog_23⟩ :=
  tScript_of_findSlot .equality 6 _ tFindSlot_equality_6
theorem tScript_equality_7 :
    Run.script tRecorded .equality 7 = ⟨⟨37, by decide⟩, (transDig ⟨36, by decide⟩), 0, tLog_25⟩ :=
  tScript_of_findSlot .equality 7 _ tFindSlot_equality_7
theorem tScript_equality_8 :
    Run.script tRecorded .equality 8 = ⟨⟨40, by decide⟩, (transDig ⟨39, by decide⟩), 0, tLog_27⟩ :=
  tScript_of_findSlot .equality 8 _ tFindSlot_equality_8
theorem tScript_equality_9 :
    Run.script tRecorded .equality 9 = ⟨⟨43, by decide⟩, (transDig ⟨42, by decide⟩), 0, tLog_29⟩ :=
  tScript_of_findSlot .equality 9 _ tFindSlot_equality_9
theorem tScript_mu_0 :
    Run.script tRecorded .mu 0 = ⟨⟨46, by decide⟩, (transDig ⟨45, by decide⟩), 0, tLog_31⟩ :=
  tScript_of_findSlot .mu 0 _ tFindSlot_mu_0
theorem tScript_eta_0 :
    Run.script tRecorded .eta 0 = ⟨⟨49, by decide⟩, (transDig ⟨48, by decide⟩), 0, tLog_33⟩ :=
  tScript_of_findSlot .eta 0 _ tFindSlot_eta_0
theorem tScript_masked_0 :
    Run.script tRecorded .masked 0 = ⟨⟨52, by decide⟩, (transDig ⟨51, by decide⟩), 0, tLog_35⟩ :=
  tScript_of_findSlot .masked 0 _ tFindSlot_masked_0
theorem tScript_masked_1 :
    Run.script tRecorded .masked 1 = ⟨⟨55, by decide⟩, (transDig ⟨54, by decide⟩), 0, tLog_37⟩ :=
  tScript_of_findSlot .masked 1 _ tFindSlot_masked_1
theorem tScript_masked_2 :
    Run.script tRecorded .masked 2 = ⟨⟨58, by decide⟩, (transDig ⟨57, by decide⟩), 0, tLog_39⟩ :=
  tScript_of_findSlot .masked 2 _ tFindSlot_masked_2
theorem tScript_masked_3 :
    Run.script tRecorded .masked 3 = ⟨⟨61, by decide⟩, (transDig ⟨60, by decide⟩), 0, tLog_41⟩ :=
  tScript_of_findSlot .masked 3 _ tFindSlot_masked_3
theorem tScript_masked_4 :
    Run.script tRecorded .masked 4 = ⟨⟨64, by decide⟩, (transDig ⟨63, by decide⟩), 0, tLog_43⟩ :=
  tScript_of_findSlot .masked 4 _ tFindSlot_masked_4
theorem tScript_masked_5 :
    Run.script tRecorded .masked 5 = ⟨⟨67, by decide⟩, (transDig ⟨66, by decide⟩), 0, tLog_45⟩ :=
  tScript_of_findSlot .masked 5 _ tFindSlot_masked_5
theorem tScript_masked_6 :
    Run.script tRecorded .masked 6 = ⟨⟨70, by decide⟩, (transDig ⟨69, by decide⟩), 0, tLog_47⟩ :=
  tScript_of_findSlot .masked 6 _ tFindSlot_masked_6
theorem tScript_masked_7 :
    Run.script tRecorded .masked 7 = ⟨⟨73, by decide⟩, (transDig ⟨72, by decide⟩), 0, tLog_49⟩ :=
  tScript_of_findSlot .masked 7 _ tFindSlot_masked_7
theorem tScript_masked_8 :
    Run.script tRecorded .masked 8 = ⟨⟨76, by decide⟩, (transDig ⟨75, by decide⟩), 0, tLog_51⟩ :=
  tScript_of_findSlot .masked 8 _ tFindSlot_masked_8
theorem tScript_masked_9 :
    Run.script tRecorded .masked 9 = ⟨⟨79, by decide⟩, (transDig ⟨78, by decide⟩), 0, tLog_53⟩ :=
  tScript_of_findSlot .masked 9 _ tFindSlot_masked_9
theorem tScript_ood_0 :
    Run.script tRecorded .ood 0 = ⟨⟨82, by decide⟩, (transDig ⟨81, by decide⟩), 0, tLog_55⟩ :=
  tScript_of_findSlot .ood 0 _ tFindSlot_ood_0
theorem tScript_affineBatch_0 :
    Run.script tRecorded .affineBatch 0 = ⟨⟨88, by decide⟩, (transDig ⟨87, by decide⟩), 0, tLog_58⟩ :=
  tScript_of_findSlot .affineBatch 0 _ tFindSlot_affineBatch_0
theorem tScript_kappa_0 :
    Run.script tRecorded .kappa 0 = ⟨⟨148, by decide⟩, (transDig ⟨147, by decide⟩), 0, tLog_60⟩ :=
  tScript_of_findSlot .kappa 0 _ tFindSlot_kappa_0
theorem tScript_fold₀_0 :
    Run.script tRecorded .fold₀ 0 = ⟨⟨151, by decide⟩, (transDig ⟨150, by decide⟩), 0, tLog_62⟩ :=
  tScript_of_findSlot .fold₀ 0 _ tFindSlot_fold₀_0
theorem tScript_fold₁_0 :
    Run.script tRecorded .fold₁ 0 = ⟨⟨155, by decide⟩, (transDig ⟨154, by decide⟩), tRootV, tLog_64⟩ :=
  tScript_of_findSlot .fold₁ 0 _ tFindSlot_fold₁_0
theorem tScript_queries_0 :
    Run.script tRecorded .queries 0 = ⟨⟨159, by decide⟩, (transDig ⟨158, by decide⟩), 0, tLog_66⟩ :=
  tScript_of_findSlot .queries 0 _ tFindSlot_queries_0
theorem tScript_residual_0 :
    Run.script tRecorded .residual 0 = ⟨⟨166, by decide⟩, (transDig ⟨165, by decide⟩), 0, tLog_70⟩ :=
  tScript_of_findSlot .residual 0 _ tFindSlot_residual_0
theorem tScript_finalBatch_0 :
    Run.script tRecorded .finalBatch 0 = ⟨⟨169, by decide⟩, (transDig ⟨168, by decide⟩), 0, tLog_72⟩ :=
  tScript_of_findSlot .finalBatch 0 _ tFindSlot_finalBatch_0
theorem tScript_finalRounds_0 :
    Run.script tRecorded .finalRounds 0 = ⟨⟨172, by decide⟩, (transDig ⟨171, by decide⟩), 0, tLog_74⟩ :=
  tScript_of_findSlot .finalRounds 0 _ tFindSlot_finalRounds_0
theorem tScript_finalRounds_1 :
    Run.script tRecorded .finalRounds 1 = ⟨⟨175, by decide⟩, (transDig ⟨174, by decide⟩), 0, tLog_76⟩ :=
  tScript_of_findSlot .finalRounds 1 _ tFindSlot_finalRounds_1
theorem tScript_finalRounds_2 :
    Run.script tRecorded .finalRounds 2 = ⟨⟨178, by decide⟩, (transDig ⟨177, by decide⟩), 0, tLog_78⟩ :=
  tScript_of_findSlot .finalRounds 2 _ tFindSlot_finalRounds_2
theorem tScript_finalRounds_3 :
    Run.script tRecorded .finalRounds 3 = ⟨⟨181, by decide⟩, (transDig ⟨180, by decide⟩), 0, tLog_80⟩ :=
  tScript_of_findSlot .finalRounds 3 _ tFindSlot_finalRounds_3
theorem tScript_finalRounds_4 :
    Run.script tRecorded .finalRounds 4 = ⟨⟨184, by decide⟩, (transDig ⟨183, by decide⟩), 0, tLog_82⟩ :=
  tScript_of_findSlot .finalRounds 4 _ tFindSlot_finalRounds_4
theorem tScript_finalRounds_5 :
    Run.script tRecorded .finalRounds 5 = ⟨⟨187, by decide⟩, (transDig ⟨186, by decide⟩), 0, tLog_84⟩ :=
  tScript_of_findSlot .finalRounds 5 _ tFindSlot_finalRounds_5

private theorem tStep_ord (r : ℕ) (f : Bytes) (st abs sq adv : RO.Digest)
    (pos : Fin 2535) (hpos : (Run.script tRecorded (stageOf r).1 (stageOf r).2).pos = pos)
    (hf : frameBytes tProof transferClaims r = some f)
    (hin : input tr pos = octets st ++ f)
    (hlook : tr.lookup (octets st ++ f) = some abs)
    (hsq : tr.lookup (octets abs ++ [1]) = some sq)
    (hadv : tr.lookup (octets abs ++ [2]) = some adv)
    (hr34 : r ≠ 34) (hr27 : r ≠ 27) (hr30 : r ≠ 30) (hr32 : r ≠ 32) (hr33 : r ≠ 33) :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩ st r = some adv := by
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

private theorem tStep_27_aux (f : Bytes) (st abs adv res : RO.Digest)
    (pos : Fin 2535) (hpos : (Run.script tRecorded .ood 0).pos = pos)
    (hf : frameBytes tProof transferClaims 27 = some f)
    (hin : input tr pos = octets st ++ f)
    (hlook : tr.lookup (octets st ++ f) = some abs)
    (hsq : ∀ i : Fin 3, ∀ n ≤ (0 : ℕ), presentHash tr abs [1, i.val.toUInt8, n.toUInt8] = true)
    (hadv : tr.lookup (octets abs ++ [2, 0, 0, 0]) = some adv)
    (hres : tr.lookup (reseed ++ octets adv) = some res) :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩ st 27 = some res := by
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

private theorem tStep_30_aux (f : Bytes) (st abs adv : RO.Digest)
    (pos : Fin 2535) (hpos : (Run.script tRecorded .affineBatch 0).pos = pos)
    (hf : frameBytes tProof transferClaims 30 = some f)
    (hin : input tr pos = octets st ++ f)
    (hlook : tr.lookup (octets st ++ f) = some abs)
    (hsq : ∀ i : Fin 29, ∀ j : Fin 2, presentHash tr abs [1, (i.val + 1).toUInt8, j.val.toUInt8] = true)
    (hadv : tr.lookup (octets abs ++ [2]) = some adv) :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩ st 30 = some adv := by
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

private theorem tStep_3233_aux (r : ℕ) (hr3233 : r = 32 ∨ r = 33) (f : Bytes) (st abs adv : RO.Digest)
    (pos : Fin 2535) (hpos : (Run.script tRecorded (stageOf r).1 (stageOf r).2).pos = pos)
    (hf : frameBytes tProof transferClaims r = some f)
    (hin : input tr pos = octets st ++ f)
    (hlook : tr.lookup (octets st ++ f) = some abs)
    (hsq : ∀ j : Fin 2, presentHash tr abs [1, j.val.toUInt8] = true)
    (hadv : tr.lookup (octets abs ++ [2]) = some adv) :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩ st r = some adv := by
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

private theorem tFoldlM_cons {α β : Type} (f : α → β → Option α) (a a' c : α) (b : β) (bs : List β)
    (h1 : f a b = some a') (h2 : bs.foldlM f a' = some c) :
    (b :: bs).foldlM f a = some c := by
  rw [List.foldlM_cons, h1]; exact h2

private theorem tStep_0 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨0, by decide⟩) 0 = some (transDig ⟨3, by decide⟩) :=
  tStep_ord 0 tFrame_0
    (transDig ⟨0, by decide⟩) (transDig ⟨1, by decide⟩)
    (transDig ⟨2, by decide⟩) (transDig ⟨3, by decide⟩)
    ⟨1, by decide⟩ (by have hst : stageOf 0 = (.copy, 1) := rfl; rw [hst, tScript_copy_1])
    tFrameBytes_0 (tr_input_trans ⟨1, by decide⟩)
    (tr_lookup_trans ⟨1, by decide⟩)
    (tr_lookup_trans ⟨2, by decide⟩)
    (tr_lookup_trans ⟨3, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem tStep_1 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨3, by decide⟩) 1 = some (transDig ⟨6, by decide⟩) :=
  tStep_ord 1 tFrame_1
    (transDig ⟨3, by decide⟩) (transDig ⟨4, by decide⟩)
    (transDig ⟨5, by decide⟩) (transDig ⟨6, by decide⟩)
    ⟨4, by decide⟩ (by have hst : stageOf 1 = (.copy, 2) := rfl; rw [hst, tScript_copy_2])
    tFrameBytes_1 (tr_input_trans ⟨4, by decide⟩)
    (tr_lookup_trans ⟨4, by decide⟩)
    (tr_lookup_trans ⟨5, by decide⟩)
    (tr_lookup_trans ⟨6, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem tStep_2 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨6, by decide⟩) 2 = some (transDig ⟨9, by decide⟩) :=
  tStep_ord 2 tFrame_2
    (transDig ⟨6, by decide⟩) (transDig ⟨7, by decide⟩)
    (transDig ⟨8, by decide⟩) (transDig ⟨9, by decide⟩)
    ⟨7, by decide⟩ (by have hst : stageOf 2 = (.copy, 3) := rfl; rw [hst, tScript_copy_3])
    tFrameBytes_2 (tr_input_trans ⟨7, by decide⟩)
    (tr_lookup_trans ⟨7, by decide⟩)
    (tr_lookup_trans ⟨8, by decide⟩)
    (tr_lookup_trans ⟨9, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem tStep_3 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨9, by decide⟩) 3 = some (transDig ⟨12, by decide⟩) :=
  tStep_ord 3 tFrame_3
    (transDig ⟨9, by decide⟩) (transDig ⟨10, by decide⟩)
    (transDig ⟨11, by decide⟩) (transDig ⟨12, by decide⟩)
    ⟨10, by decide⟩ (by have hst : stageOf 3 = (.copy, 4) := rfl; rw [hst, tScript_copy_4])
    tFrameBytes_3 (tr_input_trans ⟨10, by decide⟩)
    (tr_lookup_trans ⟨10, by decide⟩)
    (tr_lookup_trans ⟨11, by decide⟩)
    (tr_lookup_trans ⟨12, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem tStep_4 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨12, by decide⟩) 4 = some (transDig ⟨15, by decide⟩) :=
  tStep_ord 4 tFrame_4
    (transDig ⟨12, by decide⟩) (transDig ⟨13, by decide⟩)
    (transDig ⟨14, by decide⟩) (transDig ⟨15, by decide⟩)
    ⟨13, by decide⟩ (by have hst : stageOf 4 = (.theta, 0) := rfl; rw [hst, tScript_theta_0])
    tFrameBytes_4 (tr_input_trans ⟨13, by decide⟩)
    (tr_lookup_trans ⟨13, by decide⟩)
    (tr_lookup_trans ⟨14, by decide⟩)
    (tr_lookup_trans ⟨15, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem tStep_5 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨15, by decide⟩) 5 = some (transDig ⟨18, by decide⟩) :=
  tStep_ord 5 tFrame_5
    (transDig ⟨15, by decide⟩) (transDig ⟨16, by decide⟩)
    (transDig ⟨17, by decide⟩) (transDig ⟨18, by decide⟩)
    ⟨16, by decide⟩ (by have hst : stageOf 5 = (.equality, 0) := rfl; rw [hst, tScript_equality_0])
    tFrameBytes_5 (tr_input_trans ⟨16, by decide⟩)
    (tr_lookup_trans ⟨16, by decide⟩)
    (tr_lookup_trans ⟨17, by decide⟩)
    (tr_lookup_trans ⟨18, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem tStep_6 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨18, by decide⟩) 6 = some (transDig ⟨21, by decide⟩) :=
  tStep_ord 6 tFrame_6
    (transDig ⟨18, by decide⟩) (transDig ⟨19, by decide⟩)
    (transDig ⟨20, by decide⟩) (transDig ⟨21, by decide⟩)
    ⟨19, by decide⟩ (by have hst : stageOf 6 = (.equality, 1) := rfl; rw [hst, tScript_equality_1])
    tFrameBytes_6 (tr_input_trans ⟨19, by decide⟩)
    (tr_lookup_trans ⟨19, by decide⟩)
    (tr_lookup_trans ⟨20, by decide⟩)
    (tr_lookup_trans ⟨21, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem tStep_7 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨21, by decide⟩) 7 = some (transDig ⟨24, by decide⟩) :=
  tStep_ord 7 tFrame_7
    (transDig ⟨21, by decide⟩) (transDig ⟨22, by decide⟩)
    (transDig ⟨23, by decide⟩) (transDig ⟨24, by decide⟩)
    ⟨22, by decide⟩ (by have hst : stageOf 7 = (.equality, 2) := rfl; rw [hst, tScript_equality_2])
    tFrameBytes_7 (tr_input_trans ⟨22, by decide⟩)
    (tr_lookup_trans ⟨22, by decide⟩)
    (tr_lookup_trans ⟨23, by decide⟩)
    (tr_lookup_trans ⟨24, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem tStep_8 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨24, by decide⟩) 8 = some (transDig ⟨27, by decide⟩) :=
  tStep_ord 8 tFrame_8
    (transDig ⟨24, by decide⟩) (transDig ⟨25, by decide⟩)
    (transDig ⟨26, by decide⟩) (transDig ⟨27, by decide⟩)
    ⟨25, by decide⟩ (by have hst : stageOf 8 = (.equality, 3) := rfl; rw [hst, tScript_equality_3])
    tFrameBytes_8 (tr_input_trans ⟨25, by decide⟩)
    (tr_lookup_trans ⟨25, by decide⟩)
    (tr_lookup_trans ⟨26, by decide⟩)
    (tr_lookup_trans ⟨27, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem tStep_9 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨27, by decide⟩) 9 = some (transDig ⟨30, by decide⟩) :=
  tStep_ord 9 tFrame_9
    (transDig ⟨27, by decide⟩) (transDig ⟨28, by decide⟩)
    (transDig ⟨29, by decide⟩) (transDig ⟨30, by decide⟩)
    ⟨28, by decide⟩ (by have hst : stageOf 9 = (.equality, 4) := rfl; rw [hst, tScript_equality_4])
    tFrameBytes_9 (tr_input_trans ⟨28, by decide⟩)
    (tr_lookup_trans ⟨28, by decide⟩)
    (tr_lookup_trans ⟨29, by decide⟩)
    (tr_lookup_trans ⟨30, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem tStep_10 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨30, by decide⟩) 10 = some (transDig ⟨33, by decide⟩) :=
  tStep_ord 10 tFrame_10
    (transDig ⟨30, by decide⟩) (transDig ⟨31, by decide⟩)
    (transDig ⟨32, by decide⟩) (transDig ⟨33, by decide⟩)
    ⟨31, by decide⟩ (by have hst : stageOf 10 = (.equality, 5) := rfl; rw [hst, tScript_equality_5])
    tFrameBytes_10 (tr_input_trans ⟨31, by decide⟩)
    (tr_lookup_trans ⟨31, by decide⟩)
    (tr_lookup_trans ⟨32, by decide⟩)
    (tr_lookup_trans ⟨33, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem tStep_11 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨33, by decide⟩) 11 = some (transDig ⟨36, by decide⟩) :=
  tStep_ord 11 tFrame_11
    (transDig ⟨33, by decide⟩) (transDig ⟨34, by decide⟩)
    (transDig ⟨35, by decide⟩) (transDig ⟨36, by decide⟩)
    ⟨34, by decide⟩ (by have hst : stageOf 11 = (.equality, 6) := rfl; rw [hst, tScript_equality_6])
    tFrameBytes_11 (tr_input_trans ⟨34, by decide⟩)
    (tr_lookup_trans ⟨34, by decide⟩)
    (tr_lookup_trans ⟨35, by decide⟩)
    (tr_lookup_trans ⟨36, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem tStep_12 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨36, by decide⟩) 12 = some (transDig ⟨39, by decide⟩) :=
  tStep_ord 12 tFrame_12
    (transDig ⟨36, by decide⟩) (transDig ⟨37, by decide⟩)
    (transDig ⟨38, by decide⟩) (transDig ⟨39, by decide⟩)
    ⟨37, by decide⟩ (by have hst : stageOf 12 = (.equality, 7) := rfl; rw [hst, tScript_equality_7])
    tFrameBytes_12 (tr_input_trans ⟨37, by decide⟩)
    (tr_lookup_trans ⟨37, by decide⟩)
    (tr_lookup_trans ⟨38, by decide⟩)
    (tr_lookup_trans ⟨39, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem tStep_13 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨39, by decide⟩) 13 = some (transDig ⟨42, by decide⟩) :=
  tStep_ord 13 tFrame_13
    (transDig ⟨39, by decide⟩) (transDig ⟨40, by decide⟩)
    (transDig ⟨41, by decide⟩) (transDig ⟨42, by decide⟩)
    ⟨40, by decide⟩ (by have hst : stageOf 13 = (.equality, 8) := rfl; rw [hst, tScript_equality_8])
    tFrameBytes_13 (tr_input_trans ⟨40, by decide⟩)
    (tr_lookup_trans ⟨40, by decide⟩)
    (tr_lookup_trans ⟨41, by decide⟩)
    (tr_lookup_trans ⟨42, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem tStep_14 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨42, by decide⟩) 14 = some (transDig ⟨45, by decide⟩) :=
  tStep_ord 14 tFrame_14
    (transDig ⟨42, by decide⟩) (transDig ⟨43, by decide⟩)
    (transDig ⟨44, by decide⟩) (transDig ⟨45, by decide⟩)
    ⟨43, by decide⟩ (by have hst : stageOf 14 = (.equality, 9) := rfl; rw [hst, tScript_equality_9])
    tFrameBytes_14 (tr_input_trans ⟨43, by decide⟩)
    (tr_lookup_trans ⟨43, by decide⟩)
    (tr_lookup_trans ⟨44, by decide⟩)
    (tr_lookup_trans ⟨45, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem tStep_15 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨45, by decide⟩) 15 = some (transDig ⟨48, by decide⟩) :=
  tStep_ord 15 tFrame_15
    (transDig ⟨45, by decide⟩) (transDig ⟨46, by decide⟩)
    (transDig ⟨47, by decide⟩) (transDig ⟨48, by decide⟩)
    ⟨46, by decide⟩ (by have hst : stageOf 15 = (.mu, 0) := rfl; rw [hst, tScript_mu_0])
    tFrameBytes_15 (tr_input_trans ⟨46, by decide⟩)
    (tr_lookup_trans ⟨46, by decide⟩)
    (tr_lookup_trans ⟨47, by decide⟩)
    (tr_lookup_trans ⟨48, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem tStep_16 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨48, by decide⟩) 16 = some (transDig ⟨51, by decide⟩) :=
  tStep_ord 16 tFrame_16
    (transDig ⟨48, by decide⟩) (transDig ⟨49, by decide⟩)
    (transDig ⟨50, by decide⟩) (transDig ⟨51, by decide⟩)
    ⟨49, by decide⟩ (by have hst : stageOf 16 = (.eta, 0) := rfl; rw [hst, tScript_eta_0])
    tFrameBytes_16 (tr_input_trans ⟨49, by decide⟩)
    (tr_lookup_trans ⟨49, by decide⟩)
    (tr_lookup_trans ⟨50, by decide⟩)
    (tr_lookup_trans ⟨51, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem tStep_17 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨51, by decide⟩) 17 = some (transDig ⟨54, by decide⟩) :=
  tStep_ord 17 tFrame_17
    (transDig ⟨51, by decide⟩) (transDig ⟨52, by decide⟩)
    (transDig ⟨53, by decide⟩) (transDig ⟨54, by decide⟩)
    ⟨52, by decide⟩ (by have hst : stageOf 17 = (.masked, 0) := rfl; rw [hst, tScript_masked_0])
    tFrameBytes_17 (tr_input_trans ⟨52, by decide⟩)
    (tr_lookup_trans ⟨52, by decide⟩)
    (tr_lookup_trans ⟨53, by decide⟩)
    (tr_lookup_trans ⟨54, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem tStep_18 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨54, by decide⟩) 18 = some (transDig ⟨57, by decide⟩) :=
  tStep_ord 18 tFrame_18
    (transDig ⟨54, by decide⟩) (transDig ⟨55, by decide⟩)
    (transDig ⟨56, by decide⟩) (transDig ⟨57, by decide⟩)
    ⟨55, by decide⟩ (by have hst : stageOf 18 = (.masked, 1) := rfl; rw [hst, tScript_masked_1])
    tFrameBytes_18 (tr_input_trans ⟨55, by decide⟩)
    (tr_lookup_trans ⟨55, by decide⟩)
    (tr_lookup_trans ⟨56, by decide⟩)
    (tr_lookup_trans ⟨57, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem tStep_19 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨57, by decide⟩) 19 = some (transDig ⟨60, by decide⟩) :=
  tStep_ord 19 tFrame_19
    (transDig ⟨57, by decide⟩) (transDig ⟨58, by decide⟩)
    (transDig ⟨59, by decide⟩) (transDig ⟨60, by decide⟩)
    ⟨58, by decide⟩ (by have hst : stageOf 19 = (.masked, 2) := rfl; rw [hst, tScript_masked_2])
    tFrameBytes_19 (tr_input_trans ⟨58, by decide⟩)
    (tr_lookup_trans ⟨58, by decide⟩)
    (tr_lookup_trans ⟨59, by decide⟩)
    (tr_lookup_trans ⟨60, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem tStep_20 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨60, by decide⟩) 20 = some (transDig ⟨63, by decide⟩) :=
  tStep_ord 20 tFrame_20
    (transDig ⟨60, by decide⟩) (transDig ⟨61, by decide⟩)
    (transDig ⟨62, by decide⟩) (transDig ⟨63, by decide⟩)
    ⟨61, by decide⟩ (by have hst : stageOf 20 = (.masked, 3) := rfl; rw [hst, tScript_masked_3])
    tFrameBytes_20 (tr_input_trans ⟨61, by decide⟩)
    (tr_lookup_trans ⟨61, by decide⟩)
    (tr_lookup_trans ⟨62, by decide⟩)
    (tr_lookup_trans ⟨63, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem tStep_21 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨63, by decide⟩) 21 = some (transDig ⟨66, by decide⟩) :=
  tStep_ord 21 tFrame_21
    (transDig ⟨63, by decide⟩) (transDig ⟨64, by decide⟩)
    (transDig ⟨65, by decide⟩) (transDig ⟨66, by decide⟩)
    ⟨64, by decide⟩ (by have hst : stageOf 21 = (.masked, 4) := rfl; rw [hst, tScript_masked_4])
    tFrameBytes_21 (tr_input_trans ⟨64, by decide⟩)
    (tr_lookup_trans ⟨64, by decide⟩)
    (tr_lookup_trans ⟨65, by decide⟩)
    (tr_lookup_trans ⟨66, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem tStep_22 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨66, by decide⟩) 22 = some (transDig ⟨69, by decide⟩) :=
  tStep_ord 22 tFrame_22
    (transDig ⟨66, by decide⟩) (transDig ⟨67, by decide⟩)
    (transDig ⟨68, by decide⟩) (transDig ⟨69, by decide⟩)
    ⟨67, by decide⟩ (by have hst : stageOf 22 = (.masked, 5) := rfl; rw [hst, tScript_masked_5])
    tFrameBytes_22 (tr_input_trans ⟨67, by decide⟩)
    (tr_lookup_trans ⟨67, by decide⟩)
    (tr_lookup_trans ⟨68, by decide⟩)
    (tr_lookup_trans ⟨69, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem tStep_23 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨69, by decide⟩) 23 = some (transDig ⟨72, by decide⟩) :=
  tStep_ord 23 tFrame_23
    (transDig ⟨69, by decide⟩) (transDig ⟨70, by decide⟩)
    (transDig ⟨71, by decide⟩) (transDig ⟨72, by decide⟩)
    ⟨70, by decide⟩ (by have hst : stageOf 23 = (.masked, 6) := rfl; rw [hst, tScript_masked_6])
    tFrameBytes_23 (tr_input_trans ⟨70, by decide⟩)
    (tr_lookup_trans ⟨70, by decide⟩)
    (tr_lookup_trans ⟨71, by decide⟩)
    (tr_lookup_trans ⟨72, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem tStep_24 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨72, by decide⟩) 24 = some (transDig ⟨75, by decide⟩) :=
  tStep_ord 24 tFrame_24
    (transDig ⟨72, by decide⟩) (transDig ⟨73, by decide⟩)
    (transDig ⟨74, by decide⟩) (transDig ⟨75, by decide⟩)
    ⟨73, by decide⟩ (by have hst : stageOf 24 = (.masked, 7) := rfl; rw [hst, tScript_masked_7])
    tFrameBytes_24 (tr_input_trans ⟨73, by decide⟩)
    (tr_lookup_trans ⟨73, by decide⟩)
    (tr_lookup_trans ⟨74, by decide⟩)
    (tr_lookup_trans ⟨75, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem tStep_25 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨75, by decide⟩) 25 = some (transDig ⟨78, by decide⟩) :=
  tStep_ord 25 tFrame_25
    (transDig ⟨75, by decide⟩) (transDig ⟨76, by decide⟩)
    (transDig ⟨77, by decide⟩) (transDig ⟨78, by decide⟩)
    ⟨76, by decide⟩ (by have hst : stageOf 25 = (.masked, 8) := rfl; rw [hst, tScript_masked_8])
    tFrameBytes_25 (tr_input_trans ⟨76, by decide⟩)
    (tr_lookup_trans ⟨76, by decide⟩)
    (tr_lookup_trans ⟨77, by decide⟩)
    (tr_lookup_trans ⟨78, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem tStep_26 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨78, by decide⟩) 26 = some (transDig ⟨81, by decide⟩) :=
  tStep_ord 26 tFrame_26
    (transDig ⟨78, by decide⟩) (transDig ⟨79, by decide⟩)
    (transDig ⟨80, by decide⟩) (transDig ⟨81, by decide⟩)
    ⟨79, by decide⟩ (by have hst : stageOf 26 = (.masked, 9) := rfl; rw [hst, tScript_masked_9])
    tFrameBytes_26 (tr_input_trans ⟨79, by decide⟩)
    (tr_lookup_trans ⟨79, by decide⟩)
    (tr_lookup_trans ⟨80, by decide⟩)
    (tr_lookup_trans ⟨81, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem tStep_27 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨81, by decide⟩) 27 = some (transDig ⟨87, by decide⟩) :=
  tStep_27_aux tFrame_27 (transDig ⟨81, by decide⟩) (transDig ⟨82, by decide⟩)
    (transDig ⟨86, by decide⟩) (transDig ⟨87, by decide⟩)
    ⟨82, by decide⟩ (by rw [tScript_ood_0]) tFrameBytes_27
    (tr_input_trans ⟨82, by decide⟩) (tr_lookup_trans ⟨82, by decide⟩)
    (by
      intro i n hn
      have hn0 : n = 0 := by omega
      subst hn0
      fin_cases i
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨83, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨84, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨85, by decide⟩))
    (tr_lookup_trans ⟨86, by decide⟩) (tr_lookup_trans ⟨87, by decide⟩)

private theorem tStep_30 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨87, by decide⟩) 30 = some (transDig ⟨147, by decide⟩) :=
  tStep_30_aux tFrame_30 (transDig ⟨87, by decide⟩) (transDig ⟨88, by decide⟩)
    (transDig ⟨147, by decide⟩)
    ⟨88, by decide⟩ (by rw [tScript_affineBatch_0]) tFrameBytes_30
    (tr_input_trans ⟨88, by decide⟩) (tr_lookup_trans ⟨88, by decide⟩)
    (by
      intro ⟨iv, hiv⟩ ⟨jv, hjv⟩; dsimp only; interval_cases iv <;> interval_cases jv
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨89, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨90, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨91, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨92, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨93, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨94, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨95, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨96, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨97, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨98, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨99, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨100, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨101, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨102, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨103, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨104, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨105, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨106, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨107, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨108, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨109, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨110, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨111, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨112, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨113, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨114, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨115, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨116, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨117, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨118, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨119, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨120, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨121, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨122, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨123, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨124, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨125, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨126, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨127, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨128, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨129, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨130, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨131, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨132, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨133, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨134, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨135, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨136, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨137, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨138, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨139, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨140, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨141, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨142, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨143, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨144, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨145, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨146, by decide⟩))
    (tr_lookup_trans ⟨147, by decide⟩)

private theorem tStep_31 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨147, by decide⟩) 31 = some (transDig ⟨150, by decide⟩) :=
  tStep_ord 31 tFrame_31
    (transDig ⟨147, by decide⟩) (transDig ⟨148, by decide⟩)
    (transDig ⟨149, by decide⟩) (transDig ⟨150, by decide⟩)
    ⟨148, by decide⟩ (by have hst : stageOf 31 = (.kappa, 0) := rfl; rw [hst, tScript_kappa_0])
    tFrameBytes_31 (tr_input_trans ⟨148, by decide⟩)
    (tr_lookup_trans ⟨148, by decide⟩)
    (tr_lookup_trans ⟨149, by decide⟩)
    (tr_lookup_trans ⟨150, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem tStep_32 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨150, by decide⟩) 32 = some (transDig ⟨154, by decide⟩) :=
  tStep_3233_aux 32 (by decide) tFrame_32 (transDig ⟨150, by decide⟩) (transDig ⟨151, by decide⟩)
    (transDig ⟨154, by decide⟩)
    ⟨151, by decide⟩ (by have hst : stageOf 32 = (.fold₀, 0) := rfl; rw [hst, tScript_fold₀_0]) tFrameBytes_32
    (tr_input_trans ⟨151, by decide⟩) (tr_lookup_trans ⟨151, by decide⟩)
    (by
      intro j; fin_cases j
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨152, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨153, by decide⟩))
    (tr_lookup_trans ⟨154, by decide⟩)

private theorem tStep_33 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨154, by decide⟩) 33 = some (transDig ⟨158, by decide⟩) :=
  tStep_3233_aux 33 (by decide) tFrame_33 (transDig ⟨154, by decide⟩) (transDig ⟨155, by decide⟩)
    (transDig ⟨158, by decide⟩)
    ⟨155, by decide⟩ (by have hst : stageOf 33 = (.fold₁, 0) := rfl; rw [hst, tScript_fold₁_0]) tFrameBytes_33
    (tr_input_trans ⟨155, by decide⟩) (tr_lookup_trans ⟨155, by decide⟩)
    (by
      intro j; fin_cases j
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨156, by decide⟩)
      · unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨157, by decide⟩))
    (tr_lookup_trans ⟨158, by decide⟩)

private theorem tStep_34 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨158, by decide⟩) 34 = some (transDig ⟨165, by decide⟩) := by
  unfold Sequential.step
  rw [tFrameBytes_34]
  dsimp only [Option.bind_eq_bind, Option.bind_some]
  have hst : stageOf 34 = (.queries, 0) := rfl
  rw [hst, tScript_queries_0]
  dsimp only
  have hin : input tr (⟨159, by decide⟩ : Fin 2535) = octets (transDig ⟨158, by decide⟩) ++ tFrame_34 :=
    tr_input_trans ⟨159, by decide⟩
  have hlk : tr.lookup (octets (transDig ⟨158, by decide⟩) ++ tFrame_34) = some (transDig ⟨159, by decide⟩) :=
    tr_lookup_trans ⟨159, by decide⟩
  rw [hin]
  simp only [guard, ↓reduceIte, pure, Option.bind_some, hlk]
  unfold squeezeRow
  rw [ite_eq_left rfl]
  dsimp only
  have hp0 : presentHash tr (transDig ⟨159, by decide⟩) [1] = true := by
    unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨160, by decide⟩)
  have ha0 : advance tr (transDig ⟨159, by decide⟩) [2] = some (transDig ⟨161, by decide⟩) :=
    tr_lookup_trans ⟨161, by decide⟩
  have hp1 : presentHash tr (transDig ⟨161, by decide⟩) [1] = true := by
    unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨162, by decide⟩)
  have ha1 : advance tr (transDig ⟨161, by decide⟩) [2] = some (transDig ⟨163, by decide⟩) :=
    tr_lookup_trans ⟨163, by decide⟩
  have hp2 : presentHash tr (transDig ⟨163, by decide⟩) [1] = true := by
    unfold presentHash; exact congrArg Option.isSome (tr_lookup_trans ⟨164, by decide⟩)
  have ha2 : advance tr (transDig ⟨163, by decide⟩) [2] = some (transDig ⟨165, by decide⟩) :=
    tr_lookup_trans ⟨165, by decide⟩
  simp only [scanBlocks, hp0, ha0, hp1, ha1, hp2, ha2, guard, ↓reduceIte, pure, Option.bind_eq_bind, Option.bind_some]

private theorem tStep_35 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨165, by decide⟩) 35 = some (transDig ⟨168, by decide⟩) :=
  tStep_ord 35 tFrame_35
    (transDig ⟨165, by decide⟩) (transDig ⟨166, by decide⟩)
    (transDig ⟨167, by decide⟩) (transDig ⟨168, by decide⟩)
    ⟨166, by decide⟩ (by have hst : stageOf 35 = (.residual, 0) := rfl; rw [hst, tScript_residual_0])
    tFrameBytes_35 (tr_input_trans ⟨166, by decide⟩)
    (tr_lookup_trans ⟨166, by decide⟩)
    (tr_lookup_trans ⟨167, by decide⟩)
    (tr_lookup_trans ⟨168, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem tStep_49 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨168, by decide⟩) 49 = some (transDig ⟨171, by decide⟩) :=
  tStep_ord 49 tFrame_49
    (transDig ⟨168, by decide⟩) (transDig ⟨169, by decide⟩)
    (transDig ⟨170, by decide⟩) (transDig ⟨171, by decide⟩)
    ⟨169, by decide⟩ (by have hst : stageOf 49 = (.finalBatch, 0) := rfl; rw [hst, tScript_finalBatch_0])
    tFrameBytes_49 (tr_input_trans ⟨169, by decide⟩)
    (tr_lookup_trans ⟨169, by decide⟩)
    (tr_lookup_trans ⟨170, by decide⟩)
    (tr_lookup_trans ⟨171, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem tStep_50 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨171, by decide⟩) 50 = some (transDig ⟨174, by decide⟩) :=
  tStep_ord 50 tFrame_50
    (transDig ⟨171, by decide⟩) (transDig ⟨172, by decide⟩)
    (transDig ⟨173, by decide⟩) (transDig ⟨174, by decide⟩)
    ⟨172, by decide⟩ (by have hst : stageOf 50 = (.finalRounds, 0) := rfl; rw [hst, tScript_finalRounds_0])
    tFrameBytes_50 (tr_input_trans ⟨172, by decide⟩)
    (tr_lookup_trans ⟨172, by decide⟩)
    (tr_lookup_trans ⟨173, by decide⟩)
    (tr_lookup_trans ⟨174, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem tStep_51 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨174, by decide⟩) 51 = some (transDig ⟨177, by decide⟩) :=
  tStep_ord 51 tFrame_51
    (transDig ⟨174, by decide⟩) (transDig ⟨175, by decide⟩)
    (transDig ⟨176, by decide⟩) (transDig ⟨177, by decide⟩)
    ⟨175, by decide⟩ (by have hst : stageOf 51 = (.finalRounds, 1) := rfl; rw [hst, tScript_finalRounds_1])
    tFrameBytes_51 (tr_input_trans ⟨175, by decide⟩)
    (tr_lookup_trans ⟨175, by decide⟩)
    (tr_lookup_trans ⟨176, by decide⟩)
    (tr_lookup_trans ⟨177, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem tStep_52 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨177, by decide⟩) 52 = some (transDig ⟨180, by decide⟩) :=
  tStep_ord 52 tFrame_52
    (transDig ⟨177, by decide⟩) (transDig ⟨178, by decide⟩)
    (transDig ⟨179, by decide⟩) (transDig ⟨180, by decide⟩)
    ⟨178, by decide⟩ (by have hst : stageOf 52 = (.finalRounds, 2) := rfl; rw [hst, tScript_finalRounds_2])
    tFrameBytes_52 (tr_input_trans ⟨178, by decide⟩)
    (tr_lookup_trans ⟨178, by decide⟩)
    (tr_lookup_trans ⟨179, by decide⟩)
    (tr_lookup_trans ⟨180, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem tStep_53 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨180, by decide⟩) 53 = some (transDig ⟨183, by decide⟩) :=
  tStep_ord 53 tFrame_53
    (transDig ⟨180, by decide⟩) (transDig ⟨181, by decide⟩)
    (transDig ⟨182, by decide⟩) (transDig ⟨183, by decide⟩)
    ⟨181, by decide⟩ (by have hst : stageOf 53 = (.finalRounds, 3) := rfl; rw [hst, tScript_finalRounds_3])
    tFrameBytes_53 (tr_input_trans ⟨181, by decide⟩)
    (tr_lookup_trans ⟨181, by decide⟩)
    (tr_lookup_trans ⟨182, by decide⟩)
    (tr_lookup_trans ⟨183, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem tStep_54 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨183, by decide⟩) 54 = some (transDig ⟨186, by decide⟩) :=
  tStep_ord 54 tFrame_54
    (transDig ⟨183, by decide⟩) (transDig ⟨184, by decide⟩)
    (transDig ⟨185, by decide⟩) (transDig ⟨186, by decide⟩)
    ⟨184, by decide⟩ (by have hst : stageOf 54 = (.finalRounds, 4) := rfl; rw [hst, tScript_finalRounds_4])
    tFrameBytes_54 (tr_input_trans ⟨184, by decide⟩)
    (tr_lookup_trans ⟨184, by decide⟩)
    (tr_lookup_trans ⟨185, by decide⟩)
    (tr_lookup_trans ⟨186, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem tStep_55 :
    Sequential.step tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (transDig ⟨186, by decide⟩) 55 = some (transDig ⟨189, by decide⟩) :=
  tStep_ord 55 tFrame_55
    (transDig ⟨186, by decide⟩) (transDig ⟨187, by decide⟩)
    (transDig ⟨188, by decide⟩) (transDig ⟨189, by decide⟩)
    ⟨187, by decide⟩ (by have hst : stageOf 55 = (.finalRounds, 5) := rfl; rw [hst, tScript_finalRounds_5])
    tFrameBytes_55 (tr_input_trans ⟨187, by decide⟩)
    (tr_lookup_trans ⟨187, by decide⟩)
    (tr_lookup_trans ⟨188, by decide⟩)
    (tr_lookup_trans ⟨189, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem tParseProof_of_steps (x claims pubBytes : Bytes) (r1 init fin : RO.Digest)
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

theorem tParseProof :
    parseProof tr (Run.script tRecorded) tProof transferClaims ⟨fun _ => 0, 2⟩
      (Run.publicBytes transferPay transferEnv) = some (transDig ⟨189, by decide⟩) := by
  rw [transfer_publicBytes_eq]
  refine tParseProof_of_steps tProof transferClaims V2Model.D1Route.Linked.transferStatement.data tRoot1
    (transDig ⟨0, by decide⟩) (transDig ⟨189, by decide⟩)
    ⟨0, by decide⟩ (Run.script tRecorded) ⟨fun _ => 0, 2⟩
    V2Model.D1Route.Linked.transferStatement.size tFormat tRoot1_slice
    (by rw [tScript_copy_0]) (tr_input_trans ⟨0, by decide⟩)
    (tr_lookup_trans ⟨0, by decide⟩) ?_
  have hrows : Sequential.rows = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 32, 33, 34, 35, 49, 50, 51, 52, 53, 54, 55] := by decide
  rw [hrows]
  refine tFoldlM_cons _ _ _ _ _ _ tStep_0 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_1 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_2 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_3 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_4 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_5 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_6 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_7 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_8 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_9 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_10 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_11 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_12 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_13 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_14 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_15 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_16 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_17 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_18 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_19 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_20 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_21 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_22 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_23 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_24 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_25 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_26 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_27 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_30 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_31 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_32 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_33 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_34 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_35 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_49 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_50 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_51 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_52 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_53 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_54 ?_
  refine tFoldlM_cons _ _ _ _ _ _ tStep_55 ?_
  rfl

#print axioms tRecorded
#print axioms tParseProof
end V2Model.D1Replay
