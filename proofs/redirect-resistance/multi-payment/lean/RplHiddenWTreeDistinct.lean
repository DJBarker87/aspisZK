import RplTreeOrder
import RplTaskCarrier
import RplAttemptFiniteReadback
import RplHiddenWFiberCore
import SimFreshBound

/-! Tree-address distinctness and `RPL` patch/task freshness under `seedLaw wallet`
(JOB gm-hidden2).
Proves:
(1) `rpl_patch_and_tasks_fresh`: for any fixed list `R : List Bytes` and `NonceAtom wallet`,
    the probability under `seedLaw wallet` that any of the 120 `RPL` patch addresses
    (115 transcript + 2 head + 3 `topPatches old`) or any `treeTasks pub` address
    evaluated on `old = finiteReader C (tape j).tr` lands in `R` is at most
    `R.length * epsPProved`.
(2) `treeTasks_nodup_seedLaw_bound`: under `seedLaw wallet`, the probability that
    for some attempt `j : Fin 8`, `((List.dedup (treeTasks pub)).map (·.address old))`
    is not `Nodup` is at most `(8 * 1188 * 1188 : ℚ) / (Fintype.card State : ℚ)`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
namespace ManySpend.RplHiddenW
open Classical
open scoped BigOperators
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX PTOP.ComposeFactor33P
open PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate62
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisRR.Repaired AspisRR.Fixed
open HonestCall HonestCall.Rev2
open ManySpend.PublicProvider ManySpend.PublicSampler ManySpend.PublicCampaign
open ManySpend.FiniteLaw ManySpend.Rpl ManySpend.SimFresh
open ManySpend.RplHidden.Core ManySpend.RplHiddenW.Core

attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-instance] Subtype.instDecidableEq
attribute [local irreducible] PModel.offset publicTRPositions

/-! ### 1. Address injectivity and separation -/

theorem nodeAddress_inj_left {l1 r1 l2 r2 : State}
    (h : nodeAddress l1 r1 = nodeAddress l2 r2) : l1 = l2 := by
  have h1 := congrArg (fun a => stateAt56 a parentLeftOff56) h
  simpa only [parent_left_read56] using h1

theorem saltedLeafAddress_inj_salt {t1 t2 : Fin 256} {p1 p2 : Bytes} {s1 s2 : State}
    (h : saltedLeafAddress t1 p1 s1 = saltedLeafAddress t2 p2 s2) :
    s1 = s2 := by
  have h1 := congrArg (fun a => stateAt56 a (a.length - 32)) h
  simpa only [leaf_tail] using h1

theorem saltedLeafAddress_ne_nodeAddress (t : Fin 256) (p : Bytes) (s l r : State) :
    saltedLeafAddress t p s ≠ nodeAddress l r := by
  intro h
  have h1 := congrArg List.head? h
  simp [saltedLeafAddress, AspisR1.BinMerkle32Leaf.leafInput, nodeAddress] at h1

/-! ### 2. Explicit slot membership for left children, root children, and leaf salts -/

theorem offset_zero_eq : PModel.offset 18 0 = 0 := by
  unfold PModel.offset; rfl

theorem treeSlot_eq0 (l pos : Nat) :
    treeSlot 0 l pos = (.prefixTranscript, PModel.offset 18 l + pos) := by
  simp only [treeSlot, rootValueSlots, treeHeightX, List.getD, Fin.val_zero,
    List.getElem?_cons_zero, Option.getD_some]
  congr 1; omega

theorem treeSlot_eq1 (l pos : Nat) :
    treeSlot 1 l pos = (.prefixTranscript, (2 * 2^18 + 6) + (PModel.offset 18 l + pos)) := by
  simp only [treeSlot, rootValueSlots, treeHeightX, List.getD, Fin.val_one,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  congr 1; omega

theorem treeSlot_eq2 (l pos : Nat) :
    treeSlot 2 l pos = (.opening, (10 + 2 * 2^18) + (PModel.offset 18 l + pos)) := by
  simp only [treeSlot, rootValueSlots, treeHeightX, List.getD, Fin.val_two,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  congr 1; omega

def saltSlot (t : Fin 3) (pos : Nat) : Block33 × Nat :=
  if t = 0 then (.c1Salts, 2 * pos + 1)
  else if t = 1 then (.c2Salts, 2 * pos + 1)
  else (.opening, 10 + (2 * pos + 1))

theorem saltSlot_inj {t1 t2 : Fin 3} {p1 p2 : Nat}
    (h : saltSlot t1 p1 = saltSlot t2 p2) : t1 = t2 ∧ p1 = p2 := by
  fin_cases t1 <;> fin_cases t2 <;> simp [saltSlot] at h
  · exact ⟨rfl, by omega⟩
  · exact ⟨rfl, by omega⟩
  · exact ⟨rfl, by omega⟩

theorem saltSlot_mem_full (qs : List Nat) (i : Fin 22) (t : Fin 3) :
    saltSlot t (if t = 2 then qs.getD i.val 0 / 4 else qs.getD i.val 0) ∈ fullPublicationSlots qs := by
  obtain ⟨m1, m2, m3⟩ := mem_qsalt (qs.getD i.val 0)
  fin_cases t
  · exact query_slot qs i _ (by simpa [saltSlot] using m1)
  · exact query_slot qs i _ (by simpa [saltSlot] using m2)
  · exact query_slot qs i _ (by simpa [saltSlot] using m3)

theorem path_node_mem_full (qs : List Nat) (i : Fin 22) (t : Fin 3) (l : Nat) (hl : l < treeHeightX) :
    treeSlot t l ((if t = 2 then qs.getD i.val 0 / 4 else qs.getD i.val 0) / 2^l) ∈
      fullPublicationSlots qs := by
  cases l with
  | zero =>
    have hq := query_slot qs i
    fin_cases t <;> dsimp only
    · rw [show (⟨0, by omega⟩ : Fin 3) = 0 from rfl, treeSlot_eq0, offset_zero_eq]
      exact hq _ (mem_q1 _ _ (by simpa only [Fin.reduceEq, ite_false, Nat.pow_zero, Nat.div_one, Nat.zero_add] using mem_path_head .prefixTranscript 0 (qs.getD i.val 0)))
    · rw [show (⟨1, by omega⟩ : Fin 3) = 1 from rfl, treeSlot_eq1, offset_zero_eq]
      exact hq _ (mem_q2 _ _ (by simpa only [Fin.reduceEq, ite_false, Nat.pow_zero, Nat.div_one, Nat.zero_add] using mem_path_head .prefixTranscript (2*2^18+6) (qs.getD i.val 0)))
    · rw [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, treeSlot_eq2, offset_zero_eq]
      exact hq _ (mem_q3 _ _ (by simpa only [ite_true, Nat.pow_zero, Nat.div_one, Nat.zero_add] using mem_path_head .opening (10+2*2^18) (qs.getD i.val 0 / 4)))
  | succ j =>
    exact query_parent_mem qs i t j (by omega)

theorem path_sib_mem_full (qs : List Nat) (i : Fin 22) (t : Fin 3) (l : Nat) (hl : l < treeHeightX) :
    treeSlot t l (siblingIndex8 ((if t = 2 then qs.getD i.val 0 / 4 else qs.getD i.val 0) / 2^l)) ∈
      fullPublicationSlots qs := by
  have hl' : l ∈ List.range 18 := List.mem_range.mpr (by simpa [treeHeightX] using hl)
  have hq := query_slot qs i
  fin_cases t <;> dsimp only
  · rw [show (⟨0, by omega⟩ : Fin 3) = 0 from rfl, treeSlot_eq0]
    exact hq _ (mem_q1 _ _ (by simpa only [Fin.reduceEq, ite_false, Nat.zero_add] using mem_path_sib .prefixTranscript 0 (qs.getD i.val 0) l hl'))
  · rw [show (⟨1, by omega⟩ : Fin 3) = 1 from rfl, treeSlot_eq1]
    exact hq _ (mem_q2 _ _ (by simpa only [Fin.reduceEq, ite_false] using mem_path_sib .prefixTranscript (2*2^18+6) (qs.getD i.val 0) l hl'))
  · rw [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, treeSlot_eq2]
    exact hq _ (mem_q3 _ _ (by simpa only [ite_true] using mem_path_sib .opening (10+2*2^18) (qs.getD i.val 0 / 4) l hl'))

theorem left_child_mem_full (qs : List Nat) (i : Fin 22) (t : Fin 3) (l : Nat) (hl : l < treeHeightX) :
    let p := if t = 2 then qs.getD i.val 0 / 4 else qs.getD i.val 0
    treeSlot t l (2 * (p / 2^(l + 1))) ∈ fullPublicationSlots qs := by
  intro p
  have hdiv : p / 2^(l + 1) = (p / 2^l) / 2 := by
    rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  rw [hdiv]
  by_cases he : (p / 2^l) % 2 = 0
  · have heq : 2 * ((p / 2^l) / 2) = p / 2^l := by omega
    rw [heq]
    exact path_node_mem_full qs i t l hl
  · have heq : 2 * ((p / 2^l) / 2) = siblingIndex8 (p / 2^l) := by
      unfold siblingIndex8; simp [he]; omega
    rw [heq]
    exact path_sib_mem_full qs i t l hl

theorem root_left_mem_full (qs : List Nat) (h0 : qs.getD 0 0 < 2^18) (t : Fin 3) :
    treeSlot t (treeHeightX - 1) 0 ∈ fullPublicationSlots qs := by
  have h := left_child_mem_full qs ⟨0, by omega⟩ t (treeHeightX - 1) (by simp [treeHeightX])
  dsimp only at h
  have hlt : (if t = 2 then qs.getD 0 0 / 4 else qs.getD 0 0) < 2^18 := by
    split_ifs
    · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h0
    · exact h0
  have hzero : (if t = 2 then qs.getD 0 0 / 4 else qs.getD 0 0) / 2^(treeHeightX - 1 + 1) = 0 := by
    have hpow : treeHeightX - 1 + 1 = 18 := by simp [treeHeightX]
    rw [hpow]
    exact Nat.div_eq_of_lt hlt
  rw [hzero, Nat.mul_zero] at h
  exact h

/-! ### 3. Key-slot map for `treeTasks` and tree-address distinctness bound -/

abbrev TaskIdx := Fin 22 × Fin 3 × Fin 18

def keySlotRaw (qs : List Nat) (u : TaskIdx) : Block33 × Nat :=
  let i := u.1
  let t := u.2.1
  let l := u.2.2.val
  let p := if t = 2 then qs.getD i.val 0 / 4 else qs.getD i.val 0
  if l = 0 then saltSlot t p
  else treeSlot t (l - 1) (2 * (p / 2^l))

theorem keySlotRaw_mem (qs : List Nat) (u : TaskIdx) :
    keySlotRaw qs u ∈ publicTRPositions qs := by
  have hfull : keySlotRaw qs u ∈ fullPublicationSlots qs := by
    unfold keySlotRaw
    dsimp only
    by_cases hl : u.2.2.val = 0
    · rw [if_pos hl]
      exact saltSlot_mem_full qs u.1 u.2.1
    · rw [if_neg hl]
      have hlt : u.2.2.val - 1 < treeHeightX := by
        have := u.2.2.isLt; simp [treeHeightX]; omega
      have hsucc : u.2.2.val - 1 + 1 = u.2.2.val := by omega
      have h := left_child_mem_full qs u.1 u.2.1 (u.2.2.val - 1) hlt
      dsimp only at h
      rw [hsucc] at h
      exact h
  unfold publicTRPositions
  exact List.mem_toFinset.mpr hfull

def keySlot (qs : List Nat) (u : TaskIdx) : PublicTR qs :=
  ⟨keySlotRaw qs u, keySlotRaw_mem qs u⟩

theorem width_double_lt (m q : Nat) (hm : m < treeHeightX) (hq : q < PModel.width treeHeightX (m + 1)) :
    2 * q < PModel.width treeHeightX m := by
  simp only [PModel.width, treeHeightX] at hq ⊢
  have hexp : 18 - m = (18 - (m + 1)) + 1 := by simp [treeHeightX] at hm; omega
  rw [hexp, Nat.pow_succ]
  omega

theorem treeSlot_left_inj (t1 t2 : Fin 3) (m1 m2 q1 q2 : Nat)
    (hm1 : m1 < treeHeightX - 1) (hm2 : m2 < treeHeightX - 1)
    (hq1 : q1 < PModel.width treeHeightX (m1 + 1)) (hq2 : q2 < PModel.width treeHeightX (m2 + 1))
    (hsame : treeSlot t1 m1 (2 * q1) = treeSlot t2 m2 (2 * q2)) :
    t1 = t2 ∧ m1 = m2 ∧ q1 = q2 := by
  have hw1 : 2 * q1 < PModel.width treeHeightX m1 := width_double_lt m1 q1 (by omega) hq1
  have hw2 : 2 * q2 < PModel.width treeHeightX m2 := width_double_lt m2 q2 (by omega) hq2
  have hm : m1 = m2 := treeSlot_levels_eq t1 t2 m1 m2 (2 * q1) (2 * q2) (by omega) (by omega) hw1 hw2 hsame
  subst hm
  have ht : t1 = t2 := by
    by_contra hne
    have hm1_le : m1 ≤ 18 := by simp [treeHeightX] at hm1; omega
    have hw1' : 2 * q1 < PModel.width 18 m1 := by simpa [treeHeightX] using hw1
    have hw2' : 2 * q2 < PModel.width 18 m1 := by simpa [treeHeightX] using hw2
    have b1 := PTOP.ComposeReadback49cP.offset_lt49 m1 (2 * q1) hm1_le hw1'
    have b2 := PTOP.ComposeReadback49cP.offset_lt49 m1 (2 * q2) hm1_le hw2'
    have count := PTOP.ComposeSeparation36sP.height18_count36s
    fin_cases t1 <;> fin_cases t2 <;> simp [treeSlot, rootValueSlots, treeHeightX] at hne hsame <;> omega
  subst ht
  have hpos := (treeSlot_level_eq t1 m1 m1 (2 * q1) (2 * q2) hw1 hw2 hsame).2
  exact ⟨rfl, rfl, by omega⟩

theorem task_mem_keySlot {F E : Type} [Field F] [Field E]
    (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (qs : List Nat) (trv : PublicTR qs → State) (Dd : Full F E 10 64 22) :
    let old := finiteReader (publicTRPositions qs) trv
    let pub := pubOf50 g rep ext qs old Dd
    ∀ a ∈ treeTasks pub,
      ∃ u : TaskIdx,
        (match a with
         | .leaf s _ _ salt =>
             u.2.2.val = 0 ∧
             s = treeSlot u.2.1 0 (if u.2.1 = 2 then qs.getD u.1.val 0 / 4 else qs.getD u.1.val 0) ∧
             salt = trv (keySlot qs u)
         | .node s left _ =>
             u.2.2.val ≠ 0 ∧
             s = treeSlot u.2.1 u.2.2.val ((if u.2.1 = 2 then qs.getD u.1.val 0 / 4 else qs.getD u.1.val 0) / 2^u.2.2.val) ∧
             left = (keySlot qs u).val) := by
  intro old pub a ha
  unfold treeTasks at ha
  rw [List.mem_append] at ha
  rcases ha with hl | hn
  · unfold leafTasks at hl
    rw [List.mem_flatMap] at hl
    obtain ⟨q, hq, ht⟩ := hl
    rw [List.mem_map] at ht
    obtain ⟨t, _, rfl⟩ := ht
    simp only [pub, pubOf50, openingsOf50] at hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    refine ⟨(i, t, ⟨0, by omega⟩), rfl, ?_, ?_⟩
    · fin_cases t <;> rfl
    · have hmem := keySlotRaw_mem qs (i, t, ⟨0, by omega⟩)
      fin_cases t <;> dsimp only
      · change old .c1Salts (2 * qs.getD i.val 0 + 1) = trv (keySlot qs (i, 0, ⟨0, by omega⟩))
        have hkey : (keySlot qs (i, 0, ⟨0, by omega⟩)).val = (.c1Salts, 2 * qs.getD i.val 0 + 1) := rfl
        have hmem0 : (.c1Salts, 2 * qs.getD i.val 0 + 1) ∈ publicTRPositions qs := hkey ▸ (keySlot qs (i, 0, ⟨0, by omega⟩)).2
        simp only [old, finiteReader, dif_pos hmem0]
        exact congrArg trv (Subtype.ext hkey.symm)
      · change old .c2Salts (2 * qs.getD i.val 0 + 1) = trv (keySlot qs (i, 1, ⟨0, by omega⟩))
        have hkey : (keySlot qs (i, 1, ⟨0, by omega⟩)).val = (.c2Salts, 2 * qs.getD i.val 0 + 1) := rfl
        have hmem1 : (.c2Salts, 2 * qs.getD i.val 0 + 1) ∈ publicTRPositions qs := hkey ▸ (keySlot qs (i, 1, ⟨0, by omega⟩)).2
        simp only [old, finiteReader, dif_pos hmem1]
        exact congrArg trv (Subtype.ext hkey.symm)
      · change old .opening (10 + (2 * (qs.getD i.val 0 / 4) + 1)) = trv (keySlot qs (i, 2, ⟨0, by omega⟩))
        have hkey : (keySlot qs (i, 2, ⟨0, by omega⟩)).val = (.opening, 10 + (2 * (qs.getD i.val 0 / 4) + 1)) := rfl
        have hmem2 : (.opening, 10 + (2 * (qs.getD i.val 0 / 4) + 1)) ∈ publicTRPositions qs := hkey ▸ (keySlot qs (i, 2, ⟨0, by omega⟩)).2
        simp only [old, finiteReader, dif_pos hmem2]
        exact congrArg trv (Subtype.ext hkey.symm)
  · rw [List.mem_flatMap] at hn
    obtain ⟨l, hl, ha'⟩ := hn
    rw [List.mem_range] at hl
    unfold levelTasks at ha'
    rw [List.mem_flatMap] at ha'
    obtain ⟨q, hq, ht⟩ := ha'
    rw [List.mem_map] at ht
    obtain ⟨t, _, rfl⟩ := ht
    simp only [pub, pubOf50, openingsOf50] at hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    have hl1 : l + 1 < 18 := by simp [treeHeightX] at hl; omega
    refine ⟨(i, t, ⟨l + 1, hl1⟩), Nat.succ_ne_zero l, ?_, ?_⟩
    · fin_cases t <;> rfl
    · fin_cases t <;> rfl

theorem div_pow_lt_width (p l : Nat) (hp : p < 2^18) (hl : l ≤ 18) :
    p / 2^l < PModel.width treeHeightX l := by
  simp only [PModel.width, treeHeightX]
  apply Nat.div_lt_of_lt_mul
  rw [← Nat.pow_add]
  have hadd : l + (18 - l) = 18 := by omega
  rw [hadd]
  exact hp

theorem nodup_fail_implies_keySlot_collision {F E : Type} [Field F] [Field E]
    (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (qs : List Nat) (hqs : ∀ i : Fin 22, qs.getD i.val 0 < 2^18)
    (trv : PublicTR qs → State) (Dd : Full F E 10 64 22)
    (hcoh : TargetCoherent (treeTasks (pubOf50 g rep ext qs (finiteReader (publicTRPositions qs) trv) Dd)))
    (hfail : ¬ ((List.dedup (treeTasks (pubOf50 g rep ext qs (finiteReader (publicTRPositions qs) trv) Dd))).map
      (fun a => a.address (finiteReader (publicTRPositions qs) trv))).Nodup) :
    ∃ u v : TaskIdx, keySlot qs u ≠ keySlot qs v ∧ trv (keySlot qs u) = trv (keySlot qs v) := by
  let old := finiteReader (publicTRPositions qs) trv
  let pub := pubOf50 g rep ext qs old Dd
  have hnd : (List.dedup (treeTasks pub)).Nodup := List.nodup_dedup _
  have hnotinj : ¬ Set.InjOn (fun a : Task => a.address old) {a | a ∈ List.dedup (treeTasks pub)} := by
    intro hinj
    exact hfail ((List.nodup_map_iff_inj_on hnd).2 hinj)
  simp only [Set.InjOn, Set.mem_setOf_eq, not_forall] at hnotinj
  obtain ⟨a, ha, b, hb, hab_addr, hab_ne⟩ := hnotinj
  have ha' : a ∈ treeTasks pub := List.mem_dedup.mp ha
  have hb' : b ∈ treeTasks pub := List.mem_dedup.mp hb
  have htarget_ne : a.target ≠ b.target := fun ht => hab_ne (hcoh a ha' b hb' ht)
  obtain ⟨u, hu⟩ := task_mem_keySlot g rep ext qs trv Dd a ha'
  obtain ⟨v, hv⟩ := task_mem_keySlot g rep ext qs trv Dd b hb'
  cases a with
  | leaf sa ta pa salta =>
    cases b with
    | leaf sb tb pb saltb =>
      obtain ⟨hu0, hsa, hsalta⟩ := hu
      obtain ⟨hv0, hsb, hsaltb⟩ := hv
      have hsalt_eq : salta = saltb := saltedLeafAddress_inj_salt hab_addr
      refine ⟨u, v, ?_, hsalta.symm.trans (hsalt_eq.trans hsaltb)⟩
      intro hkeq
      have hraw : keySlotRaw qs u = keySlotRaw qs v := congrArg Subtype.val hkeq
      simp only [keySlotRaw, hu0, hv0, ite_true] at hraw
      obtain ⟨hteq, hpeq⟩ := saltSlot_inj hraw
      apply htarget_ne
      change sa = sb
      rw [hsa, hsb, hpeq, hteq]
    | node sb lb rb =>
      exact (saltedLeafAddress_ne_nodeAddress ta pa salta (old lb.1 lb.2) (old rb.1 rb.2) hab_addr).elim
  | node sa la ra =>
    cases b with
    | leaf sb tb pb saltb =>
      exact (saltedLeafAddress_ne_nodeAddress tb pb saltb (old la.1 la.2) (old ra.1 ra.2) hab_addr.symm).elim
    | node sb lb rb =>
      obtain ⟨hu0, hsa, hla⟩ := hu
      obtain ⟨hv0, hsb, hlb⟩ := hv
      have hleft_eq : old la.1 la.2 = old lb.1 lb.2 := nodeAddress_inj_left hab_addr
      have hla_val : old la.1 la.2 = trv (keySlot qs u) := by
        have hmem := (keySlot qs u).2
        rw [hla]; simp only [old, finiteReader, dif_pos hmem]
      have hlb_val : old lb.1 lb.2 = trv (keySlot qs v) := by
        have hmem := (keySlot qs v).2
        rw [hlb]; simp only [old, finiteReader, dif_pos hmem]
      refine ⟨u, v, ?_, hla_val.symm.trans (hleft_eq.trans hlb_val)⟩
      intro hkeq
      have hraw : keySlotRaw qs u = keySlotRaw qs v := congrArg Subtype.val hkeq
      simp only [keySlotRaw, hu0, hv0, ite_false] at hraw
      have hqu1 : (if u.2.1 = 2 then qs.getD u.1.val 0 / 4 else qs.getD u.1.val 0) < 2^18 := by
        split_ifs
        · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hqs u.1)
        · exact hqs u.1
      have hqv1 : (if v.2.1 = 2 then qs.getD v.1.val 0 / 4 else qs.getD v.1.val 0) < 2^18 := by
        split_ifs
        · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hqs v.1)
        · exact hqs v.1
      have hu_lt : u.2.2.val - 1 < treeHeightX - 1 := by have := u.2.2.isLt; simp [treeHeightX]; omega
      have hv_lt : v.2.2.val - 1 < treeHeightX - 1 := by have := v.2.2.isLt; simp [treeHeightX]; omega
      have hu_s : u.2.2.val - 1 + 1 = u.2.2.val := by omega
      have hv_s : v.2.2.val - 1 + 1 = v.2.2.val := by omega
      have hw1 : (if u.2.1 = 2 then qs.getD u.1.val 0 / 4 else qs.getD u.1.val 0) / 2^u.2.2.val <
          PModel.width treeHeightX (u.2.2.val - 1 + 1) := by
        rw [hu_s]; exact div_pow_lt_width _ _ hqu1 (by have := u.2.2.isLt; omega)
      have hw2 : (if v.2.1 = 2 then qs.getD v.1.val 0 / 4 else qs.getD v.1.val 0) / 2^v.2.2.val <
          PModel.width treeHeightX (v.2.2.val - 1 + 1) := by
        rw [hv_s]; exact div_pow_lt_width _ _ hqv1 (by have := v.2.2.isLt; omega)
      obtain ⟨hteq, hmeq, hqeq⟩ := treeSlot_left_inj u.2.1 v.2.1 (u.2.2.val - 1) (v.2.2.val - 1)
        _ _ hu_lt hv_lt hw1 hw2 hraw
      have hleq : u.2.2.val = v.2.2.val := by omega
      apply htarget_ne
      change sa = sb
      rw [hsa, hsb, hqeq, hteq, hleq]

theorem keySlot_collision_avg_bound (qs : List Nat) :
    avg (fun trv : PublicTR qs → State =>
      ind (∃ u v : TaskIdx, keySlot qs u ≠ keySlot qs v ∧ trv (keySlot qs u) = trv (keySlot qs v))) ≤
      ((1188 * 1188 : Nat) : ℚ) / (Fintype.card State : ℚ) := by
  have hpt : ∀ trv : PublicTR qs → State,
      ind (∃ u v : TaskIdx, keySlot qs u ≠ keySlot qs v ∧ trv (keySlot qs u) = trv (keySlot qs v)) ≤
      ∑ p : TaskIdx × TaskIdx, ind (keySlot qs p.1 ≠ keySlot qs p.2 ∧ trv (keySlot qs p.1) = trv (keySlot qs p.2)) := by
    intro trv
    by_cases hE : ∃ u v : TaskIdx, keySlot qs u ≠ keySlot qs v ∧ trv (keySlot qs u) = trv (keySlot qs v)
    · obtain ⟨u, v, hne, heq⟩ := hE
      have h1 : ind (∃ u v : TaskIdx, keySlot qs u ≠ keySlot qs v ∧ trv (keySlot qs u) = trv (keySlot qs v)) = 1 := by
        unfold ind; rw [if_pos ⟨u, v, hne, heq⟩]
      rw [h1]
      have hle := Finset.single_le_sum (f := fun p : TaskIdx × TaskIdx =>
          ind (keySlot qs p.1 ≠ keySlot qs p.2 ∧ trv (keySlot qs p.1) = trv (keySlot qs p.2)))
        (fun _ _ => ManySpend.RplHidden.Core.ind_nonneg _) (Finset.mem_univ (u, v))
      have h1' : ind (keySlot qs u ≠ keySlot qs v ∧ trv (keySlot qs u) = trv (keySlot qs v)) = 1 := by
        unfold ind; rw [if_pos ⟨hne, heq⟩]
      linarith
    · have h0 : ind (∃ u v : TaskIdx, keySlot qs u ≠ keySlot qs v ∧ trv (keySlot qs u) = trv (keySlot qs v)) = 0 := by
        unfold ind; rw [if_neg hE]
      rw [h0]
      exact Finset.sum_nonneg (fun _ _ => ManySpend.RplHidden.Core.ind_nonneg _)
  have havg_mono : avg (fun trv : PublicTR qs → State =>
        ind (∃ u v : TaskIdx, keySlot qs u ≠ keySlot qs v ∧ trv (keySlot qs u) = trv (keySlot qs v))) ≤
      avg (fun trv : PublicTR qs → State =>
        ∑ p : TaskIdx × TaskIdx, ind (keySlot qs p.1 ≠ keySlot qs p.2 ∧ trv (keySlot qs p.1) = trv (keySlot qs p.2))) := by
    unfold avg
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Finset.sum_le_sum (fun trv _ => hpt trv)
  have hswap : avg (fun trv : PublicTR qs → State =>
        ∑ p : TaskIdx × TaskIdx, ind (keySlot qs p.1 ≠ keySlot qs p.2 ∧ trv (keySlot qs p.1) = trv (keySlot qs p.2))) =
      ∑ p : TaskIdx × TaskIdx, avg (fun trv : PublicTR qs → State =>
        ind (keySlot qs p.1 ≠ keySlot qs p.2 ∧ trv (keySlot qs p.1) = trv (keySlot qs p.2))) := by
    unfold avg
    rw [Finset.sum_comm, Finset.sum_div]
  have hpair : ∀ p : TaskIdx × TaskIdx,
      avg (fun trv : PublicTR qs → State =>
        ind (keySlot qs p.1 ≠ keySlot qs p.2 ∧ trv (keySlot qs p.1) = trv (keySlot qs p.2))) ≤
      (1 : ℚ) / (Fintype.card State : ℚ) := by
    intro p
    by_cases hne : keySlot qs p.1 ≠ keySlot qs p.2
    · have heq : (fun trv : PublicTR qs → State =>
          ind (keySlot qs p.1 ≠ keySlot qs p.2 ∧ trv (keySlot qs p.1) = trv (keySlot qs p.2))) =
          (fun trv : PublicTR qs → State => ind (trv (keySlot qs p.1) = trv (keySlot qs p.2))) := by
        funext trv; simp [ind, hne]
      rw [heq]
      exact avg_pair_eq_le (keySlot qs p.1) (keySlot qs p.2) hne
    · have h0 : (fun trv : PublicTR qs → State =>
          ind (keySlot qs p.1 ≠ keySlot qs p.2 ∧ trv (keySlot qs p.1) = trv (keySlot qs p.2))) = fun _ => 0 := by
        funext trv; simp [ind, hne]
      rw [h0]
      unfold avg; simp
  have hsum_le : (∑ p : TaskIdx × TaskIdx, avg (fun trv : PublicTR qs → State =>
        ind (keySlot qs p.1 ≠ keySlot qs p.2 ∧ trv (keySlot qs p.1) = trv (keySlot qs p.2)))) ≤
      ∑ _p : TaskIdx × TaskIdx, (1 : ℚ) / (Fintype.card State : ℚ) :=
    Finset.sum_le_sum (fun p _ => hpair p)
  have hcard : Fintype.card (TaskIdx × TaskIdx) = 1188 * 1188 := by
    simp only [TaskIdx, Fintype.card_prod, Fintype.card_fin]
  have hconst : (∑ _p : TaskIdx × TaskIdx, (1 : ℚ) / (Fintype.card State : ℚ)) =
      ((1188 * 1188 : Nat) : ℚ) / (Fintype.card State : ℚ) := by
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_one_div]
  linarith

private theorem list_sum_le_const_w {α : Type*} (L : List α) (f : α → ℚ) (c : ℚ)
    (h : ∀ x ∈ L, f x ≤ c) : (L.map f).sum ≤ L.length * c := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have ha := h a List.mem_cons_self
    have hr := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    linarith

section SeedLevel
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

/-- Under `seedLaw wallet`, the probability that any of the 8 attempts has a
duplicate address in `(treeTasks pub).dedup` is at most `8 * 1188^2 / |State|`. -/
theorem treeTasks_nodup_seedLaw_bound (wallet : HonestCall.Law PC50) :
    expectation (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet)
      (fun seed => indicator (∃ j : Fin PTOP.CallLawPivot.K,
        let tc := publicTCReader (seed.publicTape j).tc
        let qs := (decodePublic40 tc).queries
        let old := finiteReader (publicTRPositions qs) (seed.publicTape j).tr
        let pub := pubOf50 g (canonicalRep22 base words tower) ext qs old
          (seedFieldsFull pivot g base words tower ext terminal queryPoint foldPoint
            (seed.publicTape j).tc (seed.publicTape j).fields)
        ¬ ((List.dedup (treeTasks pub)).map (fun a => a.address old)).Nodup)) ≤
      ((8 * 1188 * 1188 : Nat) : ℚ) / (Fintype.card State : ℚ) := by
  let SL := seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet
  have hsingle : ∀ s : AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint,
      let tc := publicTCReader s.tc
      let qs := (decodePublic40 tc).queries
      let old := finiteReader (publicTRPositions qs) s.tr
      let pub := pubOf50 g (canonicalRep22 base words tower) ext qs old
        (seedFieldsFull pivot g base words tower ext terminal queryPoint foldPoint s.tc s.fields)
      indicator (¬ ((List.dedup (treeTasks pub)).map (fun a => a.address old)).Nodup) ≤
        ind (∃ u v : TaskIdx, keySlot qs u ≠ keySlot qs v ∧ s.tr (keySlot qs u) = s.tr (keySlot qs v)) := by
    intro s tc qs old pub
    have hqs : ∀ i : Fin 22, qs.getD i.val 0 < 2^18 := fun i => decoded_query_bounds tc i.val
    have hb : OpeningPositionsBounded pub := pubOf_positions_bounded g base words tower ext qs old _ hqs
    have hc : TargetCoherent (treeTasks pub) :=
      treeTasks_targetCoherent pub hb
        (sampled_pub_leaves_coherent pivot g base words tower ext terminal queryPoint foldPoint tc old s.fields)
    unfold indicator ind
    by_cases hfail : ¬ ((List.dedup (treeTasks pub)).map (fun a => a.address old)).Nodup
    · rw [if_pos hfail, if_pos (nodup_fail_implies_keySlot_collision g (canonicalRep22 base words tower) ext qs hqs s.tr _ hc hfail)]
    · rw [if_neg hfail]; split_ifs <;> norm_num
  let fBad : AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint → ℚ :=
    fun s =>
      let tc := publicTCReader s.tc
      let qs := (decodePublic40 tc).queries
      let old := finiteReader (publicTRPositions qs) s.tr
      let pub := pubOf50 g (canonicalRep22 base words tower) ext qs old
        (seedFieldsFull pivot g base words tower ext terminal queryPoint foldPoint s.tc s.fields)
      indicator (¬ ((List.dedup (treeTasks pub)).map (fun a => a.address old)).Nodup)
  have hseed : seedExpect pivot g base words layout tower ext terminal queryPoint foldPoint fBad ≤
      ((1188 * 1188 : Nat) : ℚ) / (Fintype.card State : ℚ) := by
    unfold seedExpect dependentExpect
    have hstep1 : ∀ t : ReplayTC → State,
        average (fun r : PublicTR (decodePublic40 (publicTCReader t)).queries → State =>
          average (fun j : JointSeed pivot g base words layout tower =>
            average (fun f : FieldSeed pivot g base words tower ext terminal queryPoint foldPoint t =>
              let s : AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint := ⟨t, r, j, f⟩
              let tc := publicTCReader s.tc
              let qs := (decodePublic40 tc).queries
              let old := finiteReader (publicTRPositions qs) s.tr
              let pub := pubOf50 g (canonicalRep22 base words tower) ext qs old
                (seedFieldsFull pivot g base words tower ext terminal queryPoint foldPoint s.tc s.fields)
              indicator (¬ ((List.dedup (treeTasks pub)).map (fun a => a.address old)).Nodup)))) ≤
        ((1188 * 1188 : Nat) : ℚ) / (Fintype.card State : ℚ) := by
      intro t
      letI : Nonempty (FieldSeed pivot g base words tower ext terminal queryPoint foldPoint t) :=
        (PTOP.ComposeSupportW.supportT_nonemptyW pivot base terminal
          (fun _ : Unit => publicIssued g (canonicalRep22 base words tower) ext queryPoint foldPoint
            (publicTCReader t)) ()).to_subtype
      let qs := (decodePublic40 (publicTCReader t)).queries
      have hle_r : ∀ r : PublicTR qs → State,
          average (fun j : JointSeed pivot g base words layout tower =>
            average (fun f : FieldSeed pivot g base words tower ext terminal queryPoint foldPoint t =>
              let s : AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint := ⟨t, r, j, f⟩
              let tc := publicTCReader s.tc
              let old := finiteReader (publicTRPositions qs) s.tr
              let pub := pubOf50 g (canonicalRep22 base words tower) ext qs old
                (seedFieldsFull pivot g base words tower ext terminal queryPoint foldPoint s.tc s.fields)
              indicator (¬ ((List.dedup (treeTasks pub)).map (fun a => a.address old)).Nodup))) ≤
          ind (∃ u v : TaskIdx, keySlot qs u ≠ keySlot qs v ∧ r (keySlot qs u) = r (keySlot qs v)) := by
        intro r
        have h1 : ∀ j, average (fun f : FieldSeed pivot g base words tower ext terminal queryPoint foldPoint t =>
            let s : AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint := ⟨t, r, j, f⟩
            let tc := publicTCReader s.tc
            let old := finiteReader (publicTRPositions qs) s.tr
            let pub := pubOf50 g (canonicalRep22 base words tower) ext qs old
              (seedFieldsFull pivot g base words tower ext terminal queryPoint foldPoint s.tc s.fields)
            indicator (¬ ((List.dedup (treeTasks pub)).map (fun a => a.address old)).Nodup)) ≤
            ind (∃ u v : TaskIdx, keySlot qs u ≠ keySlot qs v ∧ r (keySlot qs u) = r (keySlot qs v)) := by
          intro j
          calc average _ ≤ average (fun _ : FieldSeed pivot g base words tower ext terminal queryPoint foldPoint t =>
                ind (∃ u v : TaskIdx, keySlot qs u ≠ keySlot qs v ∧ r (keySlot qs u) = r (keySlot qs v))) := by
                unfold average; apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
                exact Finset.sum_le_sum (fun f _ => hsingle ⟨t, r, j, f⟩)
            _ = _ := by
                unfold average
                have hc : (Fintype.card (FieldSeed pivot g base words tower ext terminal queryPoint foldPoint t) : ℚ) ≠ 0 := by
                  exact_mod_cast Fintype.card_ne_zero
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hc]
        calc average _ ≤ average (fun _ : JointSeed pivot g base words layout tower =>
              ind (∃ u v : TaskIdx, keySlot qs u ≠ keySlot qs v ∧ r (keySlot qs u) = r (keySlot qs v))) := by
              unfold average; apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
              exact Finset.sum_le_sum (fun j _ => h1 j)
          _ = _ := by
              unfold average
              have hc : (Fintype.card (JointSeed pivot g base words layout tower) : ℚ) ≠ 0 := by
                exact_mod_cast Fintype.card_ne_zero
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hc]
      calc average _ ≤ average (fun r : PublicTR qs → State =>
            ind (∃ u v : TaskIdx, keySlot qs u ≠ keySlot qs v ∧ r (keySlot qs u) = r (keySlot qs v))) := by
            unfold average; apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
            exact Finset.sum_le_sum (fun r _ => hle_r r)
        _ ≤ ((1188 * 1188 : Nat) : ℚ) / (Fintype.card State : ℚ) := keySlot_collision_avg_bound qs
    calc average _ ≤ average (fun _ : ReplayTC → State => ((1188 * 1188 : Nat) : ℚ) / (Fintype.card State : ℚ)) := by
          unfold average; apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          exact Finset.sum_le_sum (fun t _ => hstep1 t)
      _ = _ := by
          unfold average
          have hc : (Fintype.card (ReplayTC → State) : ℚ) ≠ 0 := by
            haveI : Nonempty (ReplayTC → State) := ⟨fun _ => 0⟩
            exact_mod_cast Fintype.card_ne_zero
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hc]
  have hpt : ∀ seed : S pivot g base words layout tower ext terminal queryPoint foldPoint,
      indicator (∃ j : Fin PTOP.CallLawPivot.K,
        let tc := publicTCReader (seed.publicTape j).tc
        let qs := (decodePublic40 tc).queries
        let old := finiteReader (publicTRPositions qs) (seed.publicTape j).tr
        let pub := pubOf50 g (canonicalRep22 base words tower) ext qs old
          (seedFieldsFull pivot g base words tower ext terminal queryPoint foldPoint
            (seed.publicTape j).tc (seed.publicTape j).fields)
        ¬ ((List.dedup (treeTasks pub)).map (fun a => a.address old)).Nodup) ≤
      ∑ j : Fin PTOP.CallLawPivot.K,
        let tc := publicTCReader (seed.publicTape j).tc
        let qs := (decodePublic40 tc).queries
        let old := finiteReader (publicTRPositions qs) (seed.publicTape j).tr
        let pub := pubOf50 g (canonicalRep22 base words tower) ext qs old
          (seedFieldsFull pivot g base words tower ext terminal queryPoint foldPoint
            (seed.publicTape j).tc (seed.publicTape j).fields)
        indicator (¬ ((List.dedup (treeTasks pub)).map (fun a => a.address old)).Nodup) := by
    intro seed
    simpa only [indicator, ind] using ind_exists_fin_le (fun j : Fin PTOP.CallLawPivot.K =>
      let tc := publicTCReader (seed.publicTape j).tc
      let qs := (decodePublic40 tc).queries
      let old := finiteReader (publicTRPositions qs) (seed.publicTape j).tr
      let pub := pubOf50 g (canonicalRep22 base words tower) ext qs old
        (seedFieldsFull pivot g base words tower ext terminal queryPoint foldPoint
          (seed.publicTape j).tc (seed.publicTape j).fields)
      ¬ ((List.dedup (treeTasks pub)).map (fun a => a.address old)).Nodup)
  have hmono := expectation_mono SL _ _ hpt
  have hfinset : ∀ (Tset : Finset (Fin PTOP.CallLawPivot.K))
      (f : Fin PTOP.CallLawPivot.K → S pivot g base words layout tower ext terminal queryPoint foldPoint → ℚ),
      expectation SL (fun seed => ∑ j ∈ Tset, f j seed) = ∑ j ∈ Tset, expectation SL (f j) := by
    intro Tset f
    induction Tset using Finset.induction_on with
    | empty => simp [expectation_const]
    | insert a s ha ih => simp only [Finset.sum_insert ha]; rw [ManySpend.FiniteLaw.expectation_add, ih]
  have hsum := hfinset Finset.univ (fun j seed =>
      let tc := publicTCReader (seed.publicTape j).tc
      let qs := (decodePublic40 tc).queries
      let old := finiteReader (publicTRPositions qs) (seed.publicTape j).tr
      let pub := pubOf50 g (canonicalRep22 base words tower) ext qs old
        (seedFieldsFull pivot g base words tower ext terminal queryPoint foldPoint
          (seed.publicTape j).tc (seed.publicTape j).fields)
      indicator (¬ ((List.dedup (treeTasks pub)).map (fun a => a.address old)).Nodup))
  have hcoord : ∀ j : Fin PTOP.CallLawPivot.K,
      expectation SL (fun seed => fBad (seed.publicTape j)) ≤
      ((1188 * 1188 : Nat) : ℚ) / (Fintype.card State : ℚ) := by
    intro j
    rw [seedLaw_expectation]
    have ht := tapeExpect_coord _ (seedExpect_const pivot g base words layout tower ext terminal queryPoint foldPoint)
      PTOP.CallLawPivot.K j fBad
    have hinner : (fun _ : PC50 => expectation wallet (fun _ : PC50 =>
        tapeExpect (seedExpect pivot g base words layout tower ext terminal queryPoint foldPoint)
          PTOP.CallLawPivot.K (fun tape => fBad (tape j)))) =
        (fun _ : PC50 => seedExpect pivot g base words layout tower ext terminal queryPoint foldPoint fBad) := by
      funext _; rw [ht, expectation_const]
    rw [hinner, expectation_const]
    exact hseed
  have hle_sum : (∑ j : Fin PTOP.CallLawPivot.K,
      expectation SL (fun seed => fBad (seed.publicTape j))) ≤
      ∑ _j : Fin PTOP.CallLawPivot.K, ((1188 * 1188 : Nat) : ℚ) / (Fintype.card State : ℚ) :=
    Finset.sum_le_sum (fun j _ => hcoord j)
  have heval : (∑ _j : Fin PTOP.CallLawPivot.K, ((1188 * 1188 : Nat) : ℚ) / (Fintype.card State : ℚ)) =
      ((8 * 1188 * 1188 : Nat) : ℚ) / (Fintype.card State : ℚ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [PTOP.CallLawPivot.K]
    push_cast; ring
  linarith

/-! ### 4. Cover of all 120 `RPL` patch addresses and `treeTasks` addresses -/

theorem rpl_patch_and_tasks_covered (v : PublicView) (pc : PC50) (dig : State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (hdraw : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id tape = .inr (some (j, pub, replay))) :
    let tc := publicTCReader (tape j).tc
    let qs := (decodePublic40 tc).queries
    let old := finiteReader (publicTRPositions qs) (tape j).tr
    ∀ a ∈ (transcriptLogX v.publicInput pub tc ++
           headReadsX v.publicInput v.variant dig (publicCoins pc j.val).1 old ++
           topPatches old).map Prod.fst ++
          (treeTasks pub).map (fun t => t.address old),
      Covered v.publicInput.pubBytes.length (publicCoins pc j.val).1
        (AttemptVals pivot g base words layout tower ext terminal queryPoint foldPoint (tape j)) a := by
  intro tc qs old a ha
  have hstep : attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id j.val (tape j) = .inr (some (pub, replay)) := by
    unfold callDraw callOutcome at hdraw
    cases ho : runRetry (attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 v pc dig id) retry31 PTOP.CallLawPivot.K 0 tape with
    | none => rw [ho] at hdraw; simp [modelOutput31] at hdraw
    | some r =>
      obtain ⟨i, out⟩ := r
      rw [ho] at hdraw
      have hs := runRetry_at _ _ _ _ _ i out ho
      rw [Nat.zero_add] at hs
      cases out with
      | inl tag => simp [modelOutput31] at hdraw
      | inr op =>
        cases op with
        | none => simp [modelOutput31] at hdraw
        | some o =>
          simp only [modelOutput31] at hdraw
          have hpair : (i, o) = (j, (pub, replay)) := by simpa using hdraw
          have hi : i = j := congrArg Prod.fst hpair
          have ho' : o = (pub, replay) := congrArg Prod.snd hpair
          subst hi ho'
          exact hs
  have hstep' := hstep
  unfold attemptDraw at hstep'
  obtain ⟨hacc, y, hy⟩ := render_published _ _ _ _ _ _ _ (pub, replay) hstep'
  have hpub := congrArg Prod.fst hy
  have hrep := congrArg Prod.snd hy
  dsimp only [publicPublication, publicPublish] at hpub hrep
  have hV : ∀ s ∈ fullPublicationSlots qs,
      AttemptVals pivot g base words layout tower ext terminal queryPoint foldPoint (tape j) (old s.1 s.2) := by
    intro s hs
    obtain ⟨c, hc⟩ := slot_value qs (tape j).tr s hs
    exact Or.inr ⟨c, hc⟩
  rw [List.mem_append] at ha
  rcases ha with hp | ht
  · rw [List.mem_map] at hp
    obtain ⟨z, hz, rfl⟩ := hp
    simp only [List.mem_append] at hz
    rcases hz with (hz | hz) | hz
    · have hz' : z ∈ replay := by
        rw [hrep]
        rw [hpub] at hz
        simp only [replayLogX, List.mem_append]
        exact Or.inl (Or.inl (Or.inl hz))
      exact attempt_cover pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 v pc dig j.val (tape j) (pub, replay) hstep z hz'
    · have hz' : z ∈ replay := by
        rw [hrep]
        simp only [replayLogX, List.mem_append]
        exact Or.inr hz
      exact attempt_cover pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 v pc dig j.val (tape j) (pub, replay) hstep z hz'
    · unfold topPatches at hz
      rw [List.mem_map] at hz
      obtain ⟨t, _, rfl⟩ := hz
      apply cov_left
      rw [parent_left_read56]
      exact hV _ (root_left_mem_full qs (decoded_query_bounds tc 0) t)
  · rw [List.mem_map] at ht
    obtain ⟨task, htask, rfl⟩ := ht
    rw [hpub] at htask
    obtain ⟨u, hu⟩ := task_mem_keySlot g (canonicalRep22 base words tower) ext qs (tape j).tr _ task htask
    cases task with
    | leaf s tag payload salt =>
      obtain ⟨_, _, hsalt⟩ := hu
      apply cov_tail
      rw [Task.address, leaf_tail, hsalt]
      exact Or.inr ⟨keySlot qs u, rfl⟩
    | node s left right =>
      obtain ⟨_, _, hleft⟩ := hu
      apply cov_left
      rw [Task.address, parent_left_read56, hleft]
      have hval : old (keySlot qs u).val.1 (keySlot qs u).val.2 = (tape j).tr (keySlot qs u) := by
        simp only [old, finiteReader, dif_pos (keySlot qs u).2]
      rw [hval]
      exact Or.inr ⟨keySlot qs u, rfl⟩

/-- Freshness of all 120 `RPL` patch addresses and all `treeTasks` addresses
against any fixed address list `R`, under `seedLaw wallet` with `NonceAtom wallet`. -/
theorem rpl_patch_and_tasks_fresh (wallet : HonestCall.Law PC50) (hN : NonceAtom wallet)
    (v : PublicView) (dig : State) (R : List Bytes) :
    expectation (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet)
      (fun seed => indicator (∃ j pub replay,
        callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 v seed.simCoins dig id seed.publicTape = .inr (some (j, pub, replay)) ∧
        let tc := publicTCReader (seed.publicTape j).tc
        let old := finiteReader (publicTRPositions (decodePublic40 tc).queries) (seed.publicTape j).tr
        ∃ a ∈ (transcriptLogX v.publicInput pub tc ++
               headReadsX v.publicInput v.variant dig (publicCoins seed.simCoins j.val).1 old ++
               topPatches old).map Prod.fst ++
              (treeTasks pub).map (fun t => t.address old),
          a ∈ R)) ≤ R.length * epsPProved := by
  let SL := seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet
  let P := v.publicInput.pubBytes.length
  let H := fun a (seed : S pivot g base words layout tower ext terminal queryPoint foldPoint) =>
    hitSum pivot g base words layout tower ext terminal queryPoint foldPoint P a seed.simCoins seed.publicTape
  have hpt : ∀ seed : S pivot g base words layout tower ext terminal queryPoint foldPoint,
      indicator (∃ j pub replay,
        callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 v seed.simCoins dig id seed.publicTape = .inr (some (j, pub, replay)) ∧
        let tc := publicTCReader (seed.publicTape j).tc
        let old := finiteReader (publicTRPositions (decodePublic40 tc).queries) (seed.publicTape j).tr
        ∃ a ∈ (transcriptLogX v.publicInput pub tc ++
               headReadsX v.publicInput v.variant dig (publicCoins seed.simCoins j.val).1 old ++
               topPatches old).map Prod.fst ++
              (treeTasks pub).map (fun t => t.address old),
          a ∈ R) ≤
      (R.map (fun a => H a seed)).sum := by
    intro seed
    have hnn : ∀ a ∈ R, 0 ≤ H a seed := fun a _ => hitSum_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _
    by_cases hE : ∃ j pub replay,
        callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 v seed.simCoins dig id seed.publicTape = .inr (some (j, pub, replay)) ∧
        let tc := publicTCReader (seed.publicTape j).tc
        let old := finiteReader (publicTRPositions (decodePublic40 tc).queries) (seed.publicTape j).tr
        ∃ a ∈ (transcriptLogX v.publicInput pub tc ++
               headReadsX v.publicInput v.variant dig (publicCoins seed.simCoins j.val).1 old ++
               topPatches old).map Prod.fst ++
              (treeTasks pub).map (fun t => t.address old),
          a ∈ R
    · rw [show indicator _ = 1 by unfold indicator; rw [if_pos hE]]
      obtain ⟨j, pub, replay, hdraw, a, ha, haR⟩ := hE
      have hcov := rpl_patch_and_tasks_covered pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 v seed.simCoins dig seed.publicTape j pub replay hdraw a ha
      have hhit := covered_hit pivot g base words layout tower ext terminal queryPoint foldPoint P a seed.simCoins seed.publicTape j hcov
      have hmem := mem_le_sum R (fun x => H x seed) hnn a haR
      linarith
    · rw [show indicator _ = 0 by unfold indicator; rw [if_neg hE]]
      exact List.sum_nonneg (by intro x hx; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; exact hnn a ha)
  have hnonce : ∀ (k : Fin PTOP.CallLawPivot.K) (w : State),
      expectation SL (fun seed => indicator (w = (publicCoins seed.simCoins k.val).1)) ≤ 1 / (2 : ℚ)^190 := by
    intro k w
    rw [seedLaw_sim pivot g base words layout tower ext terminal queryPoint foldPoint
      wallet (fun pc => indicator (w = (publicCoins pc k.val).1))]
    exact hN ⟨k.val % 8, Nat.mod_lt _ (by omega)⟩ w
  have hcoord : ∀ (k : Fin PTOP.CallLawPivot.K) (w : State),
      expectation SL (fun seed => indicator
        (AttemptVals pivot g base words layout tower ext terminal queryPoint foldPoint (seed.publicTape k) w)) ≤
        2677 / (Fintype.card State : ℚ) := by
    intro k w
    rw [seedLaw_expectation]
    simp only [tapeExpect_coord _ (seedExpect_const pivot g base words layout tower ext terminal queryPoint
      foldPoint) _ k (fun s => indicator
        (AttemptVals pivot g base words layout tower ext terminal queryPoint foldPoint s w)),
      expectation_const]
    exact seed_vals_bound pivot g base words layout tower ext terminal queryPoint foldPoint w
  have hH : ∀ a, expectation SL (H a) ≤ epsPProved := by
    intro a
    have hfinset : ∀ (Tset : Finset (Fin PTOP.CallLawPivot.K))
        (f : Fin PTOP.CallLawPivot.K → S pivot g base words layout tower ext terminal queryPoint foldPoint → ℚ),
        expectation SL (fun seed => ∑ j ∈ Tset, f j seed) = ∑ j ∈ Tset, expectation SL (f j) := by
      intro Tset f
      induction Tset using Finset.induction_on with
      | empty => simp [expectation_const]
      | insert x s hx ih => simp only [Finset.sum_insert hx]; rw [ManySpend.FiniteLaw.expectation_add, ih]
    have e : expectation SL (H a) = ∑ k : Fin PTOP.CallLawPivot.K,
        (((nonceWin P a).map (fun w => expectation SL (fun seed =>
            indicator (w = (publicCoins seed.simCoins k.val).1)))).sum +
         ((coordWin P a).map (fun w => expectation SL (fun seed => indicator
            (AttemptVals pivot g base words layout tower ext terminal queryPoint foldPoint (seed.publicTape k) w)))).sum) := by
      refine (hfinset Finset.univ _).trans ?_
      apply Finset.sum_congr rfl
      intro k _
      rw [ManySpend.FiniteLaw.expectation_add, expectation_list_sum, expectation_list_sum]
    rw [e]
    have hterm : ∀ k : Fin PTOP.CallLawPivot.K,
        ((nonceWin P a).map (fun w => expectation SL (fun seed =>
            indicator (w = (publicCoins seed.simCoins k.val).1)))).sum +
        ((coordWin P a).map (fun w => expectation SL (fun seed => indicator
            (AttemptVals pivot g base words layout tower ext terminal queryPoint foldPoint (seed.publicTape k) w)))).sum ≤
        2 / (2 : ℚ)^190 + 5 * (2677 / (Fintype.card State : ℚ)) := by
      intro k
      have hn : ((nonceWin P a).map (fun w => expectation SL (fun seed =>
            indicator (w = (publicCoins seed.simCoins k.val).1)))).sum ≤ 2 / (2 : ℚ)^190 := by
        have h1 := list_sum_le_const_w (nonceWin P a) _ (1 / (2 : ℚ)^190) (fun w _ => hnonce k w)
        rw [nonceWin_length] at h1; linarith
      have hc : ((coordWin P a).map (fun w => expectation SL (fun seed => indicator
            (AttemptVals pivot g base words layout tower ext terminal queryPoint foldPoint (seed.publicTape k) w)))).sum ≤
            5 * (2677 / (Fintype.card State : ℚ)) := by
        have h1 := list_sum_le_const_w (coordWin P a) _ (2677 / (Fintype.card State : ℚ)) (fun w _ => hcoord k w)
        rw [coordWin_length] at h1; linarith
      linarith
    have hsum_le : (∑ k : Fin PTOP.CallLawPivot.K,
        (((nonceWin P a).map (fun w => expectation SL (fun seed =>
            indicator (w = (publicCoins seed.simCoins k.val).1)))).sum +
         ((coordWin P a).map (fun w => expectation SL (fun seed => indicator
            (AttemptVals pivot g base words layout tower ext terminal queryPoint foldPoint (seed.publicTape k) w)))).sum)) ≤
        ∑ _k : Fin PTOP.CallLawPivot.K, (2 / (2 : ℚ)^190 + 5 * (2677 / (Fintype.card State : ℚ))) :=
      Finset.sum_le_sum (fun k _ => hterm k)
    have hconst : (∑ _k : Fin PTOP.CallLawPivot.K, (2 / (2 : ℚ)^190 + 5 * (2677 / (Fintype.card State : ℚ)))) = epsPProved := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [PTOP.CallLawPivot.K, epsPProved]
      norm_num
    linarith
  calc expectation SL _ ≤ expectation SL (fun seed => (R.map (fun a => H a seed)).sum) :=
        expectation_mono SL _ _ hpt
    _ = (R.map (fun a => expectation SL (H a))).sum := expectation_list_sum SL R H
    _ ≤ R.length * epsPProved := list_sum_le_const_w R (fun a => expectation SL (H a)) epsPProved (fun a _ => hH a)

end SeedLevel
end ManySpend.RplHiddenW
end

#print axioms ManySpend.RplHiddenW.treeTasks_nodup_seedLaw_bound
#print axioms ManySpend.RplHiddenW.rpl_patch_and_tasks_fresh
