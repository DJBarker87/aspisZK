import AspisRR211Term

/-! Round 211, item 3 (state invariants of the chain, one stage).

For a carrier point `x : XN N TT`, `StInv x z` is the invariant of the run state of the root-only chain
at the start of a stage: `RepInv` (call index and calls left), a start state, and, for a state after
its tree, the derivation entries of its history and its root: the entries of the salts of call `j`
and the root coordinate of the tree of call `j`.

* `cw_pres`: a log consistent with an oracle `K`, written into a table consistent with `K`, keeps every
  cached cell and holds every logged cell.
* `finG_tail`: the final stage ends with the reads of the verifier on its outcome.
* `ha_of_table`: the leaf addresses of the tree stage are the salt addresses of `x`.
* `tree_log_len_staged`: the tree log has addresses of 514 or 65 bytes.
* `midR_ready`, `midR_ready_info`: from a start state with `k + 1` calls to come, `midR` ends in a ready
  state with `k` calls to come, whose history holds the derivation entries of its call `j`.
* `privE_dang`: every private read of a stage from a state satisfying `StInv x` is a danger input of `x`.
No restriction on what the adversary submits or queries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round211
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round178 AspisRR.Round179 Round176.HashTree AspisRR.Round186
open AspisRR.Round191 AspisRR.Round195 AspisRR.Round196 AspisRR.Round197
open AspisRR.Round198 AspisRR.Round199 AspisRR.Round201 AspisRR.Round202 AspisRR.Round203
open AspisRR.Round207 AspisRR.Round208 AspisRR.Round209 AspisRR.Round210
attribute [local instance] Classical.propDecidable

/-- The root coordinate of a tree of height 18. -/
noncomputable def rootT (f : FullTree TT) : State := (show FullTree (.node TTl TTr) from f).2.2

/-- The root coordinate of the tree of call `c`. -/
noncomputable def ρx {N : Nat} (x : XN N TT) : Nat → State :=
  fun c => if h : c < N then rootT (x.2.2.2 ⟨c, h⟩) else 0

noncomputable def AfterInv {N : Nat} (x : XN N TT) : St → Prop
  | .after _ j _ _ _ hx tr =>
      ∃ hj : j < N, (∀ i : Fin KK, hx.table (deriveN (tapeOf (tauX x)) j i.val) =
          some (x.2.1 (⟨j, hj⟩, i))) ∧ tr.2 = rootT (x.2.2.2 ⟨j, hj⟩)
  | _ => True

noncomputable def StInv {N : Nat} (x : XN N TT) (z : St) : Prop :=
  RepInv N z ∧ z.isStart ∧ AfterInv x z

theorem cw_pres (K : Bytes → State) :
    ∀ (L : List (Bytes × State)) (t : Table Bytes State), (∀ e ∈ L, e.2 = K e.1) →
      (∀ a v, t a = some v → K a = v) →
      (∀ a v, t a = some v → Round167.cacheWrites L t a = some v) ∧
      (∀ e ∈ L, Round167.cacheWrites L t e.1 = some e.2)
  | [], t, _, _ => ⟨fun a v h => h, fun e he => absurd he (by simp)⟩
  | e0 :: L, t, hL, ht => by
    have ht' : ∀ a v, put t e0.1 e0.2 a = some v → K a = v := by
      intro a v h
      by_cases hae : a = e0.1
      · simp only [put, if_pos hae] at h
        rw [← Option.some.inj h, hae, hL e0 List.mem_cons_self]
      · simp only [put, if_neg hae] at h
        exact ht a v h
    obtain ⟨i1, i2⟩ := cw_pres K L (put t e0.1 e0.2)
      (fun e he => hL e (List.mem_cons_of_mem _ he)) ht'
    have hc : Round167.cacheWrites (e0 :: L) t = Round167.cacheWrites L (put t e0.1 e0.2) := rfl
    rw [hc]
    refine ⟨fun a v h => ?_, fun e he => ?_⟩
    · apply i1
      by_cases hae : a = e0.1
      · have := ht a v h
        simp only [put, if_pos hae]
        rw [hae] at this
        rw [← this, hL e0 List.mem_cons_self]
      · simp only [put, if_neg hae]
        exact h
    · rcases List.mem_cons.1 he with rfl | he
      · exact i1 e.1 e.2 (by simp [put])
      · exact i2 e he

theorem finG_tail (D : LiteralByteProtocol.Decoder) (K : Bytes → State) (z : StR) :
    ∃ P : List (Bytes × State), (eval K (finG D z)).1 =
      P ++ (eval K (Vt D (eval K (finG D z)).2.1)).1 := by
  cases z with
  | fresh C j xs hs q => exact runRefG_tail D K C j xs hs q
  | ready f j xs hs q => exact runRefG_tail D K (.call f) j xs hs q
  | after f j xs hs q root =>
    simp only [finG, eval_bind]
    obtain ⟨P, hP⟩ := runRefG_tail D K (f (eval K (postRef root)).2) (j+1)
      (Round155.fixedPublic :: xs) (Round155.fixedPublic :: hs) q
    refine ⟨(eval K (postRef root)).1 ++ P, ?_⟩
    rw [hP, List.append_assoc]

theorem ha_of_table {N : Nat} (x : XN N TT) (hx : History) (j : Nat) (hj : j < N)
    (hrep : hx.replies.length = j)
    (htab : ∀ i : Fin KK, hx.table (deriveN (tapeOf (tauX x)) j i.val) =
      some (x.2.1 (⟨j, hj⟩, i))) :
    ∀ i (hi : i < KL), Round163Core.indexedAddress (saltsN (tapeOf (tauX x)) hx)
      (baseN hx.replies.length) i = LA (x.2.1 (⟨j, hj⟩, ⟨i, hi⟩)) := by
  intro i hi
  rw [indexedAddress_LA]
  congr 1
  show (hx.table (deriveN (tapeOf (tauX x)) (baseN hx.replies.length).instanceId.attempt i)).getD 0 = _
  rw [hrep]
  have := htab ⟨i, hi⟩
  show (hx.table (deriveN (tapeOf (tauX x)) j i)).getD 0 = _
  rw [this]
  rfl

theorem tree_log_len_staged {n : Nat} (x : XN n TT)
    (inj : Function.Injective (tauEquiv n (tauX x)).2) (c : Fin n) (a : Nat → Bytes)
    (ha : ∀ i (hi : i < KL), a i = LA (x.2.1 (c, ⟨i, hi⟩)))
    (e : Bytes × State)
    (he : e ∈ PartialTree.log a (stagedTau (tauX x) x.2.2.1) TT
      (projS a (stagedTau (tauX x) x.2.2.1) TT (x.2.2.2 c))) :
    e.1.length = 514 ∨ e.1.length = 65 := by
  have lt : ∀ i ∈ TT.leaves, i < KL := by
    intro i hmem
    have : i ∈ List.range' (0 * 2 ^ 18) (2 ^ 18) := by
      rw [← perfect_leaves_range]; exact hmem
    simp only [List.mem_range'_1] at this
    simp only [KL]
    omega
  have hlv : ∀ i ∈ TT.leaves, ∀ y : State,
      PartialTree.answer (stagedTau (tauX x) x.2.2.1 (a i))
        (projCell (stagedTau (tauX x) x.2.2.1 (a i)) y) = leafValN c x.2.2.1 i y := by
    intro i hmem y
    have hl := lt i hmem
    rw [ha i hl]
    exact staged_leaf_cell x inj c i hl y
  rcases log_keys a (stagedTau (tauX x) x.2.2.1) _ TT hlv (x.2.2.2 c) e he with
    ⟨i, hi', h⟩ | ⟨k, hk, r, h⟩
  · left
    rw [h, ha i (lt i hi'), LA_length]
  · right
    rw [h, nodeAddress_length]

theorem midR_ready (tape : Nat → State) (K : Bytes → State) (y : St) (hs : y.isStart) (k : Nat)
    (hk : y.stages = k + 1) : IsReadyAt k (eval K (midR tape y)).2 := by
  cases y with
  | @fresh n' C j xs hs' q h =>
    have hy' : n' = k + 1 := hk
    have e : n' - 1 = k := by omega
    rw [← e]
    exact adv0_readyAt tape C (by omega) j xs hs' q h K
  | ready f j xs hs' q hx => simp [St.isStart] at hs
  | @after n' f j xs hs' q hx tr =>
    have hy' : n' = k + 1 := hk
    have e : n' - 1 = k := by omega
    rw [← e]
    simp only [midR, eval_bind]
    exact adv0_readyAt tape (f _) (by omega) _ _ _ _ _ K

theorem midR_ready_info {N : Nat} (x : XN N TT) (hg : GoodTape N (tapeOf (tauX x)))
    (cur : Table Bytes State) (ext : Round178.Extends (stagedTau (tauX x) x.2.2.1) cur)
    (H : Bytes → State) (y : St) (hy : RepInv N y) (hs : y.isStart) (k : Nat)
    (hk : y.stages = k + 1) :
    ∃ (f : Reply → CampN k) (j : Nat) (xs hs' : List Public) (q : Nat) (hx : History),
      (eval (complete cur H) (midR (tapeOf (tauX x)) y)).2 = St.ready f j xs hs' q hx ∧
      hx.replies.length = j ∧ j + k + 1 = N ∧
      ∃ hj : j < N, ∀ i : Fin KK, hx.table (deriveN (tapeOf (tauX x)) j i.val) =
        some (x.2.1 (⟨j, hj⟩, i)) := by
  obtain ⟨hr, ht⟩ := midR_inv (tapeOf (tauX x)) N (complete cur H) y hy hs
  obtain ⟨hrd, hst⟩ := midR_ready (tapeOf (tauX x)) (complete cur H) y hs k hk
  generalize (eval (complete cur H) (midR (tapeOf (tauX x)) y)).2 = z at hr ht hrd hst ⊢
  cases z with
  | fresh => simp [St.isReady] at hrd
  | after => simp [St.isReady] at hrd
  | @ready n f j xs hs' q hx =>
    have hn : n = k := hst
    subst hn
    have hr' : hx.replies.length = j ∧ j + n + 1 = N := hr
    have hj : j < N := by have := hr'.2; omega
    refine ⟨f, j, xs, hs', q, hx, rfl, hr'.1, hr'.2, hj, fun i => ?_⟩
    have h1 := ht i
    have h2 := ext _ _ (stagedTau_derive (tauX x) x.2.2.1 hg ⟨j, hj⟩ i)
    have h3 : complete cur H (deriveN (tapeOf (tauX x)) j i.val) = x.2.1 (⟨j, hj⟩, i) :=
      complete_cached cur H _ _ h2
    rw [h1, h3]

theorem privE_dang {N : Nat} (x : XN N TT) (K : Bytes → State) (y : St) (hy : StInv x y)
    (e : Bytes × State) (he : PrivE N (tapeOf (tauX x)) K y e) : DangerN TT x e.1 := by
  rcases he with ⟨j, hj, i, rfl⟩ | hl
  · exact dict_derivation x ⟨j, hj⟩ i.val
  · cases y with
    | fresh => exact hl.elim
    | ready => exact hl.elim
    | @after n f j xs hs' q hx tr =>
      have hrep' : hx.replies.length = j := (hy.1 : hx.replies.length = j ∧ _).1
      obtain ⟨hj', htab', _⟩ := (hy.2.2 : AfterInv x (St.after f j xs hs' q hx tr))
      obtain ⟨b, hb, rfl⟩ := hl
      have h1 := ha_of_table x hx j hj' hrep' htab' b (by simp only [KL]; omega)
      show DangerN TT x (Round163Core.indexedAddress (saltsN (tapeOf (tauX x)) hx)
        (baseN hx.replies.length) b)
      rw [h1, ← nth_saltListN x.2.1 ⟨j, hj'⟩ b (by simp only [KL]; omega)]
      exact dict_salt x ⟨j, hj'⟩ b (by simp only [KL]; omega)

#print axioms cw_pres
#print axioms finG_tail
#print axioms ha_of_table
#print axioms tree_log_len_staged
#print axioms midR_ready
#print axioms midR_ready_info
#print axioms privE_dang
end AspisRR.Round211
end
