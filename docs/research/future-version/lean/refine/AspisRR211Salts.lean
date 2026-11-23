import AspisRR209Fresh
import AspisRR210Stage

/-! Round 211, item 1: the run-state invariant `ha`.

Round 210's `tree_log_danger_staged` assumes that the address function `addrS tape z` of the tree
stage of call `c` is `i |-> LA (salt c i)` on the leaves. Here this is proved for the chain of
round 209 (`midR`, `updSR`), on every cache that extends the staged table.

* `RepInv N z` (call index and remaining calls): the history of the state has `j` replies, and the
  number of finished calls plus the calls to come is `N`.
* `TabInv tape K z`: the history of a ready state contains the derivation addresses of its call,
  with the answers of the oracle `K` (the sampler has run).
* `sample_table`, `adv0_inv`, `midR_inv`: both invariants hold after `adv0` and after `midR`, on every
  oracle `K`, from a state satisfying `RepInv`.
* `stagedTau_derive`: the staged table holds the salt of call `c`, position `i`, at the
  derivation address.
* `addr_of_ready` and `midR_addr` (the invariant `ha`): if a ready state satisfies both invariants on
  `K = complete cur H` with `cur` extending the staged table, its tree stage's leaf addresses are
  `LA ((tau c).2 i)` for a call `c < N`.
* `updSR_inv`: the update keeps `RepInv` and the start property.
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

/-- Call index and number of calls: the history has `j` replies and `j` calls are finished
(counting the one of the state when it is ready or after its tree). -/
def RepInv (N : Nat) : St → Prop
  | @St.fresh n _ j _ _ _ h => h.replies.length = j ∧ j + n = N
  | @St.ready n _ j _ _ _ hx => hx.replies.length = j ∧ j + n + 1 = N
  | @St.after n _ j _ _ _ hx _ => hx.replies.length = j ∧ j + n + 1 = N

/-- The history of a ready state holds the derivation addresses of its call, with the answers
of `K`. -/
def TabInv (tape : Nat → State) (K : Bytes → State) : St → Prop
  | .ready _ j _ _ _ hx =>
      ∀ i : Fin KK, hx.table (deriveN tape j i.val) = some (K (deriveN tape j i.val))
  | _ => True

theorem foldl_put_some (K : Bytes → State) :
    ∀ (L : List (Bytes × State)) (t : Table Bytes State) (a : Bytes),
      (∀ e ∈ L, e.2 = K e.1) → a ∈ L.map Prod.fst →
      L.foldl (fun tab av => put tab av.1 av.2) t a = some (K a)
  | [], t, a, _, ha => by simp at ha
  | e :: L, t, a, hL, ha => by
    simp only [List.foldl_cons]
    by_cases h : a ∈ L.map Prod.fst
    · exact foldl_put_some K L _ a (fun e' he' => hL e' (List.mem_cons_of_mem _ he')) h
    · have hae : a = e.1 := by
        simp only [List.map_cons, List.mem_cons] at ha
        rcases ha with h1 | h1
        · exact h1
        · exact absurd h1 h
      rw [foldl_put_other _ L a (fun e' he' heq => h (List.mem_map.2 ⟨e', he', heq⟩))]
      subst hae
      simp [put, hL e List.mem_cons_self]

theorem foldl_put_reads (K : Bytes → State) (ins : List Bytes) (t : Table Bytes State) (a : Bytes)
    (ha : a ∈ ins) :
    (ins.map (fun z => (z, K z)) ++ [([], K [])]).foldl
        (fun (tab : Table Bytes State) (av : Bytes × State) => put tab av.1 av.2) t a =
      some (K a) := by
  apply foldl_put_some K
  · intro e he
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at he
    rcases he with ⟨z, _, rfl⟩ | rfl <;> rfl
  · refine List.mem_map.2 ⟨(a, K a), List.mem_append_left _ (List.mem_map.2 ⟨a, ha, rfl⟩), rfl⟩

theorem mem_inputsN (tape : Nat → State) (j : Nat) (i : Fin KK) :
    deriveN tape j i.val ∈ inputsN tape j :=
  List.mem_ofFn.2 ⟨i, rfl⟩

theorem sample_state (tape : Nat → State) (K : Bytes → State) (j : Nat) (h : History)
    (L : List Bytes) (hL : inputsN tape j = L) :
    (eval K (track (sampleN tape j 0) h)).2.2 =
      ⟨(L.map (fun z => (z, K z)) ++ [([], K [])]).foldl
        (fun (tab : Table Bytes State) (av : Bytes × State) => put tab av.1 av.2) h.table,
        h.log ++ (L.map (fun z => (z, K z)) ++ [([], K [])]), h.replies⟩ := by
  have hs : eval K (sampleN tape j 0) = (L.map (fun z => (z, K z)) ++ [([], K [])],
      Round155.fixedPublic) := by rw [sampleN_eval, hL]
  rw [track_eval, hs]

theorem sample_table (tape : Nat → State) (K : Bytes → State) (j : Nat) (h : History) :
    (eval K (track (sampleN tape j 0) h)).2.2.replies = h.replies ∧
    ∀ i : Fin KK, (eval K (track (sampleN tape j 0) h)).2.2.table (deriveN tape j i.val) =
      some (K (deriveN tape j i.val)) := by
  generalize hL : inputsN tape j = L
  have hm : ∀ i : Fin KK, deriveN tape j i.val ∈ L := fun i => hL ▸ mem_inputsN tape j i
  rw [sample_state tape K j h L hL]
  exact ⟨rfl, fun i => foldl_put_reads K L h.table _ (hm i)⟩

theorem adv0_inv (tape : Nat → State) (N : Nat) (K : Bytes → State) :
    ∀ {m : Nat} (C : CampN m) (j : Nat) (xs hs : List Public) (q : Nat) (h : History),
      h.replies.length = j → j + m = N →
      RepInv N (eval K (adv0 tape C j xs hs q h)).2 ∧
        TabInv tape K (eval K (adv0 tape C j xs hs q h)).2
  | _, .submit P, j, xs, hs, q, h, hr, hj => by
      refine ⟨?_, ?_⟩
      · simp only [adv0, eval, RepInv]
        exact ⟨hr, by omega⟩
      · simp only [adv0, eval, TabInv]
  | _, .ask a f, j, xs, hs, q, h, hr, hj => by
      simp only [adv0, eval]
      exact adv0_inv tape N K (f (K a)) j xs hs (q+1) _ hr hj
  | _, .call f, j, xs, hs, q, h, hr, hj => by
      show RepInv N (eval K (bind (track (sampleN tape j 0) h)
          (fun xh => Program.done (St.ready f j xs hs q xh.2)))).2 ∧
        TabInv tape K (eval K (bind (track (sampleN tape j 0) h)
          (fun xh => Program.done (St.ready f j xs hs q xh.2)))).2
      rw [eval_bind_done_snd]
      obtain ⟨s1, s2⟩ := sample_table tape K j h
      refine ⟨?_, ?_⟩
      · simp only [RepInv]
        exact ⟨by rw [s1]; exact hr, by omega⟩
      · simp only [TabInv]
        exact s2

theorem midR_inv (tape : Nat → State) (N : Nat) (K : Bytes → State) (y : St)
    (hy : RepInv N y) (hs : y.isStart) :
    RepInv N (eval K (midR tape y)).2 ∧ TabInv tape K (eval K (midR tape y)).2 := by
  cases y with
  | fresh C j xs hs' q h => exact adv0_inv tape N K C j xs hs' q h hy.1 hy.2
  | ready f j xs hs' q hx => simp [St.isStart] at hs
  | @after n f j xs hs' q hx tr =>
    have hy' : hx.replies.length = j ∧ _ := hy
    simp only [midR]
    rw [eval_bind]
    dsimp only
    have hrh : ((eval K (track (postR tape hx tr.2) hx)).2).2.replies = hx.replies := by
      rw [track_eval]
    generalize (eval K (track (postR tape hx tr.2) hx)).2 = rh at hrh ⊢
    have hrep : (histReply rh).replies.length = j + 1 := by
      simp only [histReply, List.length_append, List.length_singleton, hrh, hy'.1]
    have hN : j + 1 + n = N := by have := hy'.2; omega
    have key := adv0_inv tape N K (f rh.1) (j+1) (Round155.fixedPublic :: xs)
      (Round155.fixedPublic :: hs') q (histReply rh) hrep hN
    exact key

theorem stagedTau_derive {N : Nat} (τ : Fin N → Coord) (labels : Fin (Bc N) → State)
    (hg : GoodTape N (tapeOf τ)) (c : Fin N) (i : Fin KK) :
    stagedTau τ labels (deriveN (tapeOf τ) c.val i.val) = some ((τ c).2 i) := by
  unfold stagedTau stagedT
  have e : deriveN (tapeOf τ) c.val i.val = addrFin (tapeOf τ) (finProdFinEquiv (c, i)) := by
    simp only [addrFin, pairAddr, Equiv.symm_apply_apply]
  rw [e, Round102.install_outside _ _ _ _ (fun b => Ne.symm (addr_hid_separate _ _ _ b)),
    Round102.install_at _ (addrFin_inj _ hg)]
  simp only [tauEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply]

theorem addr_of_ready {N : Nat} (τ : Fin N → Coord) (labels : Fin (Bc N) → State)
    (hg : GoodTape N (tapeOf τ)) (cur : Table Bytes State)
    (ext : Round178.Extends (stagedTau τ labels) cur) (H : Bytes → State)
    (z : St) (hz : z.isReady) (hr : RepInv N z)
    (ht : TabInv (tapeOf τ) (complete cur H) z) :
    ∃ c : Fin N, ∀ i (hi : i < KK), addrS (tapeOf τ) z i = LA ((τ c).2 ⟨i, hi⟩) := by
  cases z with
  | fresh => simp [St.isReady] at hz
  | after => simp [St.isReady] at hz
  | ready f j xs hs q hx =>
    have hr' : hx.replies.length = j ∧ _ := hr
    have hc : j < N := by have := hr'.2; omega
    refine ⟨⟨j, hc⟩, fun i hi => ?_⟩
    have h1 := ht ⟨i, hi⟩
    have h2 := ext _ _ (stagedTau_derive τ labels hg ⟨j, hc⟩ ⟨i, hi⟩)
    have h3 : complete cur H (deriveN (tapeOf τ) j i) = (τ ⟨j, hc⟩).2 ⟨i, hi⟩ :=
      complete_cached cur H _ _ h2
    simp only [addrS]
    rw [indexedAddress_LA]
    congr 1
    show (hx.table (deriveN (tapeOf τ) hx.replies.length i)).getD 0 = _
    rw [hr'.1]
    simp only at h1
    rw [h1]
    exact h3

/-- The invariant `ha` of round 210 for the chain of round 209: if `midR` from a start state
satisfying `RepInv` ends in a ready state, on `K = complete cur H` with `cur` extending the staged
table, the leaf addresses of the tree stage are the salt addresses of a call `c < N`. -/
theorem midR_addr {N : Nat} (τ : Fin N → Coord) (labels : Fin (Bc N) → State)
    (hg : GoodTape N (tapeOf τ)) (cur : Table Bytes State)
    (ext : Round178.Extends (stagedTau τ labels) cur) (H : Bytes → State)
    (y : St) (hy : RepInv N y) (hs : y.isStart)
    (hz : (eval (complete cur H) (midR (tapeOf τ) y)).2.isReady) :
    ∃ c : Fin N, ∀ i (hi : i < KK),
      addrS (tapeOf τ) (eval (complete cur H) (midR (tapeOf τ) y)).2 i = LA ((τ c).2 ⟨i, hi⟩) := by
  obtain ⟨h1, h2⟩ := midR_inv (tapeOf τ) N (complete cur H) y hy hs
  exact addr_of_ready τ labels hg cur ext H _ hz h1 h2

theorem updSR_inv {N : Nat} (z : St) (hz : z.isReady) (hr : RepInv N z)
    (l : List (Bytes × State) × State) :
    RepInv N (updSR z l) ∧ (updSR z l).isStart := by
  cases z with
  | fresh => simp [St.isReady] at hz
  | after => simp [St.isReady] at hz
  | ready f j xs hs q hx =>
    have hr' : hx.replies.length = j ∧ _ := hr
    exact ⟨⟨by simpa [histAdd] using hr'.1, hr'.2⟩, trivial⟩

theorem initial_inv {n : Nat} (C : CampN n) :
    RepInv n (St.fresh C 0 [] [] 0 Round168.Fixed.initial) ∧
      (St.fresh C 0 [] [] 0 Round168.Fixed.initial).isStart :=
  ⟨show _ ∧ _ from ⟨rfl, Nat.zero_add n⟩, trivial⟩

#print axioms foldl_put_some
#print axioms sample_table
#print axioms adv0_inv
#print axioms midR_inv
#print axioms stagedTau_derive
#print axioms addr_of_ready
#print axioms midR_addr
#print axioms updSR_inv
#print axioms initial_inv
end AspisRR.Round211
end
