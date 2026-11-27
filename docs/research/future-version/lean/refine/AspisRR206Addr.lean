import AspisRR205Lift

/-! Round 206, item 1 (first part): the leaf addresses of the tree of stage `m + 1`.

For a campaign `C`, `m < n`, a good tape and injective salts, the address function that the
chain computes from the last stage state of `PRE C (tapeOf tau) m` on the complete staged oracle
is `p |-> LA ((tau m).2 p)` for every position `p < KK`: it depends on `tau` and `m` only, not
on the labels or the background oracle.

* `eval_log_val`: every entry of an evaluation log carries the oracle answer.
* `fold_agr`, `fold_mem`: the cache fold of such a log keeps a table consistent with the oracle
  and answers a key of the log with the oracle's answer.
* `readySpec_ready`: from a fresh campaign state the `m`-th ready state of `readySpec` has a
  history with `m` replies whose table holds the derivation answers of call `m`.
* `addr_ready`: the address function. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round206
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round178 AspisRR.Round179 Round176.HashTree
open AspisRR.Round191 AspisRR.Round195 AspisRR.Round196 AspisRR.Round198 AspisRR.Round199
open AspisRR.Round201 AspisRR.Round202 AspisRR.Round204 AspisRR.Round205
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

/-- The table agrees with the oracle wherever it has an entry. -/
def Agr (K : Bytes → State) (t : Table Bytes State) : Prop :=
  ∀ a v, t a = some v → v = K a

theorem eval_log_val {O : Type} (K : Bytes → State) (p : Program Bytes State O) :
    ∀ e ∈ (eval K p).1, e.2 = K e.1 := by
  induction p with
  | done o => intro e he; simp [eval] at he
  | ask i k ih =>
    intro e he
    simp only [eval, List.mem_cons] at he
    rcases he with rfl | he
    · rfl
    · exact ih (K i) e he

theorem agr_put (K : Bytes → State) (t : Table Bytes State) (h : Agr K t) (a : Bytes) (v : State)
    (hv : v = K a) : Agr K (put t a v) := by
  intro b w hw
  by_cases eq : b = a
  · subst eq
    simp only [put, if_true, Option.some.injEq] at hw
    rw [← hw, hv]
  · exact h b w (by simpa only [put, if_neg eq] using hw)

theorem fold_agr (K : Bytes → State) :
    ∀ (L : List (Bytes × State)), (∀ e ∈ L, e.2 = K e.1) → ∀ t : Table Bytes State, Agr K t →
      Agr K (L.foldl (fun tab av => put tab av.1 av.2) t)
  | [], _, t, h => h
  | e :: L, hL, t, h => by
    simp only [List.foldl_cons]
    exact fold_agr K L (fun e' he' => hL e' (List.mem_cons_of_mem _ he')) _
      (agr_put K t h e.1 e.2 (hL e List.mem_cons_self))

theorem fold_not_mem :
    ∀ (L : List (Bytes × State)) (t : Table Bytes State) (x : Bytes), x ∉ L.map Prod.fst →
      L.foldl (fun tab av => put tab av.1 av.2) t x = t x
  | [], t, x, _ => rfl
  | e :: L, t, x, hx => by
    simp only [List.foldl_cons]
    have h1 : x ∉ L.map Prod.fst := fun h => hx (by simp [h])
    have h2 : x ≠ e.1 := fun h => hx (by simp [h])
    rw [fold_not_mem L _ x h1]
    simp only [put, if_neg h2]

theorem fold_mem (K : Bytes → State) :
    ∀ (L : List (Bytes × State)), (∀ e ∈ L, e.2 = K e.1) → ∀ (t : Table Bytes State) (x : Bytes),
      x ∈ L.map Prod.fst → L.foldl (fun tab av => put tab av.1 av.2) t x = some (K x)
  | [], _, t, x, hx => by simp at hx
  | e :: L, hL, t, x, hx => by
    simp only [List.foldl_cons]
    by_cases h : x ∈ L.map Prod.fst
    · exact fold_mem K L (fun e' he' => hL e' (List.mem_cons_of_mem _ he')) _ x h
    · have hxe : x = e.1 := by
        simp only [List.map_cons, List.mem_cons] at hx
        rcases hx with hx | hx
        · exact hx
        · exact absurd hx h
      rw [fold_not_mem L _ x h]
      simp only [put, if_pos hxe]
      rw [hL e List.mem_cons_self, hxe]

/-- The history after a sampler segment, for an abstract segment. -/
theorem hx_facts (tape : Nat → State) (K : Bytes → State) (P : List (Bytes × State) × Public)
    (h : History) (j : Nat) (hP : ∀ e ∈ P.1, e.2 = K e.1)
    (hmem : ∀ i : Fin KK, deriveN tape j i ∈ P.1.map Prod.fst) (ha : Agr K h.table)
    (hj : j = h.replies.length) :
    Agr K (stepHx P h).table ∧ (stepHx P h).replies.length = j ∧
      ∀ i : Fin KK, (stepHx P h).table (deriveN tape (stepHx P h).replies.length i) =
        some (K (deriveN tape (stepHx P h).replies.length i)) := by
  have hl : (stepHx P h).replies.length = j := by rw [stepHx_replies]; exact hj.symm
  refine ⟨fold_agr K P.1 hP h.table ha, hl, ?_⟩
  intro i
  rw [hl]
  exact fold_mem K P.1 hP h.table (deriveN tape j i) (hmem i)

/-- The history after a call, for an abstract call log. -/
theorem hx_after (K : Bytes → State) (hx : History) (c : List (Bytes × State) × JointCall SRun)
    (hc : ∀ e ∈ c.1, e.2 = K e.1) (ha : Agr K hx.table) :
    Agr K (stepH' hx c).table ∧ (stepH' hx c).replies.length = hx.replies.length + 1 :=
  ⟨fold_agr K c.1 hc hx.table ha, stepH'_replies hx c⟩

theorem readySpec_ready (tape : Nat → State) (K : Bytes → State) :
    ∀ {n : Nat} (C : CampN n) (m j : Nat) (xs hs : List Public) (q : Nat) (h : History),
      m < n → Agr K h.table → j = h.replies.length →
      ∃ (n' : Nat) (f : Reply → CampN n') (j' : Nat) (xs' hs' : List Public) (q' : Nat)
        (hx : History),
        readySpec tape K m C j xs hs q h = St.ready f j' xs' hs' q' hx ∧
        hx.replies.length = j + m ∧ Agr K hx.table ∧
        ∀ i : Fin KK, hx.table (deriveN tape hx.replies.length i) =
          some (K (deriveN tape hx.replies.length i)) := by
  intro n C
  induction C with
  | submit P => intro m j xs hs q h hm; exact absurd hm (Nat.not_lt_zero _)
  | ask a f ih =>
    intro m j xs hs q h hm ha hj
    obtain ⟨n', f', j', xs', hs', q', hx, e, hl, hag, hd⟩ :=
      ih (K a) m j xs hs (q + 1) ⟨put h.table a (K a), h.log ++ [(a, K a)], h.replies⟩ hm
        (agr_put K _ ha a _ rfl) hj
    exact ⟨n', f', j', xs', hs', q', hx, by simp only [readySpec]; exact e, hl, hag, hd⟩
  | call f ih =>
    intro m j xs hs q h hm ha hj
    have hP : ∀ e ∈ (stepP tape K j).1, e.2 = K e.1 := eval_log_val K _
    have hmem : ∀ i : Fin KK, deriveN tape j i ∈ (stepP tape K j).1.map Prod.fst := by
      intro i; unfold stepP; exact sampler_mem tape K j i
    obtain ⟨hx0, hxl, hxd⟩ := hx_facts tape K (stepP tape K j) h j hP hmem ha hj
    cases m with
    | zero =>
      exact ⟨_, f, j, xs, hs, q, stepHx (stepP tape K j) h, rfl, by rw [hxl]; omega, hx0, hxd⟩
    | succ m =>
      have hm' : m < _ := Nat.lt_of_succ_lt_succ hm
      have hC : ∀ e ∈ (stepC tape K (stepHx (stepP tape K j) h)).1, e.2 = K e.1 :=
        eval_log_val K _
      obtain ⟨hag1, hl1⟩ := hx_after K (stepHx (stepP tape K j) h)
        (stepC tape K (stepHx (stepP tape K j) h)) hC hx0
      obtain ⟨n', f', j', xs', hs', q', hx, e, hl, hag, hd⟩ :=
        ih _ m (j + 1) (Round155.fixedPublic :: xs) (Round155.fixedPublic :: hs) q
          (stepH' (stepHx (stepP tape K j) h) (stepC tape K (stepHx (stepP tape K j) h))) hm'
          hag1 (by rw [hl1, hxl])
      refine ⟨n', f', j', xs', hs', q', hx, e, ?_, hag, hd⟩
      omega

theorem addr_ready {n : Nat} (C : CampN n) (τ : Fin n → Coord) (hg : GoodTape n (tapeOf τ))
    (inj : Function.Injective (tauEquiv n τ).2) (labels : Fin (Bc n) → State)
    (H : Bytes → State) (m : Fin n) (p : Fin KK) :
    addrY (tapeOf τ) (eval (Kst τ labels H) (PRE C (tapeOf τ) m.val)).2.1
        (eval (Kst τ labels H) (PRE C (tapeOf τ) m.val)).2.2 p.val = LA ((τ m).2 p) := by
  have ce := congrArg Prod.snd
    (chain_eval (tapeOf τ) (Kst τ labels H) m.val
      (St.fresh C 0 [] [] 0 Round168.Fixed.initial) [])
  simp only at ce
  have hz : (eval (Kst τ labels H) (PRE C (tapeOf τ) m.val)).2.2 =
      readySpec (tapeOf τ) (Kst τ labels H) m.val C 0 [] [] 0 Round168.Fixed.initial := by
    have := ce
    unfold PRE
    rw [this, chainSpec_fresh (tapeOf τ) (Kst τ labels H) C m.val 0 [] [] 0 _ m.isLt]
  obtain ⟨n', f, j', xs', hs', q', hx, e, hl, hag, hd⟩ :=
    readySpec_ready (tapeOf τ) (Kst τ labels H) C m.val 0 [] [] 0 Round168.Fixed.initial m.isLt
      (by intro a v hv; simp [Round168.Fixed.initial, emptyTable] at hv) rfl
  rw [hz, e]
  simp only [addrY, addrS]
  rw [indexedAddress_LA]
  congr 1
  have h1 := hd p
  simp only [saltsN, baseN]
  rw [h1]
  simp only [Option.getD_some]
  rw [hl]
  simpa using Kst_derivation τ hg inj labels H m p

#print axioms eval_log_val
#print axioms fold_agr
#print axioms fold_mem
#print axioms readySpec_ready
#print axioms addr_ready
end AspisRR.Round206
end
