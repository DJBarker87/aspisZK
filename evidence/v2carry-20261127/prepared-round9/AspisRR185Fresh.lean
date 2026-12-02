import AspisRR184Realizer
import AspisRR180Join

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round185
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open PVSim.Round23 Round178 Round179 Round180
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round174.twoCallProgram Round174.honestPair Round174.pairLog
  Round174.stagedTable Round181.actualRoots phaseProgram mean Round163Core.indexedLog
  Round163Core.indexedValue Round168.Fixed.saltAt Round180.blocksProgram Round180.blocksFresh
  Round178.pairTreeLog

/-! ## Retained-cache arithmetic -/

theorem cw_cons (e : Bytes × State) (es : List (Bytes × State)) (base : Table Bytes State) :
    Round167.cacheWrites (e :: es) base = Round167.cacheWrites es (put base e.1 e.2) := rfl

theorem cw_not_mem (entries : List (Bytes × State)) (base : Table Bytes State) (x : Bytes)
    (h : x ∉ entries.map Prod.fst) : Round167.cacheWrites entries base x = base x :=
  Round167.cacheWrites_safe (fun i => i ∈ entries.map Prod.fst) entries base
    (fun e he => List.mem_map.mpr ⟨e, he, rfl⟩) x h

/-- Logged inputs hold the oracle's own answers after the writes. -/
theorem cw_mem (K : Bytes → State) (entries : List (Bytes × State))
    (cons : ∀ e ∈ entries, K e.1 = e.2) (base : Table Bytes State) (x : Bytes)
    (hx : x ∈ entries.map Prod.fst) : Round167.cacheWrites entries base x = some (K x) := by
  induction entries generalizing base with
  | nil => simp at hx
  | cons e es ih =>
    rw [cw_cons]
    by_cases tail : x ∈ es.map Prod.fst
    · exact ih (fun e' he' => cons e' (List.mem_cons_of_mem _ he')) _ tail
    · rw [cw_not_mem es _ x tail]
      have hxe : x = e.1 := by
        simp only [List.map_cons, List.mem_cons] at hx
        rcases hx with h | h
        · exact h
        · exact absurd h tail
      subst hxe
      have h := cons e List.mem_cons_self
      simp only [put, ite_true, h]

theorem cw_ne_none (entries : List (Bytes × State)) (base : Table Bytes State) (x : Bytes) :
    Round167.cacheWrites entries base x ≠ none ↔ base x ≠ none ∨ x ∈ entries.map Prod.fst := by
  induction entries generalizing base with
  | nil => simp [Round167.cacheWrites]
  | cons e es ih =>
    rw [cw_cons, ih]
    by_cases h : x = e.1
    · subst h; simp [put]
    · simp [put, h]

theorem complete_apply (t : Table Bytes State) (H : Bytes → State) (x : Bytes) :
    complete t H x = (t x).getD (H x) := rfl

/-- Continuing from a retained log: the new completion agrees with the log and
is a completion of the installed table at itself. -/
theorem cw_complete (K : Bytes → State) (t : Table Bytes State) (L : List (Bytes × State))
    (kcons : ∀ e ∈ L, K e.1 = e.2) (hK : ∀ x a, t x = some a → K x = a)
    (H' : Bytes → State) :
    (∀ e ∈ L, complete (Round167.cacheWrites L t) H' e.1 = e.2) ∧
    complete t (complete (Round167.cacheWrites L t) H') =
      complete (Round167.cacheWrites L t) H' := by
  constructor
  · intro e he
    have hm := cw_mem K L kcons t e.1 (List.mem_map.mpr ⟨e, he, rfl⟩)
    rw [complete_apply, hm, Option.getD_some]
    exact kcons e he
  · funext x
    rw [complete_apply t _ x]
    cases ht : t x with
    | none => rfl
    | some a =>
      have hx : complete (Round167.cacheWrites L t) H' x = a := by
        rw [complete_apply]
        by_cases mem : x ∈ L.map Prod.fst
        · rw [cw_mem K L kcons t x mem, Option.getD_some]
          exact hK x a ht
        · rw [cw_not_mem L t x mem, ht]; rfl
      exact hx.symm

/-! ## Freshness arithmetic -/

theorem fresh_dom_mono (installed : Table Bytes State) (log : List (Bytes × State)) :
    ∀ (c1 c2 : Table Bytes State), (∀ x, c1 x ≠ none → c2 x ≠ none) →
      PartialFresh installed c2 log → PartialFresh installed c1 log := by
  induction log with
  | nil => intros; trivial
  | cons e es ih =>
    rcases e with ⟨input, answer⟩
    intro c1 c2 dom h
    refine ⟨?_, ih _ _ ?_ h.2⟩
    · have head := h.1
      cases hi : installed input with
      | some v => rw [hi] at head; exact head
      | none =>
        rw [hi] at head
        by_contra hne
        exact dom _ hne head
    · intro x hx
      by_cases hxe : x = input
      · subst hxe; simp [put]
      · simp only [put, hxe, ite_false] at hx ⊢
        exact dom x hx

theorem fresh_append (installed : Table Bytes State) (l r : List (Bytes × State)) :
    ∀ c, PartialFresh installed c l →
      PartialFresh installed (Round167.cacheWrites l c) r →
      PartialFresh installed c (l ++ r) := by
  induction l with
  | nil => intro c _ h; simpa [Round167.cacheWrites] using h
  | cons e es ih =>
    rcases e with ⟨input, answer⟩
    intro c h1 h2
    exact ⟨h1.1, ih _ h1.2 (by simpa only [cw_cons] using h2)⟩

/-- Two successive logs, each fresh at a cache that contains the plain installed
table and the earlier writes, are fresh in succession at the installed table. -/
theorem fresh_two (t : Table Bytes State) (p l m r : List (Bytes × State))
    (h1 : PartialFresh t (Round167.cacheWrites p t) l)
    (h2 : PartialFresh t (Round167.cacheWrites m (Round167.cacheWrites l
      (Round167.cacheWrites p t))) r) :
    PartialFresh t t (l ++ r) := by
  apply fresh_append t l r t
  · exact fresh_dom_mono t l t _ (fun x hx => (cw_ne_none p t x).mpr (Or.inl hx)) h1
  · refine fresh_dom_mono t r _ _ ?_ h2
    intro x hx
    rcases (cw_ne_none l t x).mp hx with h | h
    · exact (cw_ne_none m _ x).mpr (Or.inl ((cw_ne_none l _ x).mpr
        (Or.inl ((cw_ne_none p t x).mpr (Or.inl h)))))
    · exact (cw_ne_none m _ x).mpr (Or.inl ((cw_ne_none l _ x).mpr (Or.inr h)))

/-! ## The tree-freshness marker -/

/-- Both honest trees' logs are chronologically fresh at the staged table
(installed eligible leaves are hits, every other cell is a logical first
write). This is the premise of the two-tree product law at the staged table. -/
def pairMarker (coins : Fin Round168.coinCount) (salt : Fin Round168.Fixed.N → State)
    (labels : Fin Round174.B → State) (K : Bytes → State) : Prop :=
  PartialFresh (Round174.stagedTable coins salt labels) (Round174.stagedTable coins salt labels)
    (Round178.pairTreeLog (Round168.expand (Round168.decodeCoins coins)) K)

theorem indexed_log_congr (σ : Leaf → Nat → State) (b : Leaf) (K K' : Bytes → State) (n i : Nat)
    (h : ∀ e ∈ Round163Core.indexedLog σ b K n i, K' e.1 = K e.1) :
    Round163Core.indexedLog σ b K' n i = Round163Core.indexedLog σ b K n i := by
  have := Round182.eval_agrees_on_log (Round163Core.indexedProgram σ b n i) K K' (by
    intro e he
    rw [Round163Core.indexed_eval] at he
    exact h e he)
  rw [Round163Core.indexed_eval, Round163Core.indexed_eval] at this
  exact congrArg Prod.fst this

theorem pair_consistent (tape : Nat → State) (K : Bytes → State) :
    ∀ e ∈ Round174.pairLog tape K, K e.1 = e.2 := by
  intro e he
  exact (FS.eval_consistent K (Round174.honestPair tape) e (by
    rw [Round174.honest_pair_eval]; exact he)).symm

theorem tree_in_pair0 (tape : Nat → State) (K : Bytes → State) :
    ∀ e ∈ Round163Core.indexedLog (Round168.Fixed.saltAt tape K (Round156.base 0))
      (Round156.base 0) K 18 0, e ∈ Round174.pairLog tape K := by
  simpa only [Fin.val_zero] using Round184.tree_log_in_pair tape K 0

theorem tree_in_pair1 (tape : Nat → State) (K : Bytes → State) :
    ∀ e ∈ Round163Core.indexedLog (Round168.Fixed.saltAt tape K (Round156.base 1))
      (Round156.base 1) K 18 0, e ∈ Round174.pairLog tape K := by
  simpa only [Fin.val_one] using Round184.tree_log_in_pair tape K 1

theorem pair_tree_log_congr (tape : Nat → State) (K K' : Bytes → State)
    (h : ∀ e ∈ Round174.pairLog tape K, K' e.1 = e.2) :
    Round178.pairTreeLog tape K' = Round178.pairTreeLog tape K := by
  have hs := Round184.salt_at_congr tape K K' h
  have cons := pair_consistent tape K
  have same : ∀ e ∈ Round174.pairLog tape K, K' e.1 = K e.1 :=
    fun e he => (h e he).trans (cons e he).symm
  have e0 := indexed_log_congr (Round168.Fixed.saltAt tape K (Round156.base 0)) (Round156.base 0) K K' 18 0
    (fun e he => same e (tree_in_pair0 tape K e he))
  have e1 := indexed_log_congr (Round168.Fixed.saltAt tape K (Round156.base 1)) (Round156.base 1) K K' 18 0
    (fun e he => same e (tree_in_pair1 tape K e he))
  unfold Round178.pairTreeLog
  rw [hs (Round156.base 0), hs (Round156.base 1), e0, e1]

theorem pair_marker_congr (coins : Fin Round168.coinCount) (salt : Fin Round168.Fixed.N → State)
    (labels : Fin Round174.B → State) (K K' : Bytes → State)
    (h : ∀ e ∈ Round174.pairLog (Round168.expand (Round168.decodeCoins coins)) K, K' e.1 = e.2) :
    pairMarker coins salt labels K' ↔ pairMarker coins salt labels K := by
  unfold pairMarker
  rw [pair_tree_log_congr _ K K' h]

theorem agree_of_same_view (tape : Nat → State) (K K' : Bytes → State)
    (same : eval K' (Round174.honestPair tape) = eval K (Round174.honestPair tape)) :
    ∀ e ∈ Round174.pairLog tape K, K' e.1 = e.2 := by
  have logs : Round174.pairLog tape K' = Round174.pairLog tape K := by
    rw [Round174.honest_pair_eval, Round174.honest_pair_eval] at same
    exact (Prod.mk.inj same).1
  intro e he
  rw [← logs] at he
  exact (pair_consistent tape K' e he)

set_option linter.constructorNameAsVariable false in
/-- No Collision on the original full log gives the marker. -/
theorem clean_pair_marker {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (iv : State) (Q : Nat)
    (post : Reply → Reply → Program Bytes State O)
    (budget : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post)).1 ≤ Q)
    (H : Bytes → State)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q
        (eval (complete (Round174.stagedTable coins salt labels) H)
          (phaseProgram coins salt (fun l r => Round87.capture (post l r))))) :
    pairMarker coins salt labels (complete (Round174.stagedTable coins salt labels) H) := by
  have bf := Round180.clean_blocks_fresh coins salt labels good iv Q post budget H clean
  unfold Round180.blocksProgram at bf
  rw [Round180.collect_eval] at bf
  unfold Round180.blocksFresh at bf
  obtain ⟨h1, h2⟩ := bf
  dsimp only at h1 h2
  have t0 := Round179.staged_tree_eval coins salt labels good H 0
  have t1 := Round179.staged_tree_eval coins salt labels good H 1
  dsimp only at t0 t1
  rw [t0] at h1 h2
  rw [t1] at h2
  dsimp only at h1 h2
  simp only [Fin.val_zero, Fin.val_one] at h1 h2
  generalize (eval (complete (Round174.stagedTable coins salt labels) H)
    (Round168.Fixed.sample (Round168.expand (Round168.decodeCoins coins)) 0 0)).1 = P at h1 h2
  generalize (eval (complete (Round174.stagedTable coins salt labels) H)
    (middlePhase coins salt (Round168.Fixed.indexedValue (Round168.expand (Round168.decodeCoins coins))
      (Round156.base 0) (complete (Round174.stagedTable coins salt labels) H) 18 0))).1 = M at h2
  have two := fresh_two _ _ _ _ _ h1 h2
  unfold pairMarker Round178.pairTreeLog
  exact two

/-! ## The marked view reference -/

def pairFresh (coins : Fin Round168.coinCount) (salt : Fin Round168.Fixed.N → State)
    (labels : Fin Round174.B → State) (v : View Bytes State (Reply × Reply)) : Prop :=
  ∃ H, eval (complete (Round174.stagedTable coins salt labels) H)
      (Round174.honestPair (Round168.expand (Round168.decodeCoins coins))) = v ∧
    pairMarker coins salt labels (complete (Round174.stagedTable coins salt labels) H)

/-- Round 183's `viewReference`, kept only where some completion realizing the
view has fresh trees. -/
def markedViewReference {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (post : Reply → Reply → Program Bytes State O) (Q W : Nat)
    (v : View Bytes State (Reply × Reply)) : ℚ :=
  if pairFresh coins salt labels v then Round183.viewReference coins salt labels post Q W v else 0

theorem pair_fresh_iff (coins : Fin Round168.coinCount) (salt : Fin Round168.Fixed.N → State)
    (labels : Fin Round174.B → State) (H : Bytes → State) :
    pairFresh coins salt labels (eval (complete (Round174.stagedTable coins salt labels) H)
      (Round174.honestPair (Round168.expand (Round168.decodeCoins coins)))) ↔
    pairMarker coins salt labels (complete (Round174.stagedTable coins salt labels) H) := by
  constructor
  · rintro ⟨H', same, m'⟩
    have agree := agree_of_same_view (Round168.expand (Round168.decodeCoins coins)) _ _ same
    exact (pair_marker_congr coins salt labels _ _ agree).mp m'
  · intro m
    exact ⟨H, rfl, m⟩

/-- Generic form of the honest-pair log identity, free of the concrete coins. -/
theorem pair_log_fst (tape : Nat → State) (K : Bytes → State) :
    (eval K (Round174.honestPair tape)).1 = Round174.pairLog tape K :=
  congrArg Prod.fst (Round174.honest_pair_eval tape K)

set_option linter.constructorNameAsVariable false in
/-- Without the marker, no clean continuation exists: the clean suffix mass at
the honest-pair view is zero. -/
theorem suffix_zero_of_unmarked {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt) (post : Reply → Reply → Program Bytes State O)
    (iv : State) (Q : Nat)
    (queries : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post)).1 ≤ Q)
    (H : Bytes → State)
    (unmarked : ¬ pairMarker coins salt labels
      (complete (Round174.stagedTable coins salt labels) H)) :
    let t := Round174.stagedTable coins salt labels
    let v := eval (complete t H) (Round174.honestPair (Round168.expand (Round168.decodeCoins coins)))
    lazyMean (Round87.capture (post v.2.1 v.2.2)) (Round167.cacheWrites v.1 t)
      (fun s => cleanSuffixScore labels iv Q (v.1 ++ s.1, s.2)) ≤ 0 := by
  intro t v
  have ht : t = Round174.stagedTable coins salt labels := rfl
  have hv : v = eval (complete t H)
      (Round174.honestPair (Round168.expand (Round168.decodeCoins coins))) := rfl
  clear_value v t
  have step : lazyMean (Round87.capture (post v.2.1 v.2.2)) (Round167.cacheWrites v.1 t)
      (fun s => cleanSuffixScore labels iv Q (v.1 ++ s.1, s.2)) ≤
      lazyMean (Round87.capture (post v.2.1 v.2.2)) (Round167.cacheWrites v.1 t) (fun _ => 0) := by
    apply Round164.table_score_mono
    intro H'
    by_contra pos
    have pos' := not_le.mp pos
    unfold cleanSuffixScore at pos'
    split_ifs at pos' with hc
    swap
    · exact lt_irrefl _ pos'
    obtain ⟨hclean, _⟩ := hc
    generalize hK' : complete (Round167.cacheWrites v.1 t) H' = K' at hclean
    have vlog : v.1 = Round174.pairLog (Round168.expand (Round168.decodeCoins coins))
        (complete t H) :=
      by rw [hv]; exact pair_log_fst (Round168.expand (Round168.decodeCoins coins)) (complete t H)
    have kcons : ∀ e ∈ v.1, complete t H e.1 = e.2 := by
      rw [vlog]; exact pair_consistent _ _
    have both := cw_complete (complete t H) t v.1 kcons
      (fun x a ht => by rw [complete_apply, ht]; rfl) H'
    rw [hK'] at both
    obtain ⟨agree, comp⟩ := both
    have hpair : eval K' (Round174.honestPair (Round168.expand (Round168.decodeCoins coins))) =
        eval (complete t H) (Round174.honestPair (Round168.expand (Round168.decodeCoins coins))) :=
      Round182.eval_agrees_on_log _ _ _ (fun e he => (agree e (by rw [hv]; exact he)).trans (kcons e (by rw [hv]; exact he)).symm)
    have phase : eval (complete t K') (phaseProgram coins salt
        (fun l r => Round87.capture (post l r))) =
        (v.1 ++ (eval K' (Round87.capture (post v.2.1 v.2.2))).1,
          (eval K' (Round87.capture (post v.2.1 v.2.2))).2) := by
      have e1 := Round179.staged_phase_eval coins salt labels good
        (fun l r => Round87.capture (post l r)) K'
      dsimp only at e1
      rw [← ht] at e1
      subst hv
      rw [e1, comp]
      simp only [Round174.twoCallProgram, eval_bind, hpair]
    have clean' : ¬ BinCombinedMerkleCollision.Coll iv Q
        (eval (complete t K') (phaseProgram coins salt (fun l r => Round87.capture (post l r)))) := by
      rw [phase]; exact hclean
    have mk := clean_pair_marker coins salt labels good iv Q post queries K'
      (by rw [← ht]; exact clean')
    rw [← ht,comp] at mk
    apply unmarked
    refine (pair_marker_congr coins salt labels _ K' ?_).mp mk
    rw [← ht,← vlog]; exact agree
  rw [Round123.lazyMean_const] at step
  exact step

/-! ## The domination with the marker -/

set_option linter.constructorNameAsVariable false in
/-- Round 183's `terminal_le_view_reference` with the tree-freshness marker
carried through: the clean terminal score of the original END-shaped experiment
is dominated by the honest-pair lazy law of the marked view reference. No
premise beyond round 183's. -/
theorem terminal_le_fresh_view_reference {O : Type} (coins : Fin Round168.coinCount)
    (salt : Fin Round168.Fixed.N → State) (labels : Fin Round174.B → State)
    (good : Function.Injective salt)
    (post : Reply → Reply → Program Bytes State O) (iv : State) (Q W : Nat)
    (queries : ∀ H, firstReads emptyTable (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins)) post)).1 ≤ Q)
    (windows : ∀ H, Round178.distinctW (eval H
      (Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
        (fun l r => Round87.capture (post l r)))).2.1 ≤ W) :
    lazyMean (phaseProgram coins salt (fun l r => Round87.capture (post l r)))
      (Round174.stagedTable coins salt labels) (cleanSuffixScore labels iv Q) ≤
    lazyMean (Round174.honestPair (Round168.expand (Round168.decodeCoins coins)))
      (Round174.stagedTable coins salt labels) (markedViewReference coins salt labels post Q W) := by
  rw [← staged_phase_law coins salt labels good _ (cleanSuffixScore labels iv Q)]
  have split : Round174.twoCallProgram (Round168.expand (Round168.decodeCoins coins))
      (fun l r => Round87.capture (post l r)) =
      bind (Round174.honestPair (Round168.expand (Round168.decodeCoins coins)))
        (fun r => Round87.capture (post r.1 r.2)) := by
    unfold Round174.twoCallProgram
    rfl
  rw [split, lazy_bind]
  apply Round164.table_score_mono
  intro H
  have inner : ∀ v : View Bytes State (Reply × Reply),
      lazyMean (Round87.capture (post v.2.1 v.2.2)) (Round167.cacheWrites v.1
        (Round174.stagedTable coins salt labels))
        (fun s => cleanSuffixScore labels iv Q (v.1 ++ s.1, s.2)) =
      Round183.suffixScore coins labels post iv Q (Round174.stagedTable coins salt labels) v := by
    intro v
    rw [Round183.capture_lazy]
    rfl
  by_cases m : pairMarker coins salt labels (complete (Round174.stagedTable coins salt labels) H)
  · have fr := (pair_fresh_iff coins salt labels H).mpr m
    show lazyMean _ _ _ ≤ markedViewReference coins salt labels post Q W _
    unfold markedViewReference
    rw [if_pos fr, Round184.view_reference_eq, inner]
    exact Round183.suffix_score_at coins salt labels good post iv Q W queries windows H
  · have nf : ¬ pairFresh coins salt labels (eval (complete (Round174.stagedTable coins salt labels) H)
        (Round174.honestPair (Round168.expand (Round168.decodeCoins coins)))) :=
      fun h => m ((pair_fresh_iff coins salt labels H).mp h)
    show lazyMean _ _ _ ≤ markedViewReference coins salt labels post Q W _
    unfold markedViewReference
    rw [if_neg nf]
    exact suffix_zero_of_unmarked coins salt labels good post iv Q queries H m

/-- The corrected remaining statement: round 183's `ViewReferenceTarget` with
the marked view reference. It is a Prop, assumed nowhere. -/
def ViewReferenceFreshTarget {O : Type} (post : Reply → Reply → Program Bytes State O)
    (W Q : Nat) : Prop :=
  mean (fun coins : Fin Round168.coinCount =>
    mean (fun salt : Fin Round168.Fixed.N → State =>
      if Function.Injective salt then
        mean (fun labels : Fin Round174.B → State =>
          lazyMean (Round174.honestPair (Round168.expand (Round168.decodeCoins coins)))
            (Round174.stagedTable coins salt labels) (markedViewReference coins salt labels post Q W))
      else 0)) ≤ threeTerm W Q

theorem interleaved_kernel_of_fresh_view_target (O : Type) (iv : State) (W Q : Nat)
    (target : ∀ post : Reply → Reply → Program Bytes State O, ViewReferenceFreshTarget post W Q) :
    InterleavedKernelTarget O iv W Q := by
  intro post queries windows
  refine le_trans ?_ (target post)
  apply mean_mono
  intro coins
  apply mean_mono
  intro salt
  by_cases good : Function.Injective salt
  · simp only [if_pos good]
    apply mean_mono
    intro labels
    exact terminal_le_fresh_view_reference coins salt labels good post iv Q W (queries coins)
      (windows coins)
  · simp only [if_neg good, le_refl]

#print axioms clean_pair_marker
#print axioms suffix_zero_of_unmarked
#print axioms terminal_le_fresh_view_reference
#print axioms interleaved_kernel_of_fresh_view_target
end AspisRR.Round185
end
