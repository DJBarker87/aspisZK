import AspisRR216Shift
import AspisRR215Count
import AspisRR77ChainedGuard

/-! Round 216, item 2 and 3 (the count): the decoded first reads of the erased `N`-call run, per
call, with the honest tree-node reads counted only on the shift-coincidence event.

Round 215 counted, per call, `(2^18 - 1) + 75` reads on which `decFinal` can start a decode: the
tree nodes, the 72 duplex-chain reads, the challenge read and the two reopened leaf reads.  Here:

* the challenge read (`bytes s ++ [1]`) and the 38 chain reads that are duplex advances
  (`bytes s ++ [2]`) are rejected at every table (`challenge_dead`, `advance_dead`); the other
  34 chain reads (the initialisation frame, row-zero and row absorbs, the reseed frame, the Q22
  absorbs) are counted (`chain_live_count`: `chainLive` holds for 34 of the 72 indices);
* the two reopened leaf reads are rejected (`decFinal_none_leaf`);
* a tree-node read of the honest call decodes at a table only if the table holds a cell whose
  answer is `shiftS left` (`node_decodes_anchor`), and `left` is the answer of an earlier entry of
  the same tree log; so if the trace does not satisfy `Ev` (two answers related by the shift),
  no honest tree-node read decodes (`indexed_count_zero`).

`joint_count`: for one honest call's simulator log, the decoded first reads at any table that
only holds cells of the full trace are at most `34 + nu`, where `nu >= 2^18 - 1` if `Ev` holds
on the full trace and `nu` is arbitrary otherwise.  `blocks_count_E` and `prodN_starts_E` carry
this through the blocks of the `N`-call run:

  decoded first reads of `prodN tape C` at most `Q_H + 34 n + [Ev of the trace] * n * (2^18 - 1)`.

Nothing here constrains what the adversary submits or queries; `AdvReads` is the existing
read-count premise. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round216
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round190 AspisRR.Round196 AspisRR.Round203
open DecodedFirstReadUnionBound

/-- The indices of the duplex chain whose read is not an advance input. -/
def chainLiveB (n : Nat) : Bool :=
  decide (n = 0 ∨ n = 1 ∨ n = 55 ∨ (n ≤ 54 ∧ n % 2 = 1) ∨ (55 < n ∧ n ≤ 64 ∧ n % 2 = 0) ∨
    (73 ≤ n ∧ n % 2 = 1))

theorem chain_live_count : ((List.range 72).filter chainLiveB).length = 34 := by decide

theorem chainLiveB_eq_true {n : Nat} (h : chainLiveB n = true) :
    n = 0 ∨ n = 1 ∨ n = 55 ∨ (n ≤ 54 ∧ n % 2 = 1) ∨ (55 < n ∧ n ≤ 64 ∧ n % 2 = 0) ∨
      (73 ≤ n ∧ n % 2 = 1) := by
  unfold chainLiveB at h
  exact of_decide_eq_true h

/-- Every index outside `chainLiveB` produces the advance input. -/
theorem producing_adv (x : Public) (c1 : State) (payload : Nat → Bytes) (n : Nat) (s : State)
    (h : chainLiveB n = false) :
    Round77.producingInput x c1 payload n s = AspisRR.Fixed.advanceInput s := by
  have h' : ¬ (n = 0 ∨ n = 1 ∨ n = 55 ∨ (n ≤ 54 ∧ n % 2 = 1) ∨ (55 < n ∧ n ≤ 64 ∧ n % 2 = 0) ∨
      (73 ≤ n ∧ n % 2 = 1)) := by
    intro hc
    have : chainLiveB n = true := by unfold chainLiveB; exact decide_eq_true hc
    rw [h] at this
    exact Bool.false_ne_true this
  unfold Round77.producingInput
  split_ifs <;> first | rfl | (exfalso; omega)

attribute [local instance] Classical.propDecidable

/-- A frame that is the duplex advance input of some state. -/
def AdvShape (b : Bytes) : Prop := ∃ s, b = AspisRR.Fixed.advanceInput s

/-- A frame that is the challenge input of some state. -/
def ChalShape (b : Bytes) : Prop := ∃ s, b = AspisRR.Fixed.challengeInput s

open AspisRR.Round215 in
/-- The addresses not known to be rejected by shape alone. -/
def liveD (b : Bytes) : Prop := ¬ (SamplerShape b ∨ LeafShape b ∨ AdvShape b ∨ ChalShape b)

open AspisRR.Round215 in
theorem hdead_liveD (b : Bytes) (h : ¬ liveD b) (T : Table Bytes State) :
    AspisRows40.FinalStarts.decFinal b T = none := by
  unfold liveD at h
  rw [not_not] at h
  rcases h with h | h | ⟨s, rfl⟩ | ⟨s, rfl⟩
  · exact decFinal_none_derivation b h T
  · exact decFinal_none_leaf b h T
  · exact advance_dead s T
  · exact challenge_dead s T

theorem starts_le_liveD (T : Table Bytes State) (tr : List (Bytes × State)) :
    decoderFirstReads AspisRows40.FinalStarts.decFinal T tr ≤
      (tr.filter (fun q => decide (liveD q.1))).length :=
  AspisRR.Round215.starts_le_live _ liveD hdead_liveD T tr

theorem liveD_not_of_adv (b : Bytes) (s : State) (h : b = AspisRR.Fixed.advanceInput s) :
    ¬ liveD b := fun hl => hl (Or.inr (Or.inr (Or.inl ⟨s, h⟩)))

theorem liveD_not_of_chal (b : Bytes) (s : State) (h : b = AspisRR.Fixed.challengeInput s) :
    ¬ liveD b := fun hl => hl (Or.inr (Or.inr (Or.inr ⟨s, h⟩)))

theorem liveD_not_of_leaf (b : Bytes) (h : AspisRR.Round215.LeafShape b) :
    ¬ liveD b := fun hl => hl (Or.inr (Or.inl h))

/-- The chain log has at most `34` entries that are not rejected by shape. -/
theorem build_filter (K : Bytes → State) (x : Public) (c1 : State) (payload : Nat → Bytes) :
    ∀ N, ((Round77.buildLog K x c1 payload N).filter (fun q => decide (liveD q.1))).length ≤
      ((List.range (N + 1)).filter chainLiveB).length := by
  intro N
  induction N with
  | zero =>
    have h1 : ((List.range (0 + 1)).filter chainLiveB).length = 1 := by decide
    rw [h1]
    refine (List.length_filter_le _ _).trans ?_
    simp [Round77.buildLog]
  | succ N ih =>
    rw [Round77.buildLog, List.filter_append, List.length_append, List.range_succ,
      List.filter_append, List.length_append]
    have hent : (([(Round77.producingInput x c1 payload (N + 1)
          (Round77.buildState K x c1 payload N), Round77.buildState K x c1 payload (N + 1))] :
          List (Bytes × State)).filter (fun q => decide (liveD q.1))).length ≤
        (([N + 1] : List Nat).filter chainLiveB).length := by
      by_cases hc : chainLiveB (N + 1) = true
      · have : (([N + 1] : List Nat).filter chainLiveB).length = 1 := by simp [hc]
        rw [this]
        exact (List.length_filter_le _ _).trans (by simp)
      · have hf : chainLiveB (N + 1) = false := by simpa using hc
        have hnl : ¬ liveD (Round77.producingInput x c1 payload (N + 1)
            (Round77.buildState K x c1 payload N)) := by
          rw [producing_adv x c1 payload (N + 1) _ hf]
          exact liveD_not_of_adv _ _ rfl
        have hd : decide (liveD (Round77.producingInput x c1 payload (N + 1)
            (Round77.buildState K x c1 payload N))) = false := decide_eq_false hnl
        simp [List.filter_cons, hd]
    omega

theorem applyTrace_mem (t : Table Bytes State) (tr : List (Bytes × State)) :
    ∀ (a : Bytes) (v : State), applyTrace t tr a = some v → t a = some v ∨ (a, v) ∈ tr := by
  induction tr generalizing t with
  | nil => intro a v h; exact Or.inl h
  | cons q rest ih =>
    obtain ⟨i, w⟩ := q
    intro a v h
    have h' := ih (put t i w) a v h
    by_cases hai : a = i
    · subst hai
      rcases h' with h' | h'
      · simp only [put, if_true] at h'
        have : w = v := Option.some.inj h'
        subst this
        exact Or.inr (List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_of_mem _ h')
    · rcases h' with h' | h'
      · simp only [put, hai, if_false] at h'
        exact Or.inl h'
      · exact Or.inr (List.mem_cons_of_mem _ h')

theorem applyTrace_append (t : Table Bytes State) (A B : List (Bytes × State)) :
    applyTrace t (A ++ B) = applyTrace (applyTrace t A) B := by
  induction A generalizing t with
  | nil => rfl
  | cons q rest ih =>
    obtain ⟨i, w⟩ := q
    simp only [List.cons_append, applyTrace]
    exact ih _

theorem applyTrace_cover (t : Table Bytes State) (full tr : List (Bytes × State))
    (htab : ∀ a v, t a = some v → (a, v) ∈ full) (hsub : ∀ q ∈ tr, q ∈ full) :
    ∀ a v, applyTrace t tr a = some v → (a, v) ∈ full := by
  intro a v h
  rcases applyTrace_mem t tr a v h with h1 | h1
  · exact htab a v h1
  · exact hsub _ h1

theorem indexedValue_mem (σ : Leaf → Nat → State) (b : Leaf) (K : Bytes → State) :
    ∀ n i, ∃ c, (c, Round163Core.indexedValue σ b K n i) ∈ Round163Core.indexedLog σ b K n i := by
  intro n
  cases n with
  | zero =>
    intro i
    exact ⟨Round163Core.indexedAddress σ b i,
      by simp [Round163Core.indexedLog, Round163Core.indexedValue]⟩
  | succ n =>
    intro i
    exact ⟨AspisRR.Fixed.nodeAddress (Round163Core.indexedValue σ b K n (2 * i))
      (Round163Core.indexedValue σ b K n (2 * i + 1)), by simp [Round163Core.indexedLog]⟩

/-- Without the shift coincidence on the full trace, no honest tree read of an indexed tree
decodes. -/
theorem indexed_count_zero (σ : Leaf → Nat → State) (b : Leaf) (K : Bytes → State)
    (full : List (Bytes × State)) (hE : ¬ Ev full) :
    ∀ n i (t : Table Bytes State), (∀ a v, t a = some v → (a, v) ∈ full) →
      (∀ q ∈ Round163Core.indexedLog σ b K n i, q ∈ full) →
      decoderFirstReads AspisRows40.FinalStarts.decFinal t
        (Round163Core.indexedLog σ b K n i) = 0 := by
  intro n
  induction n with
  | zero =>
    intro i t htab hsub
    have hd := AspisRR.Round215.decFinal_none_leaf _
      (AspisRR.Round215.indexedAddress_leafShape σ b i) t
    simp [Round163Core.indexedLog, decoderFirstReads, hd]
  | succ n ih =>
    intro i t htab hsub
    have hA : ∀ q ∈ Round163Core.indexedLog σ b K n (2 * i), q ∈ full :=
      fun q hq => hsub q (by simp [Round163Core.indexedLog, hq])
    have hB : ∀ q ∈ Round163Core.indexedLog σ b K n (2 * i + 1), q ∈ full :=
      fun q hq => hsub q (by simp [Round163Core.indexedLog, hq])
    have h1 := ih (2 * i) t htab hA
    have tabA := applyTrace_cover t full _ htab hA
    have h2 := ih (2 * i + 1) (applyTrace t (Round163Core.indexedLog σ b K n (2 * i))) tabA hB
    have tabAB := applyTrace_cover (applyTrace t (Round163Core.indexedLog σ b K n (2 * i))) full
      (Round163Core.indexedLog σ b K n (2 * i + 1)) tabA hB
    obtain ⟨c, hc⟩ := indexedValue_mem σ b K n (2 * i)
    have hnode : AspisRows40.FinalStarts.decFinal
        (AspisRR.Fixed.nodeAddress (Round163Core.indexedValue σ b K n (2 * i))
          (Round163Core.indexedValue σ b K n (2 * i + 1)))
        (applyTrace (applyTrace t (Round163Core.indexedLog σ b K n (2 * i)))
          (Round163Core.indexedLog σ b K n (2 * i + 1))) = none := by
      by_contra hne
      obtain ⟨b', hb'⟩ := node_decodes_anchor _ _ _ hne
      have hmem := tabAB b' _ hb'
      exact hE ⟨_, hmem, (c, Round163Core.indexedValue σ b K n (2 * i)), hA _ hc, rfl⟩
    simp only [Round163Core.indexedLog]
    rw [decoderFirstReads_append, decoderFirstReads_append, h1, h2, applyTrace_append]
    simp [decoderFirstReads, hnode]

/-- One honest call's simulator log: at most `34 + nu` decoded first reads at any table whose
cells all lie in the full trace, where `nu` is at least `2^18 - 1` when `Ev` holds on it. -/
theorem joint_count (σ : Leaf → Nat → State) (b : Leaf) (K : Bytes → State) (x : Public)
    (full : List (Bytes × State)) (ν : Nat) (hν : Ev full → 262143 ≤ ν)
    (t : Table Bytes State) (htab : ∀ a v, t a = some v → (a, v) ∈ full)
    (hsub : ∀ q ∈ Round163Core.jointLog σ b 18 K x, q ∈ full) :
    decoderFirstReads AspisRows40.FinalStarts.decFinal t (Round163Core.jointLog σ b 18 K x) ≤
      34 + ν := by
  have hsubI : ∀ q ∈ Round163Core.indexedLog σ b K 18 0, q ∈ full :=
    fun q hq => hsub q (by simp [Round163Core.jointLog, hq])
  unfold Round163Core.jointLog
  rw [decoderFirstReads_append, decoderFirstReads_append]
  have hI : decoderFirstReads AspisRows40.FinalStarts.decFinal t
      (Round163Core.indexedLog σ b K 18 0) ≤ ν := by
    by_cases hE : Ev full
    · have h1 := AspisRR.Round215.starts_le_liveB t (Round163Core.indexedLog σ b K 18 0)
      have h2 := AspisRR.Round215.indexed_live σ b K 18 0
      have h3 := hν hE
      have h4 : 2 ^ 18 - 1 = 262143 := by norm_num
      rw [h4] at h2
      omega
    · rw [indexed_count_zero σ b K full hE 18 0 t htab hsubI]
      exact Nat.zero_le _
  have hB : decoderFirstReads AspisRows40.FinalStarts.decFinal
      (applyTrace t (Round163Core.indexedLog σ b K 18 0))
      (Round77.buildLog K x (Round163Core.indexedValue σ b K 18 0) Round87.payload 71) ≤ 34 := by
    refine (starts_le_liveD _ _).trans ((build_filter _ _ _ _ 71).trans ?_)
    exact le_of_eq chain_live_count
  have hT : decoderFirstReads AspisRows40.FinalStarts.decFinal
      (applyTrace t (Round163Core.indexedLog σ b K 18 0 ++
        Round77.buildLog K x (Round163Core.indexedValue σ b K 18 0) Round87.payload 71))
      [(AspisRR.Fixed.challengeInput (Round77.buildState K x
          (Round163Core.indexedValue σ b K 18 0) Round87.payload 71),
        K (AspisRR.Fixed.challengeInput (Round77.buildState K x
          (Round163Core.indexedValue σ b K 18 0) Round87.payload 71))),
       (Round163Core.indexedAddress σ b 0, K (Round163Core.indexedAddress σ b 0)),
       (Round163Core.indexedAddress σ b 1, K (Round163Core.indexedAddress σ b 1))] = 0 := by
    apply Nat.eq_zero_of_le_zero
    refine (starts_le_liveD _ _).trans (le_of_eq ?_)
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro q hq hd
    have hl := of_decide_eq_true hd
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact liveD_not_of_chal _ _ rfl hl
    · exact liveD_not_of_leaf _ (AspisRR.Round215.indexedAddress_leafShape σ b 0) hl
    · exact liveD_not_of_leaf _ (AspisRR.Round215.indexedAddress_leafShape σ b 1) hl
  rw [hT]
  omega

/-- The number of honest calls of a block list. -/
def callCount (bs : List Blk) : Nat := (bs.filter Blk.isCall).length

/-- The number of adversary-origin entries of a block list. -/
def advCount (bs : List Blk) : Nat :=
  ((bs.flatMap Blk.orig).filter (fun o => o = VisitTrace.Origin.adversary)).length

theorem callCount_adv (L : List (Bytes × State)) (bs : List Blk) :
    callCount (Blk.adv L :: bs) = callCount bs := by
  simp [callCount, Blk.isCall, List.filter_cons]

theorem callCount_call (S CL : List (Bytes × State)) (v : Invocation SRun) (bs : List Blk) :
    callCount (Blk.call S CL v :: bs) = callCount bs + 1 := by
  simp [callCount, Blk.isCall, List.filter_cons]

theorem advCount_adv (L : List (Bytes × State)) (bs : List Blk) :
    advCount (Blk.adv L :: bs) = L.length + advCount bs := by
  simp [advCount, Blk.orig, List.filter_append, List.filter_replicate]

theorem advCount_call (S CL : List (Bytes × State)) (v : Invocation SRun) (bs : List Blk) :
    advCount (Blk.call S CL v :: bs) = advCount bs := by
  simp [advCount, Blk.orig, List.filter_append, List.filter_replicate]

/-- The decoded first reads of the blocks of an `N`-call run, at a table whose cells and whose
blocks lie in the full trace. -/
theorem blocks_count_E (tape : Nat → State) (H : Bytes → State)
    (full : List (Bytes × State)) (ν : Nat) (hν : Ev full → 262143 ≤ ν) :
    ∀ (bs : List Blk) (k : Nat), Good tape H bs k →
      ∀ (t : Table Bytes State), (∀ a v, t a = some v → (a, v) ∈ full) →
      (∀ q ∈ bs.flatMap Blk.log, q ∈ full) →
      decoderFirstReads AspisRows40.FinalStarts.decFinal t (bs.flatMap Blk.log) ≤
        advCount bs + callCount bs * (34 + ν) := by
  intro bs
  induction bs with
  | nil => intro k _ t _ _; simp [advCount, callCount, decoderFirstReads]
  | cons b bs ih =>
    intro k g t htab hsub
    cases b with
    | adv L =>
      have hL : ∀ q ∈ L, q ∈ full := fun q hq => hsub q (by simp [Blk.log, hq])
      have hR : ∀ q ∈ bs.flatMap Blk.log, q ∈ full :=
        fun q hq => hsub q (by simp [hq])
      have ih' := ih k g (applyTrace t L) (applyTrace_cover t full L htab hL) hR
      have hq := DecoderQueryAccounting.starts_le_queries AspisRows40.FinalStarts.decFinal t L
      simp only [List.flatMap_cons, Blk.log]
      rw [decoderFirstReads_append, advCount_adv, callCount_adv]
      omega
    | call S CL v =>
      obtain ⟨hS, _, _, _, hCL, _, g'⟩ := g
      have hSs : ∀ q ∈ S, q ∈ full := fun q hq => hsub q (by simp [Blk.log, hq])
      have hCs : ∀ q ∈ CL, q ∈ full := fun q hq => hsub q (by simp [Blk.log, hq])
      have hR : ∀ q ∈ bs.flatMap Blk.log, q ∈ full :=
        fun q hq => hsub q (by simp [hq])
      have lS : decoderFirstReads AspisRows40.FinalStarts.decFinal t S = 0 := by
        apply Nat.eq_zero_of_le_zero
        refine (AspisRR.Round215.starts_le_liveB t S).trans (le_of_eq ?_)
        have := AspisRR.Round215.sampler_live tape H k
        rw [← hS] at this
        exact this
      have tabS := applyTrace_cover t full S htab hSs
      have lC : decoderFirstReads AspisRows40.FinalStarts.decFinal (applyTrace t S) CL ≤ 34 + ν := by
        rw [hCL] at hCs ⊢
        exact joint_count _ _ H Round155.fixedPublic full ν hν (applyTrace t S) tabS hCs
      have tabSC := applyTrace_cover (applyTrace t S) full CL tabS hCs
      have ih' := ih (k + 1) g' (applyTrace (applyTrace t S) CL) tabSC hR
      simp only [List.flatMap_cons, Blk.log]
      rw [decoderFirstReads_append, decoderFirstReads_append, advCount_call, callCount_call,
        applyTrace_append]
      rw [lS]
      have e : (callCount bs + 1) * (34 + ν) = callCount bs * (34 + ν) + (34 + ν) := by ring
      omega

theorem starts_E_of_blocks (tape : Nat → State) (H : Bytes → State) (bs : List Blk)
    (hg : Good tape H bs 0) :
    decoderFirstReads AspisRows40.FinalStarts.decFinal emptyTable (bs.flatMap Blk.log) ≤
      advCount bs + callCount bs * 34 +
        (if Ev (bs.flatMap Blk.log) then callCount bs * 262143 else 0) := by
  have h := blocks_count_E tape H (bs.flatMap Blk.log)
    (if Ev (bs.flatMap Blk.log) then 262143 else 0) (by intro hE; rw [if_pos hE])
    bs 0 hg emptyTable (by intro a v h; simp [emptyTable] at h) (fun q hq => hq)
  by_cases hE : Ev (bs.flatMap Blk.log)
  · rw [if_pos hE] at h ⊢
    simp only [Nat.mul_add] at h
    omega
  · rw [if_neg hE] at h ⊢
    simpa using h

/-- The decoded first reads of the prover of the `N`-call endpoint: at most the adversary's
reads, `34` per honest call, and `2^18 - 1` per honest call if the trace satisfies `Ev`. -/
theorem prodN_starts_E {n : Nat} (tape : Nat → State) (C : CampN n) (H : Bytes → State)
    (Q_H : Nat) (adv : AdvReads tape C H Q_H) :
    decoderFirstReads AspisRows40.FinalStarts.decFinal emptyTable
      (eval H (RoundKS1.prodN tape C)).1 ≤
      Q_H + n * 34 + (if Ev (eval H (RoundKS1.prodN tape C)).1 then n * 262143 else 0) := by
  obtain ⟨l, o, _, cnt, g⟩ := canon_facts tape H C 0 0 [] [] 0 Round168.Fixed.initial rfl
  unfold AdvReads at adv
  unfold GR at l o
  rw [o] at adv
  generalize canonBlocks tape H 0 C Round168.Fixed.initial = bs at l adv cnt g
  rw [RoundKS1.prodN_eval]
  dsimp only
  rw [l]
  have hb := starts_E_of_blocks tape H bs g
  have e1 : callCount bs = n := cnt
  have e2 : advCount bs ≤ Q_H := adv
  rw [e1] at hb
  split_ifs at hb ⊢ <;> omega

#print axioms chain_live_count
#print axioms build_filter
#print axioms applyTrace_mem
#print axioms indexed_count_zero
#print axioms joint_count
#print axioms blocks_count_E
#print axioms starts_E_of_blocks
#print axioms prodN_starts_E
#print axioms producing_adv
end AspisRR.Round216
end
