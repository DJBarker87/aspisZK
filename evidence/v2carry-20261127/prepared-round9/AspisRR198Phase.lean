import AspisRR198Stage
import AspisRR173Phases
import AspisRR196_195Blocks
import AspisRR196_195Revert

/-! Round 198, item 1 (second part): the phase law of the `N`-call run as a recursion on
the campaign, and its form on the staged oracle.

* `callPhases`, `phasedLog`: the read list of the run, call by call, by recursion on
  `C : CampN n`. An adversary read is one entry; an honest call contributes its sampler
  segment, then its three phases (tree, public semantic rows and challenge, the two
  opening replays) computed from the history at the call. `phasedLog_eq` identifies it
  with the flattened canonical blocks of round 194, and `genN_phase_log` with the log
  of `genN` up to the terminal verifier tail. No tape, oracle, decoder or campaign is
  restricted.
* `indexed_congr`: the tree and its read list depend on the salts of the call only
  through the salts at the `2^18` leaf positions.
* `staged_call_block`: on the complete staged oracle of a tape with distinct seeds and
  injective salts, every call block of the canonical run has as its salts the sampled
  vector `(tau a).2` of that call (a function of the carrier, not of the history), and
  its read list is `callPhases` of those salts (`callPhases_sig`).
* `leaf_label_staged`: the leaf value of a hidden position `p >= 2` of call `a` is the
  sampled label `labels (hiddenN n a p)` of round 197's carrier.
This is a model statement about `genN`; it bounds no probability. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round198
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round191 AspisRR.Round196
attribute [local instance] Classical.propDecidable

/-- The read list of one honest call after its sampler: tree, public semantic phase,
the two opening replays. -/
def callPhases (σ : Leaf → Nat → State) (b : Leaf) (K : Bytes → State) :
    List (Bytes × State) :=
  Round163Core.indexedLog σ b K 18 0 ++
    AspisRR.Round173.semanticLog K Round155.fixedPublic (Round163Core.indexedValue σ b K 18 0) ++
    [(Round163Core.indexedAddress σ b 0, K (Round163Core.indexedAddress σ b 0)),
     (Round163Core.indexedAddress σ b 1, K (Round163Core.indexedAddress σ b 1))]

/-- The read list of the game, call by call, by recursion on the campaign: `k` is the
index of the next honest call and `h` the history. -/
def phasedLog (tape : Nat → State) (K : Bytes → State) :
    {n : Nat} → Nat → CampN n → History → List (Bytes × State)
  | _, _, .submit P, _ => (eval K P).1
  | _, k, .ask a f, h =>
      (a, K a) :: phasedLog tape K k (f (K a))
        ⟨put h.table a (K a), h.log ++ [(a, K a)], h.replies⟩
  | _, k, .call f, h =>
      (stepP tape K k).1 ++
        (callPhases (saltsN tape (stepHx (stepP tape K k) h))
            (baseN (stepHx (stepP tape K k) h).replies.length) K ++
          phasedLog tape K (k+1) (f (stepC tape K (stepHx (stepP tape K k) h)).2.reply)
            (stepH' (stepHx (stepP tape K k) h) (stepC tape K (stepHx (stepP tape K k) h))))

theorem stepC_log (tape : Nat → State) (K : Bytes → State) (hx : History) :
    (stepC tape K hx).1 = callPhases (saltsN tape hx) (baseN hx.replies.length) K := by
  unfold stepC
  rw [callN_eval]
  exact AspisRR.Round173.joint_phase_factorization _ _ _ _ _

theorem phasedLog_eq (tape : Nat → State) (K : Bytes → State) :
    ∀ {n : Nat} (C : CampN n) (k : Nat) (h : History),
      phasedLog tape K k C h = (canonBlocks tape K k C h).flatMap Blk.log := by
  intro n C
  induction C with
  | submit P =>
    intro k h
    simp only [phasedLog, canonBlocks, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Blk.log]
  | ask a f ih =>
    intro k h
    simp only [phasedLog, canonBlocks, List.flatMap_cons, Blk.log, List.singleton_append]
    rw [ih]
  | call f ih =>
    intro k h
    simp only [phasedLog, canonBlocks, List.flatMap_cons, Blk.log, List.append_assoc]
    rw [ih, stepC_log]

/-- The log of the `N`-call experiment: the phased log of the game, then the terminal
verifier's reads. -/
theorem genN_phase_log {n : Nat} (tape : Nat → State) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (K : Bytes → State) :
    ∃ V : List (Bytes × State),
      (run K (genN tape C D)).1 = phasedLog tape K 0 C Round168.Fixed.initial ++ V := by
  obtain ⟨V, lg, _⟩ := genN_canon tape C D K
  refine ⟨V, ?_⟩
  rw [lg, phasedLog_eq]

/-! ### The tree depends on the salts only at its leaf positions -/

theorem indexed_congr (σ σ' : Leaf → Nat → State) (b : Leaf) (K : Bytes → State) :
    ∀ (m i : Nat), (∀ j, i * 2^m ≤ j → j < (i+1) * 2^m → σ b j = σ' b j) →
      Round163Core.indexedValue σ b K m i = Round163Core.indexedValue σ' b K m i ∧
      Round163Core.indexedLog σ b K m i = Round163Core.indexedLog σ' b K m i := by
  intro m
  induction m with
  | zero =>
    intro i h
    have e : σ b i = σ' b i := h i (by simp) (by simp)
    simp only [Round163Core.indexedValue, Round163Core.indexedLog, indexedAddress_LA, e, and_self]
  | succ m ih =>
    intro i h
    have e1 : i * 2^(m+1) = 2*i*2^m := by ring
    have e2 : (i+1) * 2^(m+1) = 2*i*2^m + 2*2^m := by ring
    have e3 : (2*i+1)*2^m = 2*i*2^m + 2^m := by ring
    have e4 : (2*i+1+1)*2^m = 2*i*2^m + 2*2^m := by ring
    have L := ih (2*i) (fun j h1 h2 => h j (by omega) (by omega))
    have R := ih (2*i+1) (fun j h1 h2 => h j (by omega) (by omega))
    simp only [Round163Core.indexedValue, Round163Core.indexedLog, L.1, L.2, R.1, R.2, and_self]

theorem callPhases_congr (σ σ' : Leaf → Nat → State) (b : Leaf) (K : Bytes → State)
    (h : ∀ j, j < 2^18 → σ b j = σ' b j) : callPhases σ b K = callPhases σ' b K := by
  have t := indexed_congr σ σ' b K 18 0 (fun j _ h2 => h j (by simpa using h2))
  have a0 : σ b 0 = σ' b 0 := h 0 (by norm_num)
  have a1 : σ b 1 = σ' b 1 := h 1 (by norm_num)
  simp only [callPhases, indexedAddress_LA, t.1, t.2, a0, a1]

/-! ### The staged oracle -/

/-- The salts of call `a` as a function of the carrier alone. -/
def sigT {n : Nat} (τ : Fin n → Coord) (a : Fin n) : Leaf → Nat → State :=
  fun _ i => if h : i < KK then (τ a).2 ⟨i, h⟩ else 0

theorem vals_eq {n : Nat} (τ : Fin n → Coord) (a : Fin n) (p : Fin KK) :
    (tauEquiv n τ).2 (finProdFinEquiv (a, p)) = (τ a).2 p := by
  simp only [tauEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply]

/-- The complete staged oracle over the background `H`. -/
def Kst {n : Nat} (τ : Fin n → Coord) (labels : Fin (Bc n) → State) (H : Bytes → State) :
    Bytes → State :=
  complete (stagedTau τ labels) H

theorem Kst_derivation {n : Nat} (τ : Fin n → Coord) (hg : GoodTape n (tapeOf τ))
    (inj : Function.Injective (tauEquiv n τ).2) (labels : Fin (Bc n) → State)
    (H : Bytes → State) (a : Fin n) (p : Fin KK) :
    Kst τ labels H (deriveN (tapeOf τ) a p) = (τ a).2 p := by
  have := staged_derivation (tapeOf τ) hg (tauEquiv n τ).2 inj labels H a p
  rw [vals_eq] at this
  exact this

/-- The leaf value of hidden position `p >= 2` of call `a` is the sampled label. -/
theorem leaf_label_staged {n : Nat} (τ : Fin n → Coord) (hg : GoodTape n (tapeOf τ))
    (inj : Function.Injective (tauEquiv n τ).2) (labels : Fin (Bc n) → State)
    (H : Bytes → State) (a : Fin n) (p : Fin KK) (h : 2 ≤ p.val) :
    Kst τ labels H (LA ((τ a).2 p)) = labels (AspisRR.Round197.hiddenN n a p h) := by
  have := staged_hidden (tapeOf τ) hg (tauEquiv n τ).2 inj labels H a p h
  rw [vals_eq] at this
  exact this

theorem sampler_mem (t : Nat → State) (K : Bytes → State) (a : Nat) (i : Fin KK) :
    deriveN t a i ∈ (eval K (sampleN t a 0)).1.map Prod.fst := by
  rw [sampleN_eval]
  apply List.mem_map.mpr
  refine ⟨(deriveN t a i, K (deriveN t a i)), ?_, rfl⟩
  apply List.mem_append_left
  apply List.mem_map.mpr
  refine ⟨deriveN t a i, ?_, rfl⟩
  unfold inputsN
  exact List.mem_ofFn.mpr ⟨i, rfl⟩

/-- Generic attempt index of the base leaf, free of any concrete table. -/
theorem baseN_attempt (k : Nat) : (baseN k).instanceId.attempt = k := rfl

/-- Generic salt readback from the history table, free of any concrete tape. -/
theorem saltsN_of_table (tape : Nat → State) (h : History) (a i : Nat) (x : State)
    (tab : h.table (deriveN tape a i) = some x) : saltsN tape h (baseN a) i = x := by
  unfold saltsN
  rw [baseN_attempt, tab]
  rfl

/-- Every call block of the canonical run on the staged oracle: the history holds the
sampled salts of the call (`salts`), and the call's reads are the three phases of
those salts (`log`). -/
theorem staged_call_block {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder)
    (τ : Fin n → Coord) (hg : GoodTape n (tapeOf τ))
    (inj : Function.Injective (tauEquiv n τ).2) (labels : Fin (Bc n) → State)
    (H : Bytes → State) (pre post : List Blk) (S CL : List (Bytes × State))
    (v : Invocation SRun)
    (eq : cb (tapeOf τ) (Kst τ labels H) C = pre ++ Blk.call S CL v :: post) :
    ∃ hk : (pre.filter Blk.isCall).length < n,
      (∀ i : Fin KK, saltsN (tapeOf τ) v.history (baseN (pre.filter Blk.isCall).length) i =
        (τ ⟨(pre.filter Blk.isCall).length, hk⟩).2 i) ∧
      CL = callPhases (sigT τ ⟨(pre.filter Blk.isCall).length, hk⟩)
        (baseN (pre.filter Blk.isCall).length) (Kst τ labels H) := by
  obtain ⟨V, lg, og, vis, cnt, g⟩ := genN_canon (tapeOf τ) C D (Kst τ labels H)
  have g' := g
  have cnt' := cnt
  rw [eq] at g' cnt'
  obtain ⟨hS, _, hr, _, hCL, _⟩ := good_split (tapeOf τ) (Kst τ labels H) pre post S CL v 0 g'
  simp only [Nat.zero_add] at hS hr hCL
  have lt : (pre.filter Blk.isCall).length < n := by
    rw [← cnt']; simp [List.filter_append, List.filter_cons, Blk.isCall]
  have mem : Blk.call S CL v ∈ canonBlocks (tapeOf τ) (Kst τ labels H) 0 C
      Round168.Fixed.initial := by
    have : canonBlocks (tapeOf τ) (Kst τ labels H) 0 C Round168.Fixed.initial =
        pre ++ Blk.call S CL v :: post := eq
    rw [this]
    simp
  have sal : ∀ i : Fin KK, saltsN (tapeOf τ) v.history (baseN (pre.filter Blk.isCall).length) i =
      (τ ⟨(pre.filter Blk.isCall).length, lt⟩).2 i := by
    intro i
    have tab := canon_table (tapeOf τ) (Kst τ labels H) C 0 Round168.Fixed.initial S CL v mem
      (deriveN (tapeOf τ) (pre.filter Blk.isCall).length i) (by
        rw [hS]; exact sampler_mem _ _ _ _)
    exact (saltsN_of_table _ _ _ _ _ tab).trans (Kst_derivation τ hg inj labels H ⟨_, lt⟩ i)
  refine ⟨lt, sal, ?_⟩
  have fac := AspisRR.Round173.joint_phase_factorization
    (saltsN (tapeOf τ) v.history) (baseN (pre.filter Blk.isCall).length) (Kst τ labels H) 18
    Round155.fixedPublic
  rw [hCL, fac]
  apply callPhases_congr
  intro j hj
  have hj' : j < KK := by simpa [KK] using hj
  simp only [sigT, dif_pos hj']
  exact sal ⟨j, hj'⟩

#print axioms stepC_log
#print axioms phasedLog_eq
#print axioms genN_phase_log
#print axioms indexed_congr
#print axioms callPhases_congr
#print axioms Kst_derivation
#print axioms leaf_label_staged
#print axioms sampler_mem
#print axioms staged_call_block
end AspisRR.Round198
end
