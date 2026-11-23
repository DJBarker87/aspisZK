import AspisRR222Rows
import AspisRR77ChainedGuard

/-! Round 222, item 1, part B: segment lemmas.  A row's read list extends a classified log; every
read of the segment is a step of a `ChainAt` chain (or a squeeze at a challenge phase). -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round222
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.Round77

/-- A read of the log is a step of a chain (some phase, at its own index), or a squeeze of a
state reached by a chain at a challenge phase. -/
def RowRead (x : AspisRR.Public) (V : List (Bytes × State)) (c1 : State) (pl : Nat → Bytes)
    (i : Nat) (a : Bytes) (u : State) : Prop :=
  (∃ n, n ≤ 88 ∧ ChainAt x V c1 pl n i u) ∨
  ∃ s n j, a = Fixed.challengeInput s ∧ ChallengePhase n ∧ j < i ∧ ChainAt x V c1 pl n j s

def Classified (x : AspisRR.Public) (V : List (Bytes × State)) (c1 : State) (pl : Nat → Bytes) : Prop :=
  ∀ i a u, V[i]? = some (a,u) → RowRead x V c1 pl i a u

theorem RowRead.append {x : AspisRR.Public} {V : List (Bytes × State)} {c1 : State} {pl : Nat → Bytes}
    {i : Nat} {a : Bytes} {u : State} (T : List (Bytes × State)) (h : RowRead x V c1 pl i a u) :
    RowRead x (V ++ T) c1 pl i a u := by
  rcases h with ⟨n,hn,c⟩ | ⟨s,n,j,ha,hp,hj,c⟩
  · exact Or.inl ⟨n,hn,chain_append x V T c1 pl n i u c⟩
  · exact Or.inr ⟨s,n,j,ha,hp,hj,chain_append x V T c1 pl n j s c⟩

theorem chain_idx {x : AspisRR.Public} {V : List (Bytes × State)} {c1 : State} {pl : Nat → Bytes}
    {n j : Nat} {s : State} (c : ChainAt x V c1 pl n j s) : ∃ a, V[j]? = some (a,s) := by
  cases c with
  | start _ _ read => exact ⟨_, read⟩
  | step _ _ _ _ _ _ _ _ read => exact ⟨_, read⟩
  | resume32 _ _ _ _ _ _ _ _ read => exact ⟨_, read⟩

theorem chain_idx_lt {x : AspisRR.Public} {V : List (Bytes × State)} {c1 : State} {pl : Nat → Bytes}
    {n j : Nat} {s : State} (c : ChainAt x V c1 pl n j s) : j < V.length := by
  obtain ⟨a, h⟩ := chain_idx c
  exact (List.getElem?_eq_some_iff.mp h).1

theorem Classified.extend {x : AspisRR.Public} {V : List (Bytes × State)} {c1 : State} {pl : Nat → Bytes}
    (hV : Classified x V c1 pl) (S : List (Bytes × State))
    (hS : ∀ k a u, S[k]? = some (a,u) → RowRead x (V ++ S) c1 pl (V.length + k) a u) :
    Classified x (V ++ S) c1 pl := by
  intro i a u h
  by_cases hi : i < V.length
  · rw [List.getElem?_append_left hi] at h
    exact (hV i a u h).append S
  · have hk : i = V.length + (i - V.length) := by omega
    rw [List.getElem?_append_right (by omega)] at h
    rw [hk]
    exact hS _ a u h

theorem step_seg (x : AspisRR.Public) (W S : List (Bytes × State)) (c1 : State) (pl : Nat → Bytes)
    (n j k : Nat) (s t : State) (prior : ChainAt x W c1 pl n j s) (hn : n < 88)
    (read : S[k]? = some (producingInput x c1 pl (n+1) s, t)) :
    ChainAt x (W ++ S) c1 pl (n+1) (W.length + k) t := by
  have hj := chain_idx_lt prior
  exact ChainAt.step n j (W.length + k) s t (chain_append x W S c1 pl n j s prior) (by omega) hn
    (by rw [List.getElem?_append_right (by omega)]; simpa using read)

theorem squeeze_seg (x : AspisRR.Public) (W S : List (Bytes × State)) (c1 : State) (pl : Nat → Bytes)
    (n j k : Nat) (s t : State) (prior : ChainAt x W c1 pl n j s) (hp : ChallengePhase n) :
    RowRead x (W ++ S) c1 pl (W.length + k) (Fixed.challengeInput s) t := by
  have hj := chain_idx_lt prior
  exact Or.inr ⟨s, n, j, rfl, hp, by omega, chain_append x W S c1 pl n j s prior⟩

/-- Reach: a chain of the log reaches phase `n` at state `s`. -/
def Reach (x : AspisRR.Public) (V : List (Bytes × State)) (c1 : State) (pl : Nat → Bytes)
    (n : Nat) (s : State) : Prop := ∃ j, ChainAt x V c1 pl n j s

theorem Reach.append {x : AspisRR.Public} {V : List (Bytes × State)} {c1 : State} {pl : Nat → Bytes}
    {n : Nat} {s : State} (T : List (Bytes × State)) (h : Reach x V c1 pl n s) :
    Reach x (V ++ T) c1 pl n s := by
  obtain ⟨j, c⟩ := h
  exact ⟨j, chain_append x V T c1 pl n j s c⟩

/-- The three reads of an ordinary row. -/
def plainSeg (H : Bytes → State) (s : State) (i : Nat) (m : Bytes) : List (Bytes × State) :=
  [(RawTranscriptFrameBytes.absorb s i m, H (RawTranscriptFrameBytes.absorb s i m)),
   (squeeze (bytes (H (RawTranscriptFrameBytes.absorb s i m))),
     H (squeeze (bytes (H (RawTranscriptFrameBytes.absorb s i m))))),
   (advance (bytes (H (RawTranscriptFrameBytes.absorb s i m))),
     H (advance (bytes (H (RawTranscriptFrameBytes.absorb s i m)))))]

/-- The state after an ordinary row. -/
def plainEnd (H : Bytes → State) (s : State) (i : Nat) (m : Bytes) : State :=
  H (advance (bytes (H (RawTranscriptFrameBytes.absorb s i m))))

theorem plain_step_gen (x : AspisRR.Public) (H : Bytes → State) (c1 : State) (pl : Nat → Bytes)
    (W : List (Bytes × State)) (hW : Classified x W c1 pl)
    (a i : Nat) (s : State) (m : Bytes)
    (entry : ∀ (S : List (Bytes × State)) (k : Nat) (t : State),
      S[k]? = some (RawTranscriptFrameBytes.absorb s i m, t) →
        ChainAt x (W ++ S) c1 pl a (W.length + k) t)
    (hb : a + 1 ≤ 88) (hph : ChallengePhase a)
    (hadv : ∀ s', producingInput x c1 pl (a+1) s' = Fixed.advanceInput s') :
    Classified x (W ++ plainSeg H s i m) c1 pl ∧
      Reach x (W ++ plainSeg H s i m) c1 pl (a+1) (plainEnd H s i m) := by
  have c0 : ChainAt x (W ++ plainSeg H s i m) c1 pl a W.length
      (H (RawTranscriptFrameBytes.absorb s i m)) := by
    have := entry (plainSeg H s i m) 0 (H (RawTranscriptFrameBytes.absorb s i m)) (by simp [plainSeg])
    simpa using this
  have c2 : ChainAt x (W ++ plainSeg H s i m) c1 pl (a+1) (W.length + 2) (plainEnd H s i m) :=
    ChainAt.step a W.length (W.length + 2) _ _ c0 (by omega) (by omega)
      (by rw [List.getElem?_append_right (by omega), hadv]; simp [plainSeg, plainEnd]; rfl)
  refine ⟨?_, ⟨_, c2⟩⟩
  apply hW.extend
  intro k a' u' h
  rcases k with _ | _ | _ | k
  · simp only [plainSeg] at h
    cases h
    exact Or.inl ⟨a, by omega, c0⟩
  · simp only [plainSeg] at h
    cases h
    exact Or.inr ⟨_, a, W.length, rfl, hph, by omega, c0⟩
  · simp only [plainSeg] at h
    cases h
    exact Or.inl ⟨a+1, by omega, c2⟩
  · simp [plainSeg] at h

theorem plain_step (x : AspisRR.Public) (H : Bytes → State) (c1 : State) (pl : Nat → Bytes)
    (W : List (Bytes × State)) (hW : Classified x W c1 pl)
    (a i : Nat) (s : State) (m : Bytes) (prior : Reach x W c1 pl (a - 1) s)
    (ha : 1 ≤ a) (hb : a + 1 ≤ 88) (hph : ChallengePhase a)
    (habs : ∀ s', producingInput x c1 pl a s' = RawTranscriptFrameBytes.absorb s' i m)
    (hadv : ∀ s', producingInput x c1 pl (a+1) s' = Fixed.advanceInput s') :
    Classified x (W ++ plainSeg H s i m) c1 pl ∧
      Reach x (W ++ plainSeg H s i m) c1 pl (a+1) (plainEnd H s i m) := by
  obtain ⟨j, prior⟩ := prior
  refine plain_step_gen x H c1 pl W hW a i s m ?_ hb hph hadv
  intro S k t h
  have := step_seg x W S c1 pl (a-1) j k s t prior (by omega)
    (by rw [show a - 1 + 1 = a by omega, habs]; exact h)
  rwa [show a - 1 + 1 = a by omega] at this

/-- Row 32 follows the Q22 block: the absorb continues the chain from the eighth advance, or
(early stop of the scan) resumes it from an earlier one. -/
theorem plain_step73 (x : AspisRR.Public) (H : Bytes → State) (c1 : State) (pl : Nat → Bytes)
    (W : List (Bytes × State)) (hW : Classified x W c1 pl)
    (s : State) (m : Bytes) (prior : ∃ n, 65 ≤ n ∧ n ≤ 72 ∧ Reach x W c1 pl n s)
    (habs : ∀ s', producingInput x c1 pl 73 s' = RawTranscriptFrameBytes.absorb s' 32 m)
    (hadv : ∀ s', producingInput x c1 pl 74 s' = Fixed.advanceInput s') :
    Classified x (W ++ plainSeg H s 32 m) c1 pl ∧
      Reach x (W ++ plainSeg H s 32 m) c1 pl 74 (plainEnd H s 32 m) := by
  obtain ⟨n, h1, h2, j, prior⟩ := prior
  have hj := chain_idx_lt prior
  refine plain_step_gen x H c1 pl W hW 73 32 s m ?_ (by omega) (by unfold ChallengePhase; omega) hadv
  intro S k t h
  by_cases hn : n = 72
  · subst hn
    exact step_seg x W S c1 pl 72 j k s t prior (by omega) (by rw [habs]; exact h)
  · exact ChainAt.resume32 n j (W.length + k) s t (chain_append x W S c1 pl n j s prior)
      ⟨h1, by omega⟩ (by omega)
      (by rw [List.getElem?_append_right (by omega), habs]; simpa using h)

/-! ### The producing input at each phase. -/

theorem producing_zero (x : AspisRR.Public) (c1 : State) (pl : Nat → Bytes) (s : State) :
    producingInput x c1 pl 0 s = RawTranscriptFrameBytes.publicInit x.pubBytes c1 := by
  simp [producingInput, Fixed.semanticStartAddress]

theorem producing_one (x : AspisRR.Public) (c1 : State) (pl : Nat → Bytes) (s : State) :
    producingInput x c1 pl 1 s = RawTranscriptFrameBytes.rowZero s := by
  simp [producingInput]

theorem producing_two (x : AspisRR.Public) (c1 : State) (pl : Nat → Bytes) (s : State) :
    producingInput x c1 pl 2 s = Fixed.advanceInput s := by
  simp [producingInput]

theorem producing_early_abs (x : AspisRR.Public) (c1 : State) (pl : Nat → Bytes) (s : State)
    (i : Nat) (h1 : 1 ≤ i) (h2 : i ≤ 26) :
    producingInput x c1 pl (2*i+1) s = RawTranscriptFrameBytes.absorb s i (pl i) := by
  unfold producingInput
  have e : (2*i+1-1)/2 = i := by omega
  split_ifs <;> first | (exfalso; omega) | (rw [e])

theorem producing_early_adv (x : AspisRR.Public) (c1 : State) (pl : Nat → Bytes) (s : State)
    (i : Nat) (h2 : i ≤ 26) :
    producingInput x c1 pl (2*i+2) s = Fixed.advanceInput s := by
  unfold producingInput
  split_ifs <;> first | (exfalso; omega) | rfl

theorem producing_reseed (x : AspisRR.Public) (c1 : State) (pl : Nat → Bytes) (s : State) :
    producingInput x c1 pl 55 s = RawTranscriptFrameBytes.reseed x.tag s := by
  simp [producingInput]

theorem producing_mid_abs (x : AspisRR.Public) (c1 : State) (pl : Nat → Bytes) (s : State)
    (i : Nat) (h1 : 27 ≤ i) (h2 : i ≤ 31) :
    producingInput x c1 pl (2*i+2) s = RawTranscriptFrameBytes.absorb s i (pl i) := by
  unfold producingInput
  have e : (2*i+2-56)/2+27 = i := by omega
  split_ifs <;> first | (exfalso; omega) | (rw [e])

theorem producing_mid_adv (x : AspisRR.Public) (c1 : State) (pl : Nat → Bytes) (s : State)
    (i : Nat) (h1 : 27 ≤ i) (h2 : i ≤ 30) :
    producingInput x c1 pl (2*i+3) s = Fixed.advanceInput s := by
  unfold producingInput
  split_ifs <;> first | (exfalso; omega) | rfl

theorem producing_q22 (x : AspisRR.Public) (c1 : State) (pl : Nat → Bytes) (s : State)
    (n : Nat) (h1 : 65 ≤ n) (h2 : n ≤ 72) :
    producingInput x c1 pl n s = Fixed.advanceInput s := by
  unfold producingInput
  split_ifs <;> first | (exfalso; omega) | rfl

theorem producing_late_abs (x : AspisRR.Public) (c1 : State) (pl : Nat → Bytes) (s : State)
    (i : Nat) (h1 : 32 ≤ i) (h2 : i ≤ 39) :
    producingInput x c1 pl (2*i+9) s = RawTranscriptFrameBytes.absorb s i (pl i) := by
  unfold producingInput
  have e : (2*i+9-73)/2+32 = i := by omega
  split_ifs <;> first | (exfalso; omega) | (rw [e])

theorem producing_late_adv (x : AspisRR.Public) (c1 : State) (pl : Nat → Bytes) (s : State)
    (i : Nat) (h1 : 32 ≤ i) (h2 : i ≤ 39) :
    producingInput x c1 pl (2*i+10) s = Fixed.advanceInput s := by
  unfold producingInput
  split_ifs <;> first | (exfalso; omega) | rfl

/-! ### Row 0, row 26, row 31. -/

/-- The four reads of row 0. -/
def zeroSeg (H : Bytes → State) (pubBytes : Bytes) (root : State) : List (Bytes × State) :=
  [(RawTranscriptFrameBytes.publicInit pubBytes root, H (RawTranscriptFrameBytes.publicInit pubBytes root)),
   (RawTranscriptFrameBytes.rowZero (H (RawTranscriptFrameBytes.publicInit pubBytes root)),
     H (RawTranscriptFrameBytes.rowZero (H (RawTranscriptFrameBytes.publicInit pubBytes root)))),
   (squeeze (bytes (H (RawTranscriptFrameBytes.rowZero (H (RawTranscriptFrameBytes.publicInit pubBytes root))))),
     H (squeeze (bytes (H (RawTranscriptFrameBytes.rowZero (H (RawTranscriptFrameBytes.publicInit pubBytes root))))))),
   (advance (bytes (H (RawTranscriptFrameBytes.rowZero (H (RawTranscriptFrameBytes.publicInit pubBytes root))))),
     H (advance (bytes (H (RawTranscriptFrameBytes.rowZero (H (RawTranscriptFrameBytes.publicInit pubBytes root)))))))]

def zeroEnd (H : Bytes → State) (pubBytes : Bytes) (root : State) : State :=
  H (advance (bytes (H (RawTranscriptFrameBytes.rowZero (H (RawTranscriptFrameBytes.publicInit pubBytes root))))))

theorem zero_step (x : AspisRR.Public) (H : Bytes → State) (root : State) (pl : Nat → Bytes) :
    Classified x (zeroSeg H x.pubBytes root) root pl ∧
      Reach x (zeroSeg H x.pubBytes root) root pl 2 (zeroEnd H x.pubBytes root) := by
  have c0 : ChainAt x (zeroSeg H x.pubBytes root) root pl 0 0
      (H (RawTranscriptFrameBytes.publicInit x.pubBytes root)) :=
    ChainAt.start 0 _ (by simp [zeroSeg, Fixed.semanticStartAddress])
  have c1 : ChainAt x (zeroSeg H x.pubBytes root) root pl 1 1
      (H (RawTranscriptFrameBytes.rowZero (H (RawTranscriptFrameBytes.publicInit x.pubBytes root)))) :=
    ChainAt.step 0 0 1 _ _ c0 (by omega) (by omega)
      (by simp [zeroSeg, producing_one])
  have c2 : ChainAt x (zeroSeg H x.pubBytes root) root pl 2 3 (zeroEnd H x.pubBytes root) :=
    ChainAt.step 1 1 3 _ _ c1 (by omega) (by omega)
      (by rw [producing_two]; simp [zeroSeg, zeroEnd]; rfl)
  refine ⟨?_, ⟨_, c2⟩⟩
  intro k a u h
  rcases k with _ | _ | _ | _ | k
  · simp only [zeroSeg, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inl ⟨0, by omega, c0⟩
  · simp only [zeroSeg, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inl ⟨1, by omega, c1⟩
  · simp only [zeroSeg, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inr ⟨_, 1, 1, rfl, by unfold ChallengePhase; omega, by omega, c1⟩
  · simp only [zeroSeg, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inl ⟨2, by omega, c2⟩
  · simp [zeroSeg] at h

/-- The reads of row 26: an ordinary row and the reseed read at the advance answer. -/
def reseedSeg (H : Bytes → State) (tag : AspisV8R19.DuplexFrames.Byte) (s : State) (m : Bytes) : List (Bytes × State) :=
  plainSeg H s 26 m ++
    [(RawTranscriptFrameBytes.reseed tag (plainEnd H s 26 m),
      H (RawTranscriptFrameBytes.reseed tag (plainEnd H s 26 m)))]

def reseedEnd (H : Bytes → State) (tag : AspisV8R19.DuplexFrames.Byte) (s : State) (m : Bytes) : State :=
  H (RawTranscriptFrameBytes.reseed tag (plainEnd H s 26 m))

theorem reseed_step (x : AspisRR.Public) (H : Bytes → State) (c1 : State) (pl : Nat → Bytes)
    (W : List (Bytes × State)) (hW : Classified x W c1 pl) (s : State)
    (prior : Reach x W c1 pl 52 s) :
    Classified x (W ++ reseedSeg H x.tag s (pl 26)) c1 pl ∧
      Reach x (W ++ reseedSeg H x.tag s (pl 26)) c1 pl 55 (reseedEnd H x.tag s (pl 26)) := by
  have hp := plain_step x H c1 pl W hW 53 26 s (pl 26) (by simpa using prior) (by omega) (by omega)
    (by unfold ChallengePhase; omega)
    (fun s' => by have := producing_early_abs x c1 pl s' 26 (by omega) (by omega); simpa using this)
    (fun s' => by have := producing_early_adv x c1 pl s' 26 (by omega); simpa using this)
  obtain ⟨hC, j, c54⟩ := hp
  have c55 : ChainAt x (W ++ plainSeg H s 26 (pl 26) ++ [(RawTranscriptFrameBytes.reseed x.tag (plainEnd H s 26 (pl 26)),
      H (RawTranscriptFrameBytes.reseed x.tag (plainEnd H s 26 (pl 26))))]) c1 pl 55
      ((W ++ plainSeg H s 26 (pl 26)).length) (reseedEnd H x.tag s (pl 26)) := by
    have := step_seg x (W ++ plainSeg H s 26 (pl 26))
      [(RawTranscriptFrameBytes.reseed x.tag (plainEnd H s 26 (pl 26)),
        H (RawTranscriptFrameBytes.reseed x.tag (plainEnd H s 26 (pl 26))))] c1 pl 54 j 0 _ _ c54
      (by omega) (by rw [producing_reseed]; rfl)
    simpa [reseedEnd] using this
  have hL : W ++ reseedSeg H x.tag s (pl 26) = W ++ plainSeg H s 26 (pl 26) ++
      [(RawTranscriptFrameBytes.reseed x.tag (plainEnd H s 26 (pl 26)),
        H (RawTranscriptFrameBytes.reseed x.tag (plainEnd H s 26 (pl 26))))] := by
    simp [reseedSeg]
  rw [hL]
  refine ⟨?_, ⟨_, c55⟩⟩
  apply hC.extend
  intro k a u h
  rcases k with _ | k
  · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inl ⟨55, by omega, by simpa [reseedEnd] using c55⟩
  · simp at h

/-- Paired squeeze and advance reads of the Q22 block: advance `t` of them reaches phase `n + t`. -/
theorem pairs_seg (x : AspisRR.Public) (H : Bytes → State) (c1 : State) (pl : Nat → Bytes) :
    ∀ (k : Nat) (s : State) (W : List (Bytes × State)) (n j : Nat),
      ChainAt x W c1 pl n j s → 64 ≤ n → n + k ≤ 72 →
      (∀ t, t ≤ k → Reach x (W ++ pairsLog H k s) c1 pl (n + t) (pst H s t)) ∧
      (∀ i a u, (pairsLog H k s)[i]? = some (a,u) →
        RowRead x (W ++ pairsLog H k s) c1 pl (W.length + i) a u) := by
  intro k
  induction k with
  | zero =>
    intro s W n j c h1 h2
    refine ⟨?_, ?_⟩
    · intro t ht
      have : t = 0 := by omega
      subst this
      exact ⟨j, by simpa [pairsLog, pst] using c⟩
    · intro i a u h; simp [pairsLog] at h
  | succ k ih =>
    intro s W n j c h1 h2
    have hj := chain_idx_lt c
    set s' := H (advance (bytes s)) with hs'
    have hL : W ++ pairsLog H (k+1) s =
        (W ++ [(squeeze (bytes s), H (squeeze (bytes s))), (advance (bytes s), s')]) ++ pairsLog H k s' := by
      simp [pairsLog, hs']
    have cs : ChainAt x (W ++ [(squeeze (bytes s), H (squeeze (bytes s))), (advance (bytes s), s')])
        c1 pl (n+1) (W.length + 1) s' :=
      step_seg x W _ c1 pl n j 1 s s' c (by omega)
        (by rw [producing_q22 x c1 pl s (n+1) (by omega) (by omega)]; simp [hs']; rfl)
    have c' := chain_append x _ (pairsLog H k s') c1 pl (n+1) (W.length + 1) s' cs
    have ihr := ih s' (W ++ [(squeeze (bytes s), H (squeeze (bytes s))), (advance (bytes s), s')])
      (n+1) (W.length + 1) cs (by omega) (by omega)
    rw [hL]
    refine ⟨?_, ?_⟩
    · intro t ht
      rcases t with _ | t
      · exact Reach.append _ (Reach.append _ ⟨j, by simpa [pst] using c⟩)
      · have := ihr.1 t (by omega)
        rw [show n + (t+1) = n + 1 + t by omega]
        simpa [pst, hs'] using this
    · intro i a u h
      rcases i with _ | _ | i
      · simp only [pairsLog, List.cons_append, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact RowRead.append _ (Or.inr ⟨s, n, j, rfl, (by unfold ChallengePhase; omega), by omega,
          chain_append x W _ c1 pl n j s c⟩)
      · simp only [pairsLog, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact RowRead.append _ (Or.inl ⟨n+1, by omega, by simpa using cs⟩)
      · have h' : (pairsLog H k s')[i]? = some (a,u) := by
          simpa [pairsLog] using h
        have := ihr.2 i a u h'
        have e1 : (W ++ [(squeeze (bytes s), H (squeeze (bytes s))), (advance (bytes s), s')]).length + i
            = W.length + (i + 2) := by simp; omega
        rw [e1] at this
        exact this

/-- The reads of row 31: the absorb read, then eight pairs. -/
def querySeg (H : Bytes → State) (s : State) (m : Bytes) : List (Bytes × State) :=
  (RawTranscriptFrameBytes.absorb s 31 m, H (RawTranscriptFrameBytes.absorb s 31 m)) ::
    pairsLog H 8 (H (RawTranscriptFrameBytes.absorb s 31 m))

theorem query_step (x : AspisRR.Public) (H : Bytes → State) (c1 : State) (pl : Nat → Bytes)
    (W : List (Bytes × State)) (hW : Classified x W c1 pl) (s : State)
    (prior : Reach x W c1 pl 63 s) :
    Classified x (W ++ querySeg H s (pl 31)) c1 pl ∧
      ∀ t, t < 8 → Reach x (W ++ querySeg H s (pl 31)) c1 pl (65 + t)
        (pst H (H (RawTranscriptFrameBytes.absorb s 31 (pl 31))) (t+1)) := by
  obtain ⟨j, prior⟩ := prior
  have hj := chain_idx_lt prior
  set z := H (RawTranscriptFrameBytes.absorb s 31 (pl 31)) with hz
  have hL : W ++ querySeg H s (pl 31) = (W ++ [(RawTranscriptFrameBytes.absorb s 31 (pl 31), z)]) ++
      pairsLog H 8 z := by
    simp [querySeg, hz]
  have c64 : ChainAt x (W ++ [(RawTranscriptFrameBytes.absorb s 31 (pl 31), z)]) c1 pl 64 W.length z := by
    have := step_seg x W [(RawTranscriptFrameBytes.absorb s 31 (pl 31), z)] c1 pl 63 j 0 s z prior
      (by omega) (by
        have e := producing_mid_abs x c1 pl s 31 (by omega) (by omega)
        simpa using e.symm ▸ rfl)
    simpa using this
  have hp := pairs_seg x H c1 pl 8 z _ 64 _ c64 (by omega) (by omega)
  rw [hL]
  refine ⟨?_, ?_⟩
  · have hC : Classified x (W ++ [(RawTranscriptFrameBytes.absorb s 31 (pl 31), z)]) c1 pl := by
      apply hW.extend
      intro k a u h
      rcases k with _ | k
      · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inl ⟨64, by omega, by simpa using c64⟩
      · simp at h
    apply hC.extend
    intro i a u h
    have := hp.2 i a u h
    simpa using this
  · intro t ht
    have := hp.1 (t+1) (by omega)
    rw [show 64 + (t+1) = 65 + t by omega] at this
    exact this

#print axioms pairs_seg
#print axioms query_step
#print axioms zero_step
#print axioms reseed_step
#print axioms producing_zero
#print axioms producing_early_abs
#print axioms producing_early_adv
#print axioms producing_mid_abs
#print axioms producing_mid_adv
#print axioms producing_q22
#print axioms producing_late_abs
#print axioms producing_late_adv
#print axioms plain_step_gen
#print axioms plain_step
#print axioms plain_step73
end AspisRR.Round222
end
