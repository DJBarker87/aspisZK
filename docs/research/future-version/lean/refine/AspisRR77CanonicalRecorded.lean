import AspisRR77CanonicalReads

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round77
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisR1

def BuildRecorded (H : Bytes → State) (log : List (Bytes × State)) (x : Public)
    (c1 : State) (p : Nat → Bytes) (n : Nat) : Prop :=
  ∀ av ∈ buildLog H x c1 p n, av ∈ log

theorem recorded_next (H : Bytes → State) (log : List (Bytes × State)) (x : Public)
    (c1 : State) (p : Nat → Bytes) (n : Nat) (good : BuildRecorded H log x c1 p n)
    (read : (producingInput x c1 p (n+1) (buildState H x c1 p n),
      H (producingInput x c1 p (n+1) (buildState H x c1 p n))) ∈ log) :
    BuildRecorded H log x c1 p (n+1) := by
  intro av mem
  rcases List.mem_append.mp mem with old | last
  · exact good av old
  · have eq := List.mem_singleton.mp last
    subst av
    exact read

theorem semantic_input (x : Public) (c s : State) (p : Nat → Bytes)
    (r : Nat) (lo : 1 ≤ r) (hi : r ≤ 26) :
    producingInput x c p (2*r+1) s = RawTranscriptFrameBytes.absorb s r (p r) ∧
    producingInput x c p (2*r+2) s = Fixed.advanceInput s := by
  simp [producingInput,show r ≠ 0 by omega,show 2*r+1 ≠ 55 by omega,
    show 2*r+1 ≤ 54 by omega,show (2*r+1)%2 = 1 by omega,
    show (2*r+1-1)/2 = r by omega,
    show 2*r+2 ≠ 0 by omega,show 2*r+2 ≠ 1 by omega,
    show 2*r+2 ≠ 55 by omega,show 2*r+2 ≤ 54 by omega,
    show (2*r+2)%2 ≠ 1 by omega]

theorem opening_input (x : Public) (c s : State) (p : Nat → Bytes)
    (r : Nat) (lo : 27 ≤ r) (hi : r ≤ 30) :
    producingInput x c p (2*r+2) s = RawTranscriptFrameBytes.absorb s r (p r) ∧
    producingInput x c p (2*r+3) s = Fixed.advanceInput s := by
  simp [producingInput,show 2*r+2 ≠ 0 by omega,show 2*r+2 ≠ 1 by omega,
    show 2*r+2 ≠ 55 by omega,show ¬ 2*r+2 ≤ 54 by omega,
    show 2*r+2 ≤ 64 by omega,show (2*r+2)%2 = 0 by omega,
    show (2*r-54)/2+27 = r by omega,
    show 2*r+3 ≠ 0 by omega,show 2*r+3 ≠ 1 by omega,
    show 2*r+3 ≠ 55 by omega,show ¬ 2*r+3 ≤ 54 by omega,
    show 2*r+3 ≤ 64 by omega,show (2*r+3)%2 ≠ 0 by omega]

theorem recorded_two (H : Bytes → State) (log : List (Bytes × State)) (x : Public)
    (c1 : State) (p : Nat → Bytes) (n r : Nat)
    (first : ∀ s, producingInput x c1 p (n+1) s = RawTranscriptFrameBytes.absorb s r (p r))
    (second : ∀ s, producingInput x c1 p (n+2) s = Fixed.advanceInput s)
    (good : BuildRecorded H log x c1 p n)
    (read : let a := RawTranscriptFrameBytes.absorb (buildState H x c1 p n) r (p r)
      (a,H a) ∈ log ∧ (Fixed.advanceInput (H a),H (Fixed.advanceInput (H a))) ∈ log) :
    BuildRecorded H log x c1 p (n+2) := by
  apply recorded_next H log x c1 p (n+1)
  · apply recorded_next H log x c1 p n good
    simpa only [first] using read.1
  · rw [show n+1+1 = n+2 by omega,second]
    change (Fixed.advanceInput (H (producingInput x c1 p (n+1) (buildState H x c1 p n))),_) ∈ log
    simpa only [first] using read.2

/-- Canonical sampler prefix receipts are generated from its actual evaluated
row logs. These helper premises are instantiated from chain_reads40, not
added to HonestCodeWellFormed4. -/
theorem canonical_recorded_before (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (x : Public) (pf : LiteralProtocol.Proof) (c1 : State) (word : LiteralTranscript.C1Word)
    (b : Nat → SelectedTranscriptParams.Message) (log : List (Bytes × State))
    (initial : pf 0 = .initial c1 word)
    (payload : ∀ r, 0 < r → r ≤ 31 → LiteralTranscript.erase (pf r) = .payload (b r))
    (rows : ∀ r, r ≤ 31 → ∀ av ∈
      (eval H ((LiteralByteProtocol.protocol D).chain H x pf r).toProgram).1, av ∈ log)
    (r : Nat) (lo : 1 ≤ r) (hi : r ≤ 31) :
    BuildRecorded H log x c1 (fun r => (b r).val) (beforePhase r) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases zero : r = 0
    · subst r
      intro av mem
      exact rows 0 (by omega) av (initial_reads D H x pf c1 word initial _ av mem)
    have previous := ih (by omega) (by omega)
    have rr := row_reads D H x pf r zero (by omega) (b r) (payload r (by omega) (by omega))
    dsimp only at rr
    have state := actual_before D H x pf c1 word b initial payload r (by omega) (by omega)
    simp only [state] at rr
    have reads := And.intro (rows r (by omega) _ rr.1) (rows r (by omega) _ rr.2.1)
    by_cases reseed : r = 26
    · subst r
      have good := recorded_two H log x c1 (fun r => (b r).val) 52 26
        (fun s => (semantic_input x c1 s _ 26 (by omega) (by omega)).1)
        (fun s => (semantic_input x c1 s _ 26 (by omega) (by omega)).2) previous reads
      change BuildRecorded H log x c1 _ 55
      apply recorded_next H log x c1 _ 54 good
      change (RawTranscriptFrameBytes.reseed x.tag (buildState H x c1 (fun r => (b r).val) 54),_) ∈ log
      rw [semantic_build_step H x c1 _ 26 (by omega) (by omega)]
      exact rows 26 (by omega) _ (rr.2.2 rfl)
    · by_cases semantic : r ≤ 25
      · have good := recorded_two H log x c1 (fun r => (b r).val) (2*r) r
          (fun s => (semantic_input x c1 s _ r (by omega) (by omega)).1)
          (fun s => (semantic_input x c1 s _ r (by omega) (by omega)).2)
          (by simpa [beforePhase,show r ≤ 26 by omega] using previous)
          (by simpa [beforePhase,show r ≤ 26 by omega] using reads)
        simpa [beforePhase,show r+1 ≤ 26 by omega,Nat.mul_add,Nat.add_assoc] using good
      · have good := recorded_two H log x c1 (fun r => (b r).val) (2*r+1) r
          (fun s => (opening_input x c1 s _ r (by omega) (by omega)).1)
          (fun s => (opening_input x c1 s _ r (by omega) (by omega)).2)
          (by simpa [beforePhase,show ¬ r ≤ 26 by omega] using previous)
          (by simpa [beforePhase,show ¬ r ≤ 26 by omega] using reads)
        simpa [beforePhase,show ¬ r+1 ≤ 26 by omega,Nat.mul_add,Nat.add_assoc] using good

theorem canonical_recorded64 (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (x : Public) (pf : LiteralProtocol.Proof) (c1 : State) (word : LiteralTranscript.C1Word)
    (b : Nat → SelectedTranscriptParams.Message) (log : List (Bytes × State))
    (initial : pf 0 = .initial c1 word)
    (payload : ∀ r, 0 < r → r ≤ 31 → LiteralTranscript.erase (pf r) = .payload (b r))
    (rows : ∀ r, r ≤ 31 → ∀ av ∈
      (eval H ((LiteralByteProtocol.protocol D).chain H x pf r).toProgram).1, av ∈ log) :
    BuildRecorded H log x c1 (fun r => (b r).val) 64 := by
  apply recorded_next H log x c1 _ 63
    (canonical_recorded_before D H x pf c1 word b log initial payload rows 31 (by omega) (by omega))
  have read := query_absorb_read D H x pf (b 31) (payload 31 (by omega) (by omega))
  have state := actual_before D H x pf c1 word b initial payload 31 (by omega) (by omega)
  dsimp only at read
  simp only [state] at read
  exact rows 31 (by omega) _ read

#print axioms recorded_next
#print axioms semantic_input
#print axioms opening_input
#print axioms recorded_two
#print axioms canonical_recorded_before
#print axioms canonical_recorded64
end AspisRR.Round77
end
