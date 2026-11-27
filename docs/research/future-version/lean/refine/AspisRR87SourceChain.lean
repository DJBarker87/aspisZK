import AspisRR87TreeCall

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round87
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50 Round84 Round85 Round86
attribute [local instance] Classical.propDecidable

def payload (row : Nat) : Bytes :=
  match semanticShape row with
  | some (tag,n) => [tag] ++ RawTranscriptFrameBytes.lengthBytes n ++ List.replicate n 0
  | none => let n := (openingWidth row).getD 0
            RawTranscriptFrameBytes.lengthBytes n ++ List.replicate n 0

theorem source_payloads : SourcePayloads payload := by
  constructor
  · intro row tag n shape
    exact ⟨List.replicate n 0,List.length_replicate,by simp [payload,shape]⟩
  · intro row n shape
    have bound : 27 ≤ row ∧ row ≤ 32 := by
      unfold openingWidth at shape
      split at shape <;> simp_all <;> omega
    have semantic : semanticShape row = none := by
      unfold semanticShape
      split_ifs <;> first | rfl | omega
    exact ⟨List.replicate n 0,List.length_replicate,by simp [payload,semantic,shape]⟩

def TranscriptKind (k : Kind) : Prop :=
  k = .initial ∨ k = .reseed ∨ k = .semantic ∨ k = .opening ∨ k = .advance ∨ k = .squeeze

theorem semantic_framed (x : Public) (s : State) (row n : Nat) (tag : Fin 256)
    (raw : Bytes) (shape : semanticShape row = some (tag,n)) (width : raw.length = n) :
    Frame x .semantic (RawTranscriptFrameBytes.absorb s row
      ([tag] ++ RawTranscriptFrameBytes.lengthBytes n ++ raw)) := by
  simpa only [Fixed.semanticAbsorbAddress,width] using Frame.semantic s row n tag raw shape width

theorem opening_framed (x : Public) (s : State) (row n : Nat)
    (raw : Bytes) (shape : openingWidth row = some n) (width : raw.length = n) :
    Frame x .opening (RawTranscriptFrameBytes.absorb s row
      (RawTranscriptFrameBytes.lengthBytes n ++ raw)) := by
  simpa only [Fixed.openingAbsorbAddress,width] using Frame.opening s row n raw shape width

theorem producing_source (x : Public) (pub : SourcePublic x) (root s : State)
    (n : Nat) (bound : n ≤ 71) :
    ∃ k, TranscriptKind k ∧ Frame x k (Round77.producingInput x root payload n s) := by
  interval_cases n
  · exact ⟨.initial,Or.inl rfl,Frame.initial root pub⟩
  · exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),semantic_framed x s 0 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
  · exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),semantic_framed x s 1 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
  · exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),semantic_framed x s 2 32 1 (List.replicate 32 0) (by rfl) List.length_replicate⟩
  · exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
  · exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),semantic_framed x s 3 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
  · exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),semantic_framed x s 4 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
  · exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),semantic_framed x s 5 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
  · exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),semantic_framed x s 6 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
  · exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),semantic_framed x s 7 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
  · exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),semantic_framed x s 8 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
  · exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),semantic_framed x s 9 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
  · exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),semantic_framed x s 10 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
  · exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),semantic_framed x s 11 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
  · exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),semantic_framed x s 12 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
  · exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),semantic_framed x s 13 0 0 (List.replicate 0 0) (by rfl) List.length_replicate⟩
  · exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
  · exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),semantic_framed x s 14 32 3 (List.replicate 32 0) (by rfl) List.length_replicate⟩
  · exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
  · exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),semantic_framed x s 15 896 2 (List.replicate 896 0) (by rfl) List.length_replicate⟩
  · exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
  · exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),semantic_framed x s 16 896 2 (List.replicate 896 0) (by rfl) List.length_replicate⟩
  · exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
  · exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),semantic_framed x s 17 896 2 (List.replicate 896 0) (by rfl) List.length_replicate⟩
  · exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
  · exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),semantic_framed x s 18 896 2 (List.replicate 896 0) (by rfl) List.length_replicate⟩
  · exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
  · exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),semantic_framed x s 19 896 2 (List.replicate 896 0) (by rfl) List.length_replicate⟩
  · exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
  · exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),semantic_framed x s 20 896 2 (List.replicate 896 0) (by rfl) List.length_replicate⟩
  · exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
  · exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),semantic_framed x s 21 896 2 (List.replicate 896 0) (by rfl) List.length_replicate⟩
  · exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
  · exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),semantic_framed x s 22 896 2 (List.replicate 896 0) (by rfl) List.length_replicate⟩
  · exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
  · exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),semantic_framed x s 23 896 2 (List.replicate 896 0) (by rfl) List.length_replicate⟩
  · exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
  · exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),semantic_framed x s 24 896 2 (List.replicate 896 0) (by rfl) List.length_replicate⟩
  · exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
  · exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),semantic_framed x s 25 3712 4 (List.replicate 3712 0) (by rfl) List.length_replicate⟩
  · exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
  · exact ⟨.semantic,Or.inr (Or.inr (Or.inl rfl)),semantic_framed x s 26 928 5 (List.replicate 928 0) (by rfl) List.length_replicate⟩
  · exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
  · exact ⟨.reseed,Or.inr (Or.inl rfl),Frame.reseed s⟩
  · exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),opening_framed x s 27 928 (List.replicate 928 0) (by rfl) List.length_replicate⟩
  · exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
  · exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),opening_framed x s 28 32 (List.replicate 32 0) (by rfl) List.length_replicate⟩
  · exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
  · exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),opening_framed x s 29 224 (List.replicate 224 0) (by rfl) List.length_replicate⟩
  · exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
  · exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),opening_framed x s 30 256 (List.replicate 256 0) (by rfl) List.length_replicate⟩
  · exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
  · exact ⟨.opening,Or.inr (Or.inr (Or.inr (Or.inl rfl))),opening_framed x s 31 2048 (List.replicate 2048 0) (by rfl) List.length_replicate⟩
  · exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
  · exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
  · exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
  · exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
  · exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
  · exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩
  · exact ⟨.advance,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),Frame.advance s⟩

theorem chain_prepend (x : Public) (before log : List (Bytes × State))
    (root : State) (p : Nat → Bytes) (n j : Nat) (s : State)
    (chain : Round77.ChainAt x log root p n j s) :
    Round77.ChainAt x (before ++ log) root p n (before.length+j) s := by
  induction chain with
  | start j s read =>
    exact .start _ s (by simpa using (show (before ++ log)[before.length+j]? = _ from by simp [List.getElem?_append,read]))
  | step n j k s t prior earlier bound read ih =>
    exact .step n _ _ s t ih (by omega) bound (by simp [List.getElem?_append,read])
  | resume32 n j k s t prior selected earlier read ih =>
    exact .resume32 n _ _ s t ih selected (by omega) (by simp [List.getElem?_append,read])

theorem build_chain_prefix (K : Bytes → State) (x : Public) (root : State)
    (p : Nat → Bytes) (n N : Nat) (le : n ≤ N) (bound : N ≤ 88) :
    Round77.ChainAt x (Round77.buildLog K x root p N) root p n n
      (Round77.buildState K x root p n) := by
  induction N with
  | zero =>
    have eq : n = 0 := by omega
    subst n
    exact Round77.build_chain K x root p 0 (by omega)
  | succ N ih =>
    by_cases eq : n = N+1
    · subst n; exact Round77.build_chain K x root p (N+1) bound
    · exact Round77.chain_append x _ _ root p n n _ (ih (by omega) (by omega))

theorem build_read (K : Bytes → State) (x : Public) (root : State)
    (p : Nat → Bytes) (N i : Nat) (a : Bytes) (v : State)
    (hit : (Round77.buildLog K x root p N)[i]? = some (a,v)) :
    i ≤ N ∧ v = Round77.buildState K x root p i ∧
      (i = 0 ∧ a = Fixed.semanticStartAddress x root ∨
       ∃ j, i = j+1 ∧ a = Round77.producingInput x root p i
          (Round77.buildState K x root p j)) := by
  induction N with
  | zero =>
    cases i with
    | zero => have eq := Option.some.inj hit; exact ⟨by omega,(congrArg Prod.snd eq).symm,Or.inl ⟨rfl,(congrArg Prod.fst eq).symm⟩⟩
    | succ i => simp [Round77.buildLog] at hit
  | succ N ih =>
    by_cases before : i < (Round77.buildLog K x root p N).length
    · rw [Round77.buildLog,List.getElem?_append_left before] at hit
      obtain ⟨le,eq,addr⟩ := ih hit
      exact ⟨by omega,eq,addr⟩
    · have len := Round77.build_length K x root p N
      have endbound := (List.getElem?_eq_some_iff.mp hit).1
      simp only [Round77.buildLog,List.length_append,List.length_singleton,len] at endbound
      have eqi : i = N+1 := by omega
      subst i
      rw [Round77.buildLog] at hit
      have eq : (Round77.producingInput x root p (N+1) (Round77.buildState K x root p N),
          Round77.buildState K x root p (N+1)) = (a,v) := by
        simpa [List.getElem?_append,len] using hit
      exact ⟨by omega,(congrArg Prod.snd eq).symm,Or.inr ⟨N,rfl,(congrArg Prod.fst eq).symm⟩⟩

#print axioms semantic_framed
#print axioms opening_framed
#print axioms source_payloads
#print axioms producing_source
#print axioms chain_prepend
#print axioms build_chain_prefix
#print axioms build_read
end AspisRR.Round87
end
