import AspisRRKS5Decode
import AspisRR215Dead

/-! Round 216, item 1 (first part): what the concrete decoder `decFinal` needs from the table.

* `decFinal_anchor`: if `e` does not begin with the byte 85 and `decFinal e T` decodes, then the
  table `T` holds a cell whose answer is `stateOfBytes e`, the state formed by the first 32
  bytes of `e`.  Both `dec` and the final-row decoder `fin` begin by selecting the public
  statement from the input and the table; every branch of that selection (the semantic walk, the
  opening walk with its strict-reseed recovery, the late selector, and `Context.back`) starts from
  the endpoint state of the frame with a unique `advance` cell, a unique cell with that answer, or
  a `seek` that starts with one of the two, and returns `none` without such a cell.
* `decFinal_none_unanchored`: the contrapositive.  An input that does not begin with the byte 85
  and whose first 32 bytes are the answer of no table cell is rejected at that table.

Nothing here constrains what the adversary submits or queries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round216
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisR1 CanonicalAddressEmbedding

section generic
variable {M Cv : Type} {L : Nat}

theorem anch_of_cellsWith {I : Type} [Fintype I] [DecidableEq I] (T : Table I State) (v : State)
    (ok : I → Prop) (a : I) (h : theUnique (cellsWith T v ok) = some a) : T a = some v := by
  classical
  rw [theUnique_eq_some] at h
  have hm : a ∈ cellsWith T v ok := by rw [h]; simp
  simp only [cellsWith, Finset.mem_filter, Finset.mem_univ, true_and] at hm
  exact hm.1

set_option linter.constructorNameAsVariable false in
theorem anch_of_advPre (p : Params M Cv L) (T : Table (Addr L) State) (s x : State)
    (h : theUnique (advPre p T s) = some x) : T (advanceA p x) = some s := by
  classical
  rw [theUnique_eq_some] at h
  have hm : x ∈ advPre p T s := by rw [h]; simp
  simp only [advPre, preimages, Finset.mem_filter, Finset.mem_univ, true_and] at hm
  exact hm

theorem anch_of_absCells (T : Table (Addr L) State) (s : State) (a : Addr L)
    (h : theUnique (absCells T s) = some a) : T a = some s := by
  classical
  rw [theUnique_eq_some] at h
  have hm : a ∈ absCells T s := by rw [h]; simp
  simp only [absCells, cellsWith, Finset.mem_filter, Finset.mem_univ, true_and] at hm
  exact hm.1

theorem anch_of_findCell (T : Table (Addr L) State) (s : State) (a : Addr L)
    (h : ReseedBoundary.findCell T s = some a) : T a = some s := by
  unfold ReseedBoundary.findCell at h
  rw [theUnique_eq_some] at h
  have hm := (Finset.ext_iff.mp h a).mpr (Finset.mem_singleton_self a)
  simp only [cellsWith, Finset.mem_filter, Finset.mem_univ, true_and] at hm
  exact hm.1

theorem seek_anch (p : Params M Cv L) (T : Table (Addr L) State) (fuel : Nat) (s : State)
    (r : Addr L × List State) (h : DuplexSeek.seek p T fuel s = some r) :
    ∃ b, T b = some s := by
  cases fuel with
  | zero => simp [DuplexSeek.seek] at h
  | succ f =>
    unfold DuplexSeek.seek at h
    cases hu : theUnique (absCells T s) with
    | some a =>
      exact ⟨a, anch_of_absCells T s a hu⟩
    | none =>
      rw [hu] at h
      cases hv : theUnique (advPre p T s) with
      | none => simp [hv] at h
      | some prev => exact ⟨advanceA p prev, anch_of_advPre p T s prev hv⟩

theorem ipw_anch (p : Params M Cv L) (T : Table (Addr L) State) (fuel : Nat) (s : State)
    (r : (UnifiedSampler.Public L × State) × List InitialWalk.RawRec)
    (h : InitialPublicWalk.walk p T fuel s = some r) : ∃ b, T b = some s := by
  cases fuel with
  | zero => simp [InitialPublicWalk.walk] at h
  | succ f =>
    unfold InitialPublicWalk.walk at h
    cases hu : theUnique (advPre p T s) with
    | none => simp [hu] at h
    | some x => exact ⟨advanceA p x, anch_of_advPre p T s x hu⟩

theorem recover_anch (tag : AspisV8R19.DuplexFrames.Byte) (T : Table (Addr L) State) (s : State)
    (r : Addr L × State) (h : StrictReseedDecoder.recover tag T s = some r) :
    ∃ b, T b = some s := by
  unfold StrictReseedDecoder.recover at h
  cases hf : ReseedBoundary.findCell T s with
  | none => simp [hf] at h
  | some a =>
    exact ⟨a, anch_of_findCell T s a hf⟩

theorem opw_anch (p : Params M Cv L) (T : Table (Addr L) State) (tag : AspisV8R19.DuplexFrames.Byte)
    (fuel : Nat) (s : State) (r : RawPublicOpeningWalk.Payload L)
    (h : RawPublicOpeningWalk.walk p T tag fuel s = some r) : ∃ b, T b = some s := by
  unfold RawPublicOpeningWalk.walk at h
  cases hb : RawPublicOpeningWalk.base p T tag s with
  | some res =>
    unfold RawPublicOpeningWalk.base at hb
    cases hr : StrictReseedDecoder.recover tag T s with
    | none => simp [hr] at hb
    | some rr => exact recover_anch tag T s rr hr
  | none =>
    cases fuel with
    | zero => simp [hb] at h
    | succ f =>
      simp only [hb] at h
      cases hu : theUnique (advPre p T s) with
      | none => simp [hu] at h
      | some x => exact ⟨advanceA p x, anch_of_advPre p T s x hu⟩

/-- A public selection that is not the initialisation parse starts from an anchored endpoint. -/
theorem fps_anch (p : Params M Cv L) (a : Addr L) (T : Table (Addr L) State)
    (pub : UnifiedSampler.Public L)
    (h : FullPublicSelection.select p a T = some pub)
    (hinit : RawPublicInitParser.parse a = none) :
    ∃ s l d, parseAbsorb a = some (s, l, d) ∧ ∃ b, T b = some s := by
  unfold FullPublicSelection.select at h
  cases hp : parseAbsorb a with
  | none =>
    rw [hp] at h
    simp only [EarlyPublicSelection.initial, hinit, Option.map_none] at h
    simp at h
  | some parsed =>
    obtain ⟨s, label, data⟩ := parsed
    refine ⟨s, label, data, rfl, ?_⟩
    rw [hp] at h
    simp only at h
    split at h
    · unfold SemanticPublicSelection.select at h
      cases hw : InitialPublicWalk.walk p T 27 s with
      | none => simp [hw] at h
      | some r => exact ipw_anch p T 27 s r hw
    · split at h
      · unfold RawPublicOpeningWalk.select at h
        cases hw : RawPublicOpeningWalk.walk p T 2 4 s with
        | none => simp [hw] at h
        | some r => exact opw_anch p T 2 4 s r hw
      · unfold RawLatePublicSelector.select at h
        rw [hp] at h
        simp only [Option.bind_some] at h
        cases hk : DuplexSeek.seek p T 9 s with
        | none => simp [hk] at h
        | some r => exact seek_anch p T 9 s r hk

theorem back_anch (p : Params M Cv L) (T : Table (Addr L) State) :
    ∀ (k : Nat) (s : State) (r : Addr L × List (Addr L)),
      AspisRows40.Context.back p T k s = some r → ∃ b, T b = some s := by
  intro k s r h
  cases k with
  | zero =>
    unfold AspisRows40.Context.back at h
    cases hk : DuplexSeek.seek p T 2 s with
    | none => simp [hk] at h
    | some rr => exact seek_anch p T 2 s rr hk
  | succ k =>
    unfold AspisRows40.Context.back at h
    cases hk : DuplexSeek.seek p T 2 s with
    | none => simp [hk] at h
    | some rr => exact seek_anch p T 2 s rr hk

end generic

/-- A bounded-address table cell is a byte-table cell. -/
theorem table_anch (T : Table Bytes State) (a : Addr SelectedTranscriptParams.L) (s : State)
    (h : RawBoundedTrace.table SelectedTranscriptParams.L T a = some s) : ∃ b, T b = some s := by
  by_cases hc : CanonicalByteAddress.Canonical a
  · rw [RawBoundedTrace.table_canonical _ T a hc] at h
    exact ⟨a.toBytes, h⟩
  · rw [RawBoundedTrace.table_noncanonical _ T a hc] at h
    simp at h

/-- The state of a parsed absorb frame is the state of its first 32 bytes. -/
theorem parseAbsorb_state (a : Addr SelectedTranscriptParams.L) (s : State)
    (l : AspisV8R19.DuplexFrames.Byte) (d : Bytes)
    (hp : parseAbsorb a = some (s, l, d)) : s = stateOfBytes a.toBytes := by
  rw [AspisRows40.Starts.parseAbsorb_eq] at hp
  unfold AspisRows40.Starts.parseBytes at hp
  split at hp
  · simp only [Option.some.injEq, Prod.mk.injEq] at hp
    exact hp.1.symm
  · simp at hp

theorem dec_anch (a : Bytes) (T : Table Bytes State) (h0 : a.getD 0 0 ≠ 85)
    (h : RecordedBinaryExperimentBin.dec a T ≠ none) : ∃ b, T b = some (stateOfBytes a) := by
  unfold RecordedBinaryExperimentBin.dec RawAdaptiveLiteralDecoder.decode at h
  cases hs : RawFullPublicSelection.select a T with
  | none => simp [hs] at h
  | some pub =>
    unfold RawFullPublicSelection.select RawPublicSelectionLift.select at hs
    cases hc : CanonicalRawTrace.decode SelectedTranscriptParams.L a with
    | none => simp [hc] at hs
    | some ac =>
      have hb : ac.1.toBytes = a := (CanonicalRawTrace.decode_iff _ a ac).1 hc
      simp only [hc, Option.bind_some] at hs
      have hinit : RawPublicInitParser.parse ac.1 = none :=
        AspisRR.Round215.init_parse_none_of_head ac.1 (by rw [hb]; exact h0)
      obtain ⟨s, l, d, hp, b, hbT⟩ := fps_anch _ ac.1 _ pub hs hinit
      have hst : s = stateOfBytes a := by
        have := parseAbsorb_state ac.1 s l d hp
        rwa [hb] at this
      rw [← hst]
      exact table_anch T b s hbT

theorem fin_anch (n : Nat) (a : Bytes) (T : Table Bytes State)
    (h : AspisRows40.FinalByte.fin n a T ≠ none) : ∃ b, T b = some (stateOfBytes a) := by
  unfold AspisRows40.FinalByte.fin at h
  cases hs : RawPublicSelectionLift.select SelectedTranscriptParams.L
      (AspisRows40.FinalByte.select n) a T with
  | none => simp [hs] at h
  | some pub =>
    unfold RawPublicSelectionLift.select at hs
    cases hc : CanonicalRawTrace.decode SelectedTranscriptParams.L a with
    | none => simp [hc] at hs
    | some ac =>
      have hb : ac.1.toBytes = a := (CanonicalRawTrace.decode_iff _ a ac).1 hc
      simp only [hc, Option.bind_some] at hs
      unfold AspisRows40.FinalByte.select at hs
      cases hp : parseAbsorb ac.1 with
      | none => simp [hp] at hs
      | some parsed =>
        obtain ⟨s, l, d⟩ := parsed
        simp only [hp, Option.bind_some] at hs
        cases hk : AspisRows40.Context.back AspisRows40.FinalByte.p
            (RawBoundedTrace.table SelectedTranscriptParams.L T) (n - 33) s with
        | none => simp [hk] at hs
        | some w =>
          obtain ⟨b, hbT⟩ := back_anch _ _ _ _ _ hk
          have hst : s = stateOfBytes a := by
            have := parseAbsorb_state ac.1 s l d hp
            rwa [hb] at this
          rw [← hst]
          exact table_anch T b s hbT

/-- If `decFinal` decodes an input that does not begin with the byte 85, the table holds a cell
whose answer is the state of the input's first 32 bytes. -/
theorem decFinal_anchor (e : Bytes) (T : Table Bytes State) (h0 : e.getD 0 0 ≠ 85)
    (h : AspisRows40.FinalStarts.decFinal e T ≠ none) : ∃ b, T b = some (stateOfBytes e) := by
  unfold AspisRows40.FinalStarts.decFinal AspisRows40.Starts.decAspis at h
  cases hd : RecordedBinaryExperimentBin.dec e T with
  | some r => exact dec_anch e T h0 (by simp [hd])
  | none =>
    simp only [hd] at h
    cases hf : AspisRows40.Starts.finalRow e with
    | none => simp [hf] at h
    | some n =>
      simp only [hf] at h
      exact fin_anch n e T h

/-- The contrapositive: an input that does not begin with the byte 85 and whose first 32 bytes
are the answer of no table cell is rejected at that table. -/
theorem decFinal_none_unanchored (e : Bytes) (T : Table Bytes State) (h0 : e.getD 0 0 ≠ 85)
    (hn : ¬ ∃ b, T b = some (stateOfBytes e)) :
    AspisRows40.FinalStarts.decFinal e T = none := by
  by_contra h
  exact hn (decFinal_anchor e T h0 h)

#print axioms anch_of_cellsWith
#print axioms anch_of_advPre
#print axioms seek_anch
#print axioms ipw_anch
#print axioms opw_anch
#print axioms fps_anch
#print axioms back_anch
#print axioms table_anch
#print axioms dec_anch
#print axioms fin_anch
#print axioms decFinal_anchor
#print axioms decFinal_none_unanchored
end AspisRR.Round216
end
