import AspisRR77AcceptedPrefix

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round77
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisR1 OraclePortStoredExperimentC4

def queryState (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (x : Public) (pf : LiteralProtocol.Proof) (b : SelectedTranscriptParams.Message) (d : Nat) : State :=
  QuerySampler.state SelectedTranscriptParams.params (fun a => H a.toBytes)
    (H (RawTranscriptFrameBytes.absorb (actualState D H x pf 31) 31 b.val)) d

theorem query_advance_read (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (x : Public) (pf : LiteralProtocol.Proof) (b : SelectedTranscriptParams.Message)
    (shape : LiteralTranscript.erase (pf 31) = .payload b) (d : Nat) (hd : d < 8) :
    let a := Fixed.advanceInput (queryState D H x pf b d)
    (a,H a) ∈ (eval H ((LiteralByteProtocol.protocol D).chain H x pf 31).toProgram).1 := by
  intro a
  apply pair_of_read
  have chain : (LiteralByteProtocol.protocol D).chain H x pf 31 =
      LiteralByteSampler.samp 31 ((LiteralByteProtocol.protocol D).transcript H x pf 31) (pf 31) := rfl
  rw [chain,sampler_erased 31 _ _ b shape,LiteralByteSampler.eval_eq]
  simp only [mapView,List.map_map,Function.comp_def]
  unfold LiteralTranscript.samp
  simp only [LiteralTranscript.erase]
  rw [UnifiedSampler.row_query]
  let P := LiteralTranscript.erasePrefix ((LiteralByteProtocol.protocol D).transcript H x pf 31)
  let ab := UnifiedSampler.absorb SelectedTranscriptParams.params 31 P b
  have pair := (QuerySamplerBridge.reads_pairs SelectedTranscriptParams.params
    (fun a => H a.toBytes) ab (UnifiedSampler.liftQuery (Cv := LiteralTranscript.E)) d hd).2
  obtain ⟨av,mem,eq⟩ := List.mem_map.mp pair
  refine List.mem_map.mpr ⟨av,mem,?_⟩
  change av.1.toBytes = a
  rw [eq,advanceA,Addr.toBytes_ofBytes]
  simp only [ab,P,OraclePortFrameShapesC6.absorb_bytes]
  rfl

theorem query_state_build (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (x : Public) (pf : LiteralProtocol.Proof) (c1 : State) (word : LiteralTranscript.C1Word)
    (b : Nat → SelectedTranscriptParams.Message)
    (initial : pf 0 = .initial c1 word)
    (payload : ∀ r, 0 < r → r ≤ 31 → LiteralTranscript.erase (pf r) = .payload (b r))
    (d : Nat) (hd : d ≤ 7) :
    queryState D H x pf (b 31) d = buildState H x c1 (fun r => (b r).val) (64+d) := by
  induction d with
  | zero =>
    have state := actual_before D H x pf c1 word b initial payload 31 (by omega) (by omega)
    change H (RawTranscriptFrameBytes.absorb (actualState D H x pf 31) 31 (b 31).val) = _
    rw [state]
    rfl
  | succ d ih =>
    have step : queryState D H x pf (b 31) (d+1) =
        H (Fixed.advanceInput (queryState D H x pf (b 31) d)) := by
      change H ((advanceA _ _).toBytes) = _
      rw [advanceA,Addr.toBytes_ofBytes]
      rfl
    rw [step,ih (by omega)]
    rw [show 64+(d+1) = (64+d)+1 by omega,buildState,
      query_advance x c1 _ _ (64+d+1) (by omega) (by omega)]

theorem canonical_recorded_queries (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (x : Public) (pf : LiteralProtocol.Proof) (c1 : State) (word : LiteralTranscript.C1Word)
    (b : Nat → SelectedTranscriptParams.Message) (log : List (Bytes × State))
    (initial : pf 0 = .initial c1 word)
    (payload : ∀ r, 0 < r → r ≤ 31 → LiteralTranscript.erase (pf r) = .payload (b r))
    (rows : ∀ r, r ≤ 31 → ∀ av ∈
      (eval H ((LiteralByteProtocol.protocol D).chain H x pf r).toProgram).1, av ∈ log)
    (d : Nat) (hd : d ≤ 7) :
    BuildRecorded H log x c1 (fun r => (b r).val) (64+d) := by
  induction d with
  | zero => exact canonical_recorded64 D H x pf c1 word b log initial payload rows
  | succ d ih =>
    rw [show 64+(d+1) = (64+d)+1 by omega]
    apply recorded_next H log x c1 _ (64+d) (ih (by omega))
    rw [query_advance x c1 _ _ _ (by omega) (by omega)]
    have read := query_advance_read D H x pf (b 31) (payload 31 (by omega) (by omega)) d (by omega)
    dsimp only at read
    rw [query_state_build D H x pf c1 word b initial payload d (by omega)] at read
    exact rows 31 (by omega) _ read

def queryPayload (pf : LiteralProtocol.Proof) : SelectedTranscriptParams.Message :=
  match LiteralTranscript.erase (pf 31) with
  | .initial _ => ⟨[],by simp⟩
  | .payload b => b

def actualQueryInput (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (f : Input) (d : Nat) : Bytes :=
  Fixed.challengeInput (queryState D H f.statement f.proof (queryPayload f.proof) d)

theorem accepted_query_receipts (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (accepted : (AspisR33.Run.run40 D P H).2.2 = true)
    (d : Nat) (hd : d ≤ 7) :
    ∃ (c1 : State) (p : Nat → Bytes),
      BuildRecorded H (AspisR33.Run.run40 D P H).1
        (AspisR33.Run.input P H).statement c1 p (64+d) ∧
      actualQueryInput D H (AspisR33.Run.input P H) d =
        Fixed.challengeInput (buildState H (AspisR33.Run.input P H).statement c1 p (64+d)) := by
  obtain ⟨c1,word,b,initial,payload,_⟩ := accepted_prefix D P H accepted
  refine ⟨c1,(fun r => (b r).val),?_,?_⟩
  · apply canonical_recorded_queries D H _ _ c1 word b _ initial payload _ d hd
    exact fun r hr av mem => actual_row_inclusion D P H r (by omega) av mem
  · have same : queryPayload (AspisR33.Run.input P H).proof = b 31 := by
      simp only [queryPayload,payload 31 (by omega) (by omega)]
    unfold actualQueryInput
    rw [same,query_state_build D H _ _ c1 word b initial payload d hd]

#print axioms query_advance_read
#print axioms query_state_build
#print axioms canonical_recorded_queries
#print axioms accepted_query_receipts
end AspisRR.Round77
end
