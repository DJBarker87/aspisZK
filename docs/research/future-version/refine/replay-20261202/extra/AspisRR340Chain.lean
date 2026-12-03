import AspisRR340Decoder

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round340
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft
open OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
open AspisOneTx AspisR33 AspisR33.Run
open AspisRR.Round77
attribute [local instance] Classical.propDecidable

open AspisRR.Round226 AspisRR.Round228 AspisRR.Round318 AspisRR.Round320
open AspisRR.Round322 AspisRR.Round324 AspisRR.Round325 AspisRR.Round326
open AspisRR.Round98

open AspisRR.Round331

open AspisRR.Round334

open AspisRR.Round102
open AspisRR.Round111
attribute [local irreducible] buildState

theorem opening_chain_unique {O : Type} (H : Bytes → State) (iv : State) (Q : Nat)
    (z : View Bytes State O) (f : Round105.Prefix) (s u : Selection)
    (sub : ∀ av ∈ f.log, av ∈ z.1) (consistent : ∀ av ∈ z.1, av.2 = H av.1)
    (budget : firstReads emptyTable z.1 ≤ Q) (clean : ¬ BinCombinedMerkleCollision.Coll iv Q z)
    (left : OpeningChain f s) (right : OpeningChain f u) :
    s.absorb = u.absorb ∧ s.block = u.block := by
  obtain ⟨x,ss,fx,rx,sx,ax⟩ := left
  obtain ⟨y,us,fy,ry,sy,ay⟩ := right
  have cp : ∀ av ∈ f.log, av.2 = H av.1 := fun av mem => consistent av (sub av mem)
  have es := Round110.prefixChain_states H f.log cp s.absorb ss s.block.val rx sx
  have eu := Round110.prefixChain_states H f.log cp u.absorb us u.block.val ry sy
  have read (a : Bytes) (v : State) (mem : (a,v) ∈ f.log) : FS2.Duplex.Read z.1 a :=
    List.mem_map.mpr ⟨_,sub _ mem,rfl⟩
  obtain ⟨same,block⟩ := Round110.chain_overlap_prefix H iv Q z consistent budget clean
    x y s.absorb u.absorb .opening .opening fx fy (by intro h; cases h) (by intro h; cases h)
    (read _ _ rx) (read _ _ ry) s.block.val u.block.val s.block.isLt u.block.isLt
    (fun n hn => by rw [← es n (by omega)]; exact read _ _ (sx n hn))
    (fun n hn => by rw [← eu n (by omega)]; exact read _ _ (sy n hn))
    (by rw [← es _ (le_refl _),← eu _ (le_refl _),← ax,← ay])
  exact ⟨same,Fin.ext block⟩

theorem parsed_logged_chain (D : LiteralByteProtocol.Decoder) (P : Prover)
    (decision : Decision) (H : Bytes → State) (p : Parsed)
    (hp : AspisOneTx.parseReachedS (AspisR33.Run.input P H).stored
      (AspisR33.Run.reached40 D P H) = some p) :
    ∃ (x : Public) (a : Bytes), Round84.Frame x .opening a ∧
      Round116.CachedScanner.ChainReceipt a (fun i => chainState H a i.val)
        (fun i => H (Fixed.challengeInput (chainState H a i.val)))
        ((eval H (HitMass.original D decision P)).1,()) ∧
      ∀ i : Fin 8, actualQueryInput D H (AspisR33.Run.input P H) i.val =
        Fixed.challengeInput (chainState H a i.val) := by
  obtain ⟨c,word,b,initial,payload,recorded⟩ := Round327.parsed_prefix D decision P H p hp
  let x := (AspisR33.Run.input P H).statement
  let pay := fun r => (b r).val
  let a := buildAddress H x c pay 64
  have start : H a = buildState H x c pay 64 := buildAddress_state H x c pay 64
  have states : ∀ n, n ≤ 7 → queryState D H x (AspisR33.Run.input P H).proof (b 31) n =
      chainState H a n := by
    intro n
    induction n with
    | zero => intro _; rw [query_state_build D H _ _ c word b initial payload 0 (by omega)]; exact start.symm
    | succ n ih =>
      intro hn
      change H ((advanceA _ (queryState D H x (AspisR33.Run.input P H).proof (b 31) n)).toBytes) = _
      rw [advanceA,Addr.toBytes_ofBytes,ih (by omega)]
      rfl
  have aligned := (AspisOneTx.parsedS _ _ p hp).2.2.1
  rw [AspisR33.Run.reached_take33] at aligned
  obtain ⟨_,_,_,_,rows⟩ := aligned
  obtain ⟨msg,challenge,row,wire⟩ := rows 31 (by omega) (by omega)
  obtain ⟨c',atRow⟩ := OraclePortReachedRootsC6.erased_index D P H 31 (by omega)
  have eqMsg := congrArg Prod.fst (Option.some.inj (atRow.symm.trans row))
  rw [payload 31 (by omega) (by omega)] at eqMsg
  have payEq : (b 31).val = framed (slice p.wire 8007 2048) := by
    rw [TranscriptView.Message.payload.inj eqMsg,wire]
    rfl
  have wireLen := AspisOneTx.parsedSummed_length _ _ (AspisOneTx.parsedS _ _ p hp).1
  have rawLen : (slice p.wire 8007 2048).length = 2048 := by
    simp only [slice,List.length_take,List.length_drop]
    omega
  have absorb : a = RawTranscriptFrameBytes.absorb (buildState H x c pay 63) 31 (b 31).val := by
    rw [show a = buildAddress H x c pay 64 from rfl,buildAddress]
    rfl
  have frame : Round84.Frame x .opening a := by
    rw [absorb,payEq]
    simpa only [framed,rawLen,show le32 2048 = RawTranscriptFrameBytes.lengthBytes 2048 from rfl] using
      Round87.opening_framed x (buildState H x c pay 63) 31 2048 _ rfl rawLen
  refine ⟨x,a,frame,⟨?_,?_,?_⟩,?_⟩
  · simpa only [chainState,start] using recorded _ (buildAddress_mem H x c pay 64)
  · intro i
    have read := Round327.row_inclusion D decision P H 31 (by omega) _
      (query_advance_read D H x (AspisR33.Run.input P H).proof (b 31)
        (payload 31 (by omega) (by omega)) i.val (by omega))
    rw [states _ (by omega)] at read
    exact read
  · intro i
    have read := Round327.row_inclusion D decision P H 31 (by omega) _
      (query_squeeze_read D H x (AspisR33.Run.input P H).proof (b 31)
        (payload 31 (by omega) (by omega)) i.val i.isLt)
    rwa [states _ (by omega)] at read
  · intro i
    have same : queryPayload (AspisR33.Run.input P H).proof = b 31 := by
      simp only [queryPayload,payload 31 (by omega) (by omega)]
    unfold actualQueryInput
    rw [same,states _ (by omega)]


#print axioms opening_chain_unique
#print axioms parsed_logged_chain
end AspisRR.Round340
end
