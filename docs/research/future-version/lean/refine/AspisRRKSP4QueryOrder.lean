import AspisRRKS115Adjacent
import R1QueryContinuation

/-! The query row's selected exit precedes the next frame under nodeC targets. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.RoundKSP4
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1

theorem query_before_next {M Cv : Type} {L : Nat} (p : Params M Cv L)
    (hD : 5 ≤ p.D) (H : Bytes → State) (tr : List (Bytes × State)) (iv : State) (Q : Nat)
    (consistent : ∀ q ∈ tr, q.2 = H q.1) (budget : firstReads emptyTable tr ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable tr)
    (P : UnifiedSampler.Prefix M Cv L) (m : M) (next : Bytes)
    (reads : ∀ x ∈ (eval H (ProgramSamplerMap.map Addr.toBytes
      (UnifiedSampler.samp p hD 31 P (.payload m))).toProgram).1.map Prod.fst, Read tr x)
    (nextRead : Read tr next)
    (target : AspisRR.RoundKS60.nodeCTarget 4 next = some
      (eval H (ProgramSamplerMap.map Addr.toBytes
        (UnifiedSampler.samp p hD 31 P (.payload m))).toProgram).2.2) :
    Before tr (UnifiedSampler.absorb p 31 P m).toBytes next := by
  let a := UnifiedSampler.absorb p 31 P m
  let Hb : Addr L → State := fun b => H b.toBytes
  let s := QuerySampler.state p Hb (H a.toBytes)
  have mapped := eval_rename Addr.toBytes H
    (UnifiedSampler.samp p hD 31 P (.payload m)).toProgram
  have heval : eval H (ProgramSamplerMap.map Addr.toBytes
      (UnifiedSampler.samp p hD 31 P (.payload m))).toProgram =
      mapView Addr.toBytes (eval Hb (UnifiedSampler.samp p hD 31 P (.payload m)).toProgram) := by
    unfold ProgramSamplerMap.map
    rw [ProgramSamplerMap.toProgram_fromProgram]
    exact mapped
  have convert (x : Addr L)
      (hx : x ∈ (eval Hb (QuerySamplerBridge.sampler p a (UnifiedSampler.liftQuery (Cv := Cv))).toProgram).1.map Prod.fst) :
      Read tr x.toBytes := by
    apply reads
    rw [heval, UnifiedSampler.row_query]
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp hx
    exact List.mem_map.mpr ⟨(x.toBytes,q.2), List.mem_map.mpr ⟨q,hq,Prod.ext
      (congrArg Addr.toBytes eq) rfl⟩, rfl⟩
  have aRead : Read tr a.toBytes := convert a (QuerySamplerBridge.reads_absorb p Hb a (UnifiedSampler.liftQuery (Cv := Cv)))
  have advRead (k : Nat) (hk : k < 8) : Read tr (advanceA p (s k)).toBytes :=
    convert _ (QuerySamplerBridge.reads_pairs p Hb a (UnifiedSampler.liftQuery (Cv := Cv)) k hk).2
  have before (k : Nat) (hk : k < 8) : Before tr a.toBytes (advanceA p (s k)).toBytes := by
    induction k with
    | zero =>
      apply AllAddressCollisionTrace.parsed_target_after iv AspisRR.RoundKS60.nodeCTarget
        H tr Q consistent budget clean 4 a.toBytes _ aRead (advRead 0 hk)
      exact AspisRR.RoundKS112.advance_target p _
    | succ k ih =>
      have last : Before tr (advanceA p (s k)).toBytes (advanceA p (s (k+1))).toBytes := by
        apply AllAddressCollisionTrace.parsed_target_after iv AspisRR.RoundKS60.nodeCTarget
          H tr Q consistent budget clean 4 _ _ (advRead k (by omega)) (advRead (k+1) hk)
        exact AspisRR.RoundKS112.advance_target p _
      exact before_trans tr (ih (by omega)) last
  have selected : (QueryFirstRead.result p Hb s).2 ∈ (List.range 8).map (fun k => s (k+1)) :=
    QueryContinuation.eight_pair_continuation (QueryStateList.blocks p Hb s 8)
      (QueryStateList.advances s 8) (s 0)
      (by simp [QueryStateList.blocks]) (by simp [QueryStateList.advances])
  obtain ⟨k,hk,eq⟩ := List.mem_map.mp selected
  have hk8 : k < 8 := List.mem_range.mp hk
  have output : (eval H (ProgramSamplerMap.map Addr.toBytes
      (UnifiedSampler.samp p hD 31 P (.payload m))).toProgram).2.2 =
      (QueryFirstRead.result p Hb s).2 := by
    rw [heval, UnifiedSampler.row_query]
    change (eval Hb (QuerySamplerBridge.sampler p a (UnifiedSampler.liftQuery (Cv := Cv))).toProgram).2.2 = _
    rw [QuerySamplerBridge.output]
    rfl
  have last : Before tr (advanceA p (s k)).toBytes next := by
    apply AllAddressCollisionTrace.parsed_target_after iv AspisRR.RoundKS60.nodeCTarget
      H tr Q consistent budget clean 4 _ next (advRead k hk8) nextRead
    rw [target, output, ← eq]
    rfl
  exact before_trans tr (before k hk8) last

#print axioms query_before_next
end AspisRR.RoundKSP4
end
