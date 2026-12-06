import AspisRRObligationOperationalRealization
import AspisRRObligationDecoderPaths

/-! Consequences of the exact privacy-side contracts. No final-domain hit
localization or mixed KS estimate is hidden in a contract here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Obligations
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling

/-- Arbitrary posterior test, including zero-mass cuts using total division.
There is no resampling or independence assertion after observing the cut. -/
theorem conditional_posterior (S : Simulator) (n : Nat)
    (code : Fin n → Public → History → Program Bytes State CallRecord)
    (law : ConditionalTableLaw S n code) (x : Public) (h : History)
    (gate : CallRecord → Bool) (score : CallRecord → ℚ) :
    ((S x h).map (fun ow => ow.2 * (if gate ow.1 then score ow.1 else 0))).sum /
      ((S x h).map (fun ow => ow.2 * (if gate ow.1 then (1 : ℚ) else 0))).sum =
    (mean (fun t : Fin n => lazyMean (code t x h) h.table
      (fun r => if gate r.2 then score r.2 else 0))) /
    (mean (fun t : Fin n => lazyMean (code t x h) h.table
      (fun r => if gate r.2 then (1 : ℚ) else 0))) := by
  rw [law x h (fun r => if gate r then score r else 0),
    law x h (fun r => if gate r then (1 : ℚ) else 0)]

/-- The public operational reply has exactly the projected call law, under
the same incoming table. The operational program retains its internal reads. -/
theorem operational_reply_law (S : Simulator) (n : Nat)
    (code : Fin n → Public → History → Program Bytes State CallRecord)
    (sim : Fin n → Public → History → Program Bytes State Reply)
    (law : ConditionalTableLaw S n code)
    (realization : OperationalRealization n code sim)
    (x : Public) (h : History) (f : Reply → ℚ) :
    ((S x h).map (fun ow => ow.2 * f ow.1.reply)).sum =
      mean (fun t : Fin n => lazyMean (sim t x h) h.table (fun r => f r.2)) := by
  rw [law x h (fun r => f r.reply)]
  apply mean_congr
  intro t
  rw [realization t x h, AspisRR.LazyContext.bind_law]
  rfl

/-- A producing read is present in the exact operational record, and its
answer is the actual completed oracle's answer, including cached reads. -/
theorem provider_read_origin (n c : Nat)
    (code : Fin n → Public → History → Program Bytes State CallRecord)
    (provider : ChronologicalProvider n c code)
    (t : Fin n) (x : Public) (h : History) (H : Bytes → State)
    (av : Bytes × State)
    (entry : av ∈ (eval (complete h.table H) (code t x h)).2.log) :
    av ∈ (eval (complete h.table H) (code t x h)).1 ∧
      av.2 = complete h.table H av.1 := by
  have logged := (provider.2 t x h H).1
  rw [logged] at entry
  exact ⟨entry, FS.eval_consistent _ _ av entry⟩

/-- Conditional full-path separation at every relevant annotated S start.
The source and final-path attachments are separate obligations. All source
and target producing reads are in the SAME complete collision event. -/
theorem conditional_decoder_separation {O : Type} (iv : State) (Q : Nat)
    (S : Simulator) (publicBytes : Public → Bytes)
    (drawn : Public → History → CallRecord → AspisRR.ReadScope.Draws)
    (path : Public → History → CallRecord → Nat → Option (State × List Bytes))
    (source : SourcePaths S publicBytes drawn path)
    (x : Public) (h : History) (ow : CallRecord × ℚ)
    (supported : ow ∈ S x h) (positive : 0 < ow.2)
    (H : Bytes → State) (r : View Bytes State O)
    (consistent : ∀ q ∈ r.1, q.2 = H q.1)
    (budget : firstReads emptyTable r.1 ≤ Q)
    (outside : ¬ AspisR1.BinCombinedMerkleCollision.Coll iv Q r)
    (complete : (h.log ++ ow.1.log).Sublist r.1)
    (target : Bytes) (roots : List State) (relevant : Nat → Prop)
    (decoder : DecoderPaths H r.1 h ow.1 target roots (path x h ow.1) relevant)
    (fresh : ∀ root ∈ roots, root ∉ (drawn x h ow.1).roots)
    (i : Nat) (av : Bytes × State) (selected : relevant i)
    (position : ow.1.log[i]? = some av) :
    AspisRows40.FinalStarts.decFinal av.1
      (AspisRR.LazyContext.finalTable h.table (ow.1.log.take i)) = none := by
  by_contra decoded
  obtain ⟨sourceRoot, targetRoot, suffixes, annotation, targetMem, targetPath, targetState⟩ :=
    decoder i av selected position decoded
  obtain ⟨sourceMem, sourcePath, sourceState⟩ := source x h ow supported positive H
    (fun q hq => consistent q (complete.subset hq)) i av sourceRoot suffixes position annotation
  have recordedPrefix : (h.log ++ ow.1.log.take i).Sublist r.1 :=
    ((List.Sublist.refl h.log).append (List.take_sublist i ow.1.log)).trans complete
  have equal : AspisRR.OriginPath.state H (publicBytes x) sourceRoot suffixes =
      AspisRR.OriginPath.state H target targetRoot suffixes :=
    AspisRR.ReadScope.bytes_injective (sourceState.symm.trans targetState)
  have rootsEqual := AspisRR.OriginPath.root_eq_of_state_eq iv Q H r consistent budget
    outside (publicBytes x) target sourceRoot targetRoot suffixes
    (sourcePath.trans recordedPrefix) targetPath equal
  exact fresh targetRoot targetMem (rootsEqual ▸ sourceMem)

#check @conditional_posterior
#print axioms conditional_posterior
#check @operational_reply_law
#print axioms operational_reply_law
#check @provider_read_origin
#print axioms provider_read_origin
#check @conditional_decoder_separation
#print axioms conditional_decoder_separation
end AspisRR.Obligations
end
