import AspisRR244Cases

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round244
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Operational AspisRR.VisitTrace OraclePortStoredExperimentC4
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.Round196 AspisRR.Round215 AspisRR.Round216 AspisRR.Round222 AspisRR.Round223
open AspisRR.Round224 AspisRR.Round226 AspisRR.Round228
attribute [local instance] Classical.propDecidable

theorem prover_first_paidK {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State) (Q : Nat) :
    ∃ bs : List KBlk,
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log ∧
      (run H (genNK tape C D)).2.2.1 = bs.flatMap KBlk.orig ∧
      GoodK tape D H bs 0 ∧
      ∀ (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input),
      bs = pre ++ KBlk.sub L inp true V :: post →
      let before := pre.flatMap KBlk.log ++ L
      ∀ (a : Bytes), a ∈ before.map Prod.fst →
      ∀ (T : Table Bytes State), (∀ b z, T b = some z → (b,z) ∈ before ++ V) →
      AspisRows40.FinalStarts.decFinal a T ≠ none → NodeInert (before ++ V) →
      FS.firstReads (fun _ => none) (before ++ V) ≤ Q →
      ∀ (j : Nat) (u' : State),
      (eval H (AspisR33.rowsR33 (AspisR33.pr D) inp.stored inp.proof 40 0
        ⟨inp.statement, []⟩)).1[j]? = some (a,u') →
      ¬ Round243.ReusedK bs (pre.filter KBlk.isSub).length →
      ¬ BinCombinedMerkleCollision.Coll iv Q (before ++ V, ()) →
      ¬ AspisRR.Round220.DomainPrefixAnswer (before ++ V) →
      ∃ (i : Nat) (u : State) (o : VisitTrace.Origin),
        before[i]? = some (a,u) ∧
        (run H (genNK tape C D)).2.2.1[i]? = some o ∧
        (∀ j, j < i → ∀ v, before[j]? ≠ some (a,v)) ∧
        (o = VisitTrace.Origin.adversary ∨
         (o = VisitTrace.Origin.verifier ∧
           ∃ (prior between : List KBlk) (L' V' : List (Bytes × State)) (inp' : Input) (ok' : Bool),
             pre = prior ++ KBlk.sub L' inp' ok' V' :: between ∧
             plenK prior + L'.length ≤ i ∧ i < plenK prior + L'.length + V'.length ∧
             (V', ok') = eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 inp') ∧
             a ∈ (pre.flatMap KBlk.log).map Prod.fst ∧
             Round227.fcount entAddr a
               (((pre.flatMap KBlk.log).zip (pre.flatMap KBlk.orig)).reverse.map entAddr)
               (blockSeg (KBlk.sub L inp true V)) = 0)) := by
  obtain ⟨bs, lg, og, good, cases⟩ := first_read_paid_or_reusedK tape C D H iv Q
  refine ⟨bs, lg, og, good, ?_⟩
  intro pre post L V inp eq before a mem T hT dec inert budget j u' hj noreuse nocoll nodomain
  obtain ⟨i, u, o, read, origin, least, h⟩ := cases pre post L V inp eq a mem T hT dec inert budget j u' hj
  refine ⟨i, u, o, read, origin, least, ?_⟩
  rcases h with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact (noreuse h).elim
  · exact (nocoll h).elim
  · exact (nodomain h).elim

#print axioms prover_first_paidK
end AspisRR.Round244
end
