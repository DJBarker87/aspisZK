import AspisRR248Score

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round249
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Operational AspisRR.VisitTrace OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round227 AspisRR.Round228 AspisRR.Round248
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.Round196 AspisRR.Round215 AspisRR.Round216 AspisRR.Round222 AspisRR.Round223
open AspisRR.Round224
attribute [local instance] Classical.propDecidable

/-- Two least indices of the same address in one log coincide. -/
theorem least_index_unique {A E : Type} (addr : E → A) (xs : List E)
    (i j : Nat) (e f : E) (a : A)
    (hi : xs[i]? = some e) (hj : xs[j]? = some f)
    (ei : addr e = a) (fj : addr f = a)
    (mini : ∀ m, m < i → ∀ x, xs[m]? = some x → addr x ≠ a)
    (minj : ∀ m, m < j → ∀ x, xs[m]? = some x → addr x ≠ a) : i = j := by
  by_contra h
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact minj i hlt e hi ei
  · exact mini j hgt f hj fj

/-- The reader identified by its least index is the entry carrying the score. -/
theorem genNK_indexed_first_charge {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (wA wV : ℚ)
    (hA : 0 ≤ wA) (hV : 0 ≤ wV) (a : Bytes) (i : Nat) (e : Ent)
    (read : ((run H (genNK tape C D)).1.zip (run H (genNK tape C D)).2.2.1)[i]? = some e)
    (address : entAddr e = a)
    (least : ∀ j, j < i → ∀ f,
      ((run H (genNK tape C D)).1.zip (run H (genNK tape C D)).2.2.1)[j]? = some f → entAddr f ≠ a) :
    wK wA wV e ≤ kScore wA wV
      ((run H (genNK tape C D)).1, (run H (genNK tape C D)).2.2.1) := by
  have mem : a ∈ ((run H (genNK tape C D)).1.zip
      (run H (genNK tape C D)).2.2.1).map entAddr :=
    List.mem_map.mpr ⟨e, List.mem_of_getElem? read, address⟩
  obtain ⟨pre, f, post, split, addr, fresh, score, _, _⟩ :=
    genNK_address_first_charge tape C D H wA wV hA hV a mem
  have fr : ((run H (genNK tape C D)).1.zip
      (run H (genNK tape C D)).2.2.1)[pre.length]? = some f := by
    rw [split]
    simp
  have fm : ∀ j, j < pre.length → ∀ x,
      ((run H (genNK tape C D)).1.zip (run H (genNK tape C D)).2.2.1)[j]? = some x → entAddr x ≠ a := by
    intro j hj x hx he
    rw [split, List.getElem?_append_left hj] at hx
    exact fresh (List.mem_map.mpr ⟨x, List.mem_of_getElem? hx, he⟩)
  have eq := least_index_unique entAddr _ i pre.length e f a read fr address addr least fm
  rw [eq] at read
  have ef : e = f := Option.some.inj (read.symm.trans fr)
  simpa [ef] using score

/-- A first read in a prefix contributes its aligned origin weight to the score. -/
theorem genNK_prefix_first_charge {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (wA wV : ℚ)
    (hA : 0 ≤ wA) (hV : 0 ≤ wV) (before rest : List (Bytes × State))
    (hprefix : (run H (genNK tape C D)).1 = before ++ rest)
    (a : Bytes) (i : Nat) (u : State) (o : VisitTrace.Origin)
    (read : before[i]? = some (a,u))
    (origin : (run H (genNK tape C D)).2.2.1[i]? = some o)
    (least : ∀ j, j < i → ∀ v, before[j]? ≠ some (a,v)) :
    wK wA wV ((a,u),o) ≤ kScore wA wV
      ((run H (genNK tape C D)).1, (run H (genNK tape C D)).2.2.1) := by
  have hi : i < before.length := (List.getElem?_eq_some_iff.mp read).1
  have full : (run H (genNK tape C D)).1[i]? = some (a,u) := by
    rw [hprefix, List.getElem?_append_left hi]; exact read
  apply genNK_indexed_first_charge tape C D H wA wV hA hV a i ((a,u),o)
  · exact List.getElem?_zip_eq_some.mpr ⟨full, origin⟩
  · rfl
  · intro j hj f hf he
    have hjb : j < before.length := Nat.lt_trans hj hi
    have hf' := (List.getElem?_zip_eq_some.mp hf).1
    have faddr : f.1.1 = a := he
    have hbefore : before[j]? = some f.1 := by
      rw [← List.getElem?_append_left hjb, ← hprefix]
      exact hf'
    cases hp : f.1 with
    | mk x y =>
      have xa : x = a := by simpa [hp] using faddr
      subst x
      exact least j hj y (by simpa [hp] using hbefore)

/-- The paid prefix reader has its origin weight in the campaign score. -/
theorem forged_start_prefix_charged {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State) (Q : Nat)
    (wA wV : ℚ) (hA : 0 ≤ wA) (hV : 0 ≤ wV) :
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
               (blockSeg (KBlk.sub L inp true V)) = 0)) ∧
        wK wA wV ((a,u),o) ≤ kScore wA wV
          ((run H (genNK tape C D)).1, (run H (genNK tape C D)).2.2.1) := by
  obtain ⟨bs, lg, og, good, paid⟩ := Round244.prover_first_paidK tape C D H iv Q
  refine ⟨bs, lg, og, good, ?_⟩
  intro pre post L V inp eq before a mem T hT dec inert budget j u' hj noreuse nocoll nodomain
  obtain ⟨i, u, o, read, origin, least, kind⟩ :=
    paid pre post L V inp eq a mem T hT dec inert budget j u' hj noreuse nocoll nodomain
  have hp : (run H (genNK tape C D)).1 = before ++ (V ++ post.flatMap KBlk.log) := by
    rw [lg, eq]
    simp [before, KBlk.log, List.flatMap_append, List.append_assoc]
  exact ⟨i, u, o, read, origin, least, kind,
    genNK_prefix_first_charge tape C D H wA wV hA hV before _ hp a i u o read origin least⟩

#print axioms least_index_unique
#print axioms genNK_indexed_first_charge
#print axioms genNK_prefix_first_charge
#print axioms forged_start_prefix_charged
end AspisRR.Round249
end
