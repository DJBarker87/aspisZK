import AspisRRBlitzB2aW2Ordered
import AspisRRBlitzB2aShapes

set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2aW2
open AspisRR.BlitzB2a AspisRR.Round77 AspisRR.Round222
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open HonestCall.Rev2 AspisR1 AspisR1.OraclePortStoredExperimentC4

/-- Boundary of the ordered argument, for ONE accepted verifier and frozen
patch table: a row contact at its initial frame or outside the covered points. -/
def PatchBoundary (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (ps : List (Bytes × State × Nat)) (i : Input) (points : Bytes → Prop) : Prop :=
  ∃ q u, (q,u) ∈ rowsLog D (effective ps H) i ∧ findPatch ps q ≠ none ∧
    ((∃ root, q = AspisRR.Fixed.semanticStartAddress i.statement root) ∨ ¬ points q)

theorem accepted_patch_boundary {O : Type} (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (ps : List (Bytes × State × Nat)) (i : Input) (v : View Bytes State O)
    (accepted : (eval (effective ps H) (AspisR33.HitMass.verifier D AspisRR.RealKSBridge.dsep i)).2 = true)
    (embed : ∀ a ∈ (verifierLog D (effective ps H) i).map Prod.fst,
      findPatch ps a = none → (a,H a) ∈ v.1)
    (points : Bytes → Prop) (T : List State) (cover : ParsedTargetCover points T)
    (q : Bytes) (read : q ∈ (rowsLog D (effective ps H) i).map Prod.fst)
    (patched : findPatch ps q ≠ none) :
    PatchBoundary D H ps i points ∨ AspisRR.RealReuseKS.TargetHit T v := by
  obtain ⟨root,_,_,classified,_⟩ := verifier_rows_chained D i.stored (effective ps H) i.statement i.proof
    (accepted_rowShape_sep D _ i accepted)
  obtain ⟨z,hz,eq⟩ := List.mem_map.mp read
  obtain ⟨n,hn⟩ := List.getElem?_of_mem hz
  have hr : (rowsLog D (effective ps H) i)[n]? = some (q,z.2) := by rw [← eq]; exact hn
  obtain ⟨tail,htail⟩ := verifier_rows_split D (effective ps H) i
  have hem a s (ha : (a,s) ∈ rowsLog D (effective ps H) i) (hp : findPatch ps a = none) :
      (a,H a) ∈ v.1 := by
    apply embed a _ hp
    rw [htail]
    exact List.mem_map.mpr ⟨(a,s),List.mem_append_left _ ha,rfl⟩
  rcases classified_patch_contact i.statement _ root _ ps H v classified
    (fun z hz => FS.eval_consistent _ _ z hz) hem points T cover n q z.2 hr patched with
    ⟨j,a,s,ha,hp,hinit | hout⟩ | hit
  · exact Or.inl ⟨a,s,List.mem_of_getElem? ha,hp,Or.inl ⟨root,hinit⟩⟩
  · exact Or.inl ⟨a,s,List.mem_of_getElem? ha,hp,Or.inr hout⟩
  · exact Or.inr hit

/-- Provider-side frame conformance of ONE patch table relative to a new
statement. Every installed address has some other statement's grammar. This
is not implied for hidden calls merely by NEW among delivered statements. -/
def ForeignPatchFrames (ps : List (Bytes × State × Nat)) (x : AspisRR.Public) : Prop :=
  ∀ q, findPatch ps q ≠ none → ∃ y : AspisRR.Public,
    x.pubBytes ≠ y.pubBytes ∧ TranscriptFrame y q

theorem foreign_initial_unpatched (ps : List (Bytes × State × Nat)) (x : AspisRR.Public)
    (frames : ForeignPatchFrames ps x) (root : State) :
    findPatch ps (AspisRR.Fixed.semanticStartAddress x root) = none := by
  by_contra hp
  obtain ⟨y,neq,frame⟩ := frames _ hp
  exact initial_not_foreign_frame x y root neq frame

theorem accepted_rows_unpatched {O : Type} (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (ps : List (Bytes × State × Nat)) (i : Input) (v : View Bytes State O)
    (accepted : (eval (effective ps H) (AspisR33.HitMass.verifier D AspisRR.RealKSBridge.dsep i)).2 = true)
    (embed : ∀ a ∈ (verifierLog D (effective ps H) i).map Prod.fst,
      findPatch ps a = none → (a,H a) ∈ v.1)
    (T : List State) (cover : ParsedTargetCover (fun q => findPatch ps q ≠ none) T)
    (initial : ∀ root, findPatch ps (AspisRR.Fixed.semanticStartAddress i.statement root) = none)
    (clean : ¬ AspisRR.RealReuseKS.TargetHit T v) :
    ∀ q ∈ (rowsLog D (effective ps H) i).map Prod.fst, findPatch ps q = none := by
  intro q hq
  by_contra hp
  rcases accepted_patch_boundary D H ps i v accepted embed _ T cover q hq hp with
    ⟨a,s,_,ha,⟨root,eq⟩ | hn⟩ | hit
  · exact ha (eq.symm ▸ initial root)
  · exact hn ha
  · exact clean hit

/-- All eight pairs really occur, even if the query scan selects an earlier
advance as its exit. Induction is on an arbitrary pair count. -/
theorem pairs_squeeze_mem (H : Bytes → State) (n : Nat) :
    ∀ s k, k < n → (AspisRR.Fixed.challengeInput (pst H s k),
      H (AspisRR.Fixed.challengeInput (pst H s k))) ∈ pairsLog H n s := by
  induction n with
  | zero => intro s k hk; omega
  | succ n ih =>
    intro s k hk
    cases k with
    | zero => exact List.mem_cons_self ..
    | succ k => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih _ k (by omega)))

abbrev queryStart (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (i : Input) : State :=
  H (RawTranscriptFrameBytes.absorb (SS D i.stored H i.statement i.proof 31) 31
    (PL D i.stored H i.statement i.proof 31))

/-- FULL programmed eight-squeeze exclusion for an accepted model verifier.
All states here are computed under effective ps H. The two geometric provider
conditions (all-installed cover and initial separation) are explicit. -/
theorem eight_squeezes_effective {O : Type} (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (ps : List (Bytes × State × Nat)) (i : Input) (v : View Bytes State O)
    (accepted : (eval (effective ps H) (AspisR33.HitMass.verifier D AspisRR.RealKSBridge.dsep i)).2 = true)
    (embed : ∀ a ∈ (verifierLog D (effective ps H) i).map Prod.fst,
      findPatch ps a = none → (a,H a) ∈ v.1)
    (T : List State) (cover : ParsedTargetCover (fun q => findPatch ps q ≠ none) T)
    (initial : ∀ root, findPatch ps (AspisRR.Fixed.semanticStartAddress i.statement root) = none)
    (clean : ¬ AspisRR.RealReuseKS.TargetHit T v) :
    ∀ k, k < 8 → findPatch ps (AspisRR.Fixed.challengeInput
      (pst (effective ps H) (queryStart D (effective ps H) i) k)) = none := by
  intro k hk
  apply accepted_rows_unpatched D H ps i v accepted embed T cover initial clean
  obtain ⟨msg,hm⟩ := (accepted_rowShape_sep D (effective ps H) i accepted).2 31 (by omega) (by omega)
  have hp : PL D i.stored (effective ps H) i.statement i.proof 31 = msg.val := by simp [PL,hm]
  have hrow := (row_query_log (effective ps H) (TP D i.stored (effective ps H) i.statement i.proof 31) (MS D i.stored (effective ps H) i.statement i.proof 31) msg hm).1
  have hmemb := pairs_squeeze_mem (effective ps H) 8 (queryStart D (effective ps H) i) k hk
  apply List.mem_map.mpr
  refine ⟨(AspisRR.Fixed.challengeInput (pst (effective ps H) (queryStart D (effective ps H) i) k),
    effective ps H (AspisRR.Fixed.challengeInput (pst (effective ps H) (queryStart D (effective ps H) i) k))),?_,rfl⟩
  rw [show rowsLog D (effective ps H) i = VL D i.stored (effective ps H) i.statement i.proof 40 from
    rows_log_eq D i.stored (effective ps H) i.statement i.proof]
  apply List.mem_flatten.mpr
  refine ⟨RL D i.stored (effective ps H) i.statement i.proof 31,
    List.mem_map.mpr ⟨31,List.mem_range.mpr (by omega),rfl⟩,?_⟩
  rw [RL_eq_row,hrow]
  apply List.mem_cons_of_mem
  simpa only [queryStart,hp,SS] using hmemb

end AspisRR.BlitzB2aW2
#print axioms AspisRR.BlitzB2aW2.accepted_patch_boundary
#check @AspisRR.BlitzB2aW2.foreign_initial_unpatched
#print axioms AspisRR.BlitzB2aW2.foreign_initial_unpatched
#print axioms AspisRR.BlitzB2aW2.accepted_rows_unpatched
#check @AspisRR.BlitzB2aW2.pairs_squeeze_mem
#print axioms AspisRR.BlitzB2aW2.pairs_squeeze_mem
#check @AspisRR.BlitzB2aW2.eight_squeezes_effective
#print axioms AspisRR.BlitzB2aW2.eight_squeezes_effective
