import AspisRRBlitzB2aBinding
import AspisRRBlitzB2aW2Cover

/-! Ordered provenance and a first-patched-read argument on the EFFECTIVE
oracle. Patched predecessors are eliminated by strict descent in the read log. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2aW2
open AspisRR.BlitzB2a AspisRR.Round77 AspisRR.Round222
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open HonestCall.Rev2
open AspisR1

/-- Every positive producing phase carries its preceding state in one of the
existing parser coordinates; reseeding uses the trailing coordinate. -/
theorem producing_parser (x : AspisRR.Public) (root s : State) (pl : Nat → Bytes)
    (n : Nat) (hn : n ≠ 0) :
    ∃ j : Fin 5, AspisRR.RoundKS60.nodeCTarget j (producingInput x root pl n s) = some s := by
  by_cases h55 : n = 55
  · subst n
    refine ⟨2, ?_⟩
    change BinRawByteCollisionTargets.trailing (producingInput x root pl 55 s) = some s
    simp only [AspisRR.Round220.producing_reseed, RawTranscriptFrameBytes.reseed]
    exact BinRawByteCollisionTargets.trailing_frame _ s
  · refine ⟨4, ?_⟩
    change BinRawByteCollisionTargets.fixed 0 (producingInput x root pl n s) = some s
    apply BinRawByteCollisionTargets.prefix_of_take
    simp only [producingInput, if_neg hn, if_neg h55]
    split_ifs <;>
      simp [RawTranscriptFrameBytes.rowZero, RawTranscriptFrameBytes.absorb,
        AspisRR.Fixed.advanceInput, List.append_assoc, List.take_append, bytes_length]

/-- Strictly earlier predecessor in the SAME row-prefix log. -/
theorem row_ordered (x : AspisRR.Public) (L : List (Bytes × State)) (root : State)
    (pl : Nat → Bytes) (i : Nat) (q : Bytes) (u : State)
    (read : L[i]? = some (q,u)) (row : RowRead x L root pl i q u) :
    q = AspisRR.Fixed.semanticStartAddress x root ∨
      ∃ j a s, j < i ∧ L[j]? = some (a,s) ∧
        ∃ r : Fin 5, AspisRR.RoundKS60.nodeCTarget r q = some s := by
  rcases row with ⟨n, _, chain⟩ | ⟨s,n,j,eq,_,earlier,chain⟩
  · cases chain with
    | start j s h => exact Or.inl (congrArg Prod.fst (Option.some.inj (read.symm.trans h)))
    | step n j k s t prior earlier bound h =>
      have eq : q = _ := congrArg Prod.fst (Option.some.inj (read.symm.trans h))
      obtain ⟨a,ha⟩ := chain_idx prior
      exact Or.inr ⟨j,a,s,earlier,ha,by rw [eq]; exact producing_parser x root s pl (n+1) (by omega)⟩
    | resume32 n j k s t prior selected earlier h =>
      have eq : q = _ := congrArg Prod.fst (Option.some.inj (read.symm.trans h))
      obtain ⟨a,ha⟩ := chain_idx prior
      exact Or.inr ⟨j,a,s,earlier,ha,by rw [eq]; exact producing_parser x root s pl 73 (by omega)⟩
  · obtain ⟨a,ha⟩ := chain_idx chain
    exact Or.inr ⟨j,a,s,earlier,ha,4,eq.symm ▸ challenge_parser s⟩

/-- The only surviving first-contact cases are a patched initial frame or a
patched point OUTSIDE the chosen cover. The target event uses raw reads, never
programmed answers. This holds even with zero raw-read budget. -/
theorem classified_patch_contact {O : Type} (x : AspisRR.Public)
    (L : List (Bytes × State)) (root : State) (pl : Nat → Bytes)
    (ps : List (Bytes × State × Nat)) (H : Bytes → State) (v : View Bytes State O)
    (classified : Classified x L root pl)
    (consistent : ∀ z ∈ L, z.2 = effective ps H z.1)
    (embed : ∀ a s, (a,s) ∈ L → findPatch ps a = none → (a,H a) ∈ v.1)
    (points : Bytes → Prop) (T : List State) (cover : ParsedTargetCover points T)
    (i : Nat) (q : Bytes) (u : State) (read : L[i]? = some (q,u))
    (patched : findPatch ps q ≠ none) :
    (∃ (j : Nat) (a : Bytes) (s : State), L[j]? = some (a,s) ∧ findPatch ps a ≠ none ∧
      (a = AspisRR.Fixed.semanticStartAddress x root ∨ ¬ points a)) ∨
      AspisRR.RealReuseKS.TargetHit T v := by
  classical
  induction i using Nat.strong_induction_on generalizing q u with
  | h i ih =>
    by_cases point : points q
    · rcases row_ordered x L root pl i q u read (classified i q u read) with initial | ⟨j,a,s,lt,hr,r,ht⟩
      · exact Or.inl ⟨i,q,u,read,patched,Or.inl initial⟩
      · by_cases raw : findPatch ps a = none
        · have hs := consistent (a,s) (List.mem_of_getElem? hr)
          have eq : s = H a := by simpa only [effective, raw] using hs
          exact Or.inr ⟨(a,H a), embed a s (List.mem_of_getElem? hr) raw,
            eq ▸ cover q point r s ht⟩
        · exact ih j lt a s hr raw
    · exact Or.inl ⟨i,q,u,read,patched,Or.inr point⟩

/-- A useful fully programmed corollary: with a cover of ALL installed points
and an unpatched initial frame, every row read is unpatched outside TargetHit. -/
theorem classified_all_unpatched {O : Type} (x : AspisRR.Public)
    (L : List (Bytes × State)) (root : State) (pl : Nat → Bytes)
    (ps : List (Bytes × State × Nat)) (H : Bytes → State) (v : View Bytes State O)
    (classified : Classified x L root pl)
    (consistent : ∀ z ∈ L, z.2 = effective ps H z.1)
    (embed : ∀ a s, (a,s) ∈ L → findPatch ps a = none → (a,H a) ∈ v.1)
    (T : List State) (cover : ParsedTargetCover (fun q => findPatch ps q ≠ none) T)
    (initial : findPatch ps (AspisRR.Fixed.semanticStartAddress x root) = none)
    (clean : ¬ AspisRR.RealReuseKS.TargetHit T v) :
    ∀ (i : Nat) (q : Bytes) (u : State), L[i]? = some (q,u) → findPatch ps q = none := by
  intro i q u read
  by_contra patched
  rcases classified_patch_contact x L root pl ps H v classified consistent embed _ T cover i q u read patched with
    ⟨j,a,s,_,hp,ha | ha⟩ | hit
  · exact hp (ha.symm ▸ initial)
  · exact ha hp
  · exact clean hit

end AspisRR.BlitzB2aW2
#check AspisRR.BlitzB2aW2.producing_parser
#print axioms AspisRR.BlitzB2aW2.producing_parser
#check AspisRR.BlitzB2aW2.row_ordered
#print axioms AspisRR.BlitzB2aW2.row_ordered
#check AspisRR.BlitzB2aW2.classified_patch_contact
#print axioms AspisRR.BlitzB2aW2.classified_patch_contact
#check AspisRR.BlitzB2aW2.classified_all_unpatched
#print axioms AspisRR.BlitzB2aW2.classified_all_unpatched
