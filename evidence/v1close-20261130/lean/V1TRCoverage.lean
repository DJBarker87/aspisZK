import V1FullTRFootprint
import V1PublicPublicationLaw
import V1PreludeCoverage

noncomputable section
open Classical
namespace V1Close
open PTOP.ComposeReadback50P PTOP.ComposeChallenge40P PTOP.ComposeFactor33P
open PTOP.ComposeSeparation36sP PTOP.ComposeInstance44P
open PVSim PVSim.Causal PVSim.Prelude
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 2048
attribute [local irreducible] PModel.offset

theorem TR_coverage_from_blocks {C D : Type} (s : CallInputs21 C D) (store : Store)
    (hpre : publicPrecheck21 s = true) (entry : EntersMaterial44 s store)
    (hpref : ∀ i, i < B40+44 → (.prefixTranscript,i) ∈ indexCover33 (guarded33 s store))
    (hopen : ∀ i, i < B40+32 → (.opening,i) ∈ indexCover33 (guarded33 s store))
    (qs : List Nat) (bounds : ∀ i : Fin 22, qs.getD i.val 0 < 2^18) :
    CoversTR (guarded33 s store) (publicTRPositions qs) := by
  let Good := fun q : Block33 × Nat =>
    q ∈ indexCover33 (guarded33 s store) ∧ ¬tcIndex33 q ∧ ¬jIndex33 q
  have ha := A40_eq
  have hb := B40_eq
  have count := height18_count36s
  have hmat := entered_prelude_publication_coverage s store hpre entry
  have blocks : TRFootprintBlocks Good := by
    constructor
    · intro j hj
      exact ⟨hpref j (by omega),tr_prefix1_50 j hj⟩
    · intro j hj
      exact ⟨hpref _ (by omega),tr_prefix2_50 j hj⟩
    · intro j hj
      exact ⟨hopen _ (by omega),tr_openTree50 j hj⟩
    · intro j hj
      exact ⟨hmat .c1Salts j (Or.inr (Or.inr ⟨Or.inl rfl,hj⟩)),tr_c1Salts50 j⟩
    · intro j hj
      exact ⟨hmat .c2Salts j (Or.inr (Or.inr ⟨Or.inr rfl,hj⟩)),tr_c2Salts50 j⟩
    · intro j hj
      exact ⟨hopen _ (by omega),tr_openSalt50 j hj⟩
    · exact ⟨hmat .precommit 0 (Or.inl ⟨rfl,rfl⟩),by
        simp only [tcIndex33,jIndex33,site33]; trivial⟩
    · exact ⟨hmat .sourceBinding 1 (Or.inr (Or.inl ⟨rfl,by omega⟩)),by
        simp only [tcIndex33,jIndex33,site33]; trivial⟩
  intro q hq
  exact full_publication_slots_property Good blocks qs bounds q (List.mem_toFinset.mp hq)

#print axioms TR_coverage_from_blocks
end V1Close
