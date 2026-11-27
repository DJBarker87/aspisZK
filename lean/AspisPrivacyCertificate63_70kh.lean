import AspisPrivacyCertificate63_70kg
import ComposeReadback50aP
import AspisPrivacyCertificate63_70jn

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic27P PTOP.ComposeArithmetic23P PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

/-- The two original first-row lookup spellings return the same bytes. -/
theorem game_payload_record70 (g : GamePublication) (row : Nat) : g.payload10 row = recordPayload23 g.pub row := by
  have pred : (fun p : PublishedRecord8 => decide (p.row = row)) = (fun p => p.row == row) := by
    funext p
    by_cases eq : p.row = row <;> simp [eq]
  unfold GamePublication.payload10 recordPayload23
  rw [pred]

theorem native_publishing_record_fields70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (gu : Good65 s0 store publish0 Dc67 x u) (gv : Good65 s0 store publish0 Dc67 x v)
    (cl : classMap62 s0 store x u = classMap62 s0 store x v)
    (overlap : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j)
    (k : Fin 8) (pu pv : Publication)
    (hu : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pu)
    (hv : (eval (nativeLabelHash36s (nativeHash68 s0 store x v))
      (guarded33 (withCoins50 s0 (jointCoins62 v)) store)).2.outcome = .published k.val pv) :
    pu.roots.1 = pv.roots.1 ∧ pu.roots.2.1 = pv.roots.2.1 ∧ pu.records = pv.records ∧
      ∀ row, 14 ≤ row → row ≤ 31 → recordPayload23 pu row = recordPayload23 pv row := by
  have chain := native_publishing_chain70 s0 store publish0 guard_added c2width_added x u v gu gv cl overlap k pu pv hu hv
  have payload := native_publishing_payload_step70 s0 store publish0 guard_added c2width_added x u v gu gv cl overlap k pu pv hu hv
  let gU : GamePublication := ⟨pu,transcriptAnswersX (nativeReader62 (nativeHistory68 s0 store x u) k.val)⟩
  let gV : GamePublication := ⟨pv,transcriptAnswersX (nativeReader62 (nativeHistory68 s0 store x v) k.val)⟩
  have root1 : pu.roots.1 = pv.roots.1 := by
    have p := payload ⟨0,by omega⟩ (fun r _ => chain r)
    exact p
  have semantic (row : Nat) (rb : row < 27) : semanticPayload10 gU row = semanticPayload10 gV row := by
    have p := payload ⟨1+3*row,by omega⟩ (fun r _ => chain r)
    simpa only [show 1+3*row ≠ 0 by omega,if_false,
      show 1+3*row ≤ 81 ∧ (1+3*row-1)%3=0 by omega,if_true,show (1+3*row-1)/3=row by omega,true_and] using p
  have root2 : pu.roots.2.1 = pv.roots.2.1 := by
    have p := congrArg Prod.snd (semantic 2 (by omega))
    exact AspisRR.ReadScope.bytes_injective p
  have records (row : Nat) (lo : 14 ≤ row) (hi : row ≤ 31) : recordPayload23 pu row = recordPayload23 pv row := by
    by_cases sem : row ≤ 26
    · have p := congrArg Prod.snd (semantic row (by omega))
      by_cases r14 : row = 14
      · subst row; exact p
      by_cases round : row ≤ 24
      · simpa only [semanticPayload10,if_neg (by omega : row ≠ 2),if_neg r14,if_pos (by omega : 15 ≤ row ∧ row ≤ 24),game_payload_record70,gU,gV] using p
      by_cases r25 : row = 25
      · subst row; exact p
      · have r26 : row = 26 := by omega
        subst row; exact p
    by_cases opening : row ≤ 30
    · have p := payload ⟨83+3*(row-27),by omega⟩ (fun r _ => chain r)
      have index : (83+3*(row-27)-83)/3+27=row := by omega
      simpa only [show 83+3*(row-27) ≠ 0 by omega,if_false,
        show ¬(83+3*(row-27) ≤ 81 ∧ (83+3*(row-27)-1)%3=0) by omega,
        show 83 ≤ 83+3*(row-27) ∧ 83+3*(row-27) ≤ 92 ∧ (83+3*(row-27)-83)%3=0 by omega,
        if_true,index,true_and,game_payload_record70] using p
    · have row31 : row = 31 := by omega
      subst row
      exact payload ⟨95,by omega⟩ (fun r _ => chain r)
  let HU := nativeHash68 s0 store x u
  let HV := nativeHash68 s0 store x v
  let sU := withCoins50 s0 (jointCoins62 u)
  let sV := withCoins50 s0 (jointCoins62 v)
  obtain ⟨precheck,targetU,reachedU,⟨qU⟩⟩ := native_published_stage63 sU store HU k.val pu hu
  obtain ⟨_,targetV,reachedV,⟨qV⟩⟩ := native_published_stage63 sV store HV k.val pv hv
  have variant : s0.variant = 2 := of_decide_eq_true (Bool.and_eq_true_iff.mp precheck).1
  have shapeU := records_shape50 pu.records L50 (stage_labels50 HU _ _ pu qU variant) L50_nodup
  have shapeV := records_shape50 pv.records L50 (stage_labels50 HV _ _ pv qV variant) L50_nodup
  refine ⟨root1,root2,?_,records⟩
  rw [shapeU,shapeV]
  apply List.map_congr_left
  intro row member
  have bounds : 14 ≤ row ∧ row ≤ 31 := by
    simp only [L50,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_ofFn,or_assoc] at member
    rcases member with h | ⟨i,h⟩ | h | h | h | h | h | h | h <;> omega
  exact congrArg (PublishedRecord8.mk row) (records row bounds.1 bounds.2)

#print axioms game_payload_record70
#print axioms native_publishing_record_fields70
end PTOP.AspisPrivacyCertificate62
