import AspisPrivacyCertificate63_69lp
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeMemo29P PTOP.ComposeCollision30P
open PTOP.ComposeFactor38P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56gP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33 sim62
/-- Pure recognition of original bounded rho labels. -/
def RhoLabel69 : Site33 → Prop
  | .opening row _ => row = 32
  | _ => False

theorem rho_site_label69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    (p : RhoPoint36s H s store) : RhoLabel69 (rhoPointSite36s p).2 := by
  rfl

/-- Every actual rho-labelled native read has its exact original
rho point. All family and domain attachments are supplied internally. -/
theorem native_rho_point69 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (tape : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true)
    (precheck_added : publicPrecheck21 s = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s).encodeC2 r hs j).length = 128)
    (e : (Occurrence33 × Bytes) × State)
    (read_added : e ∈ (eval (nativeLabelHash36s (sourceHash35 s store cut tape sigma)) (guarded33 s store)).1)
    (row_added : RhoLabel69 (callSite36s e.1.1).2) :
    ∃ p : RhoPoint36s (sourceHash35 s store cut tape sigma) s store,
      rhoPointSite36s p = callSite36s e.1.1 ∧ rhoPointAddress36s p = e.1.2 := by
  let H := sourceHash35 s store cut tape sigma
  obtain ⟨_,target,reached_added,attempt_added⟩ := labelled_guarded_read_attempt36s H s store e read_added
  rw [labelled_attempt_reads36s,List.mem_append] at attempt_added
  rcases attempt_added with prelude_added | after_added
  · obtain ⟨p,ps,_⟩ := labelled_prelude_point36s H s store _ target reached_added e prelude_added
    rw [← ps] at row_added
    cases p <;> exact False.elim row_added
  · rcases labelled_after_block36s H s _ target e after_added with prefix_added | arith_added | opening_added
    · obtain ⟨p,ps,pa⟩ := labelled_after_prefix_point36s s store cut tape sigma
        guard_added precheck_added c2width_added _ target reached_added e after_added prefix_added
      rw [← ps] at row_added
      cases p with
      | forest p =>
          simp only [prefixPointSite36s,openingSlotSite36s,forestPointSite36s,treeSite33] at row_added
          split_ifs at row_added <;> exact False.elim row_added
      | start p => exact False.elim row_added
      | row p i ib phase => exact False.elim row_added
    · obtain ⟨p,ps,_⟩ := labelled_after_arith_point36s s store cut tape sigma
        _ target reached_added e after_added arith_added
      rw [← ps] at row_added
      exact False.elim row_added
    · obtain ⟨p,ps,pa⟩ := labelled_after_opening_point36s s store cut tape sigma
        guard_added precheck_added _ target reached_added e after_added opening_added
      rw [← ps] at row_added
      cases p with
      | tree p =>
          simp only [prefixPointSite36s,openingSlotSite36s,forestPointSite36s,treeSite33] at row_added
          split_ifs at row_added <;> exact False.elim row_added
      | start p => exact False.elim row_added
      | salt p => cases p <;> exact False.elim row_added
      | tail p =>
        cases p with
        | row p =>
          change 27+p.row = 32 at row_added
          have bound_added := p.bound
          have cap_added := p.rail.capBound
          omega
        | rho p => exact ⟨p,ps,pa⟩
        | query p => cases p <;> exact False.elim row_added
/-- WINDOW comparison for ACTUAL matched native opening row consumers.
Original point extraction, producer values and eligibility, and source
labels are discharged internally. ADDED actual reads and their matched
label/family tests are local history facts; output exposure remains
separate, so no hidden-use or stability claim is made here. -/
theorem native_rho_read_window_pair69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (left_good_added : Good65 s0 store publish0 Dc67 x u)
    (right_good_added : Good65 s0 store publish0 Dc67 x v)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j)
    (a b : (Occurrence33 × Bytes) × State)
    (left_read_added : a ∈ nativeHistory68 s0 store x u)
    (right_read_added : b ∈ nativeHistory68 s0 store x v)
    (label_added : a.1.1 = b.1.1)
    (row_added : RhoLabel69 (callSite36s a.1.1).2)
    (i : Fin 28427056)
    (producer_added : SourceProducerValue65 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) (u (.inl i)) i) :
    (u (.inl i) ∈ PTOP.AspisPrivacyCertificate56aP.windows56 s0.publicInput.pubBytes.length a.1.2) ↔
    (v (.inl i) ∈ PTOP.AspisPrivacyCertificate56aP.windows56 s0.publicInput.pubBytes.length b.1.2) := by
  obtain ⟨p,left_site_added,left_address_added⟩ := native_rho_point69
    (withCoins50 s0 (jointCoins62 u)) store (cut38 store) (fun t => u (.inl t))
    (fun _ => x (anchor57 s0 store)) guard_added precheck_added c2width_added a left_read_added row_added
  have right_row_added : RhoLabel69 (callSite36s b.1.1).2 := by rw [← label_added]; exact row_added
  obtain ⟨q,right_site_added,right_address_added⟩ := native_rho_point69
    (withCoins50 s0 (jointCoins62 v)) store (cut38 store) (fun t => v (.inl t))
    (fun _ => x (anchor57 s0 store)) guard_added precheck_added c2width_added b right_read_added right_row_added
  have consumer_added : rhoPointSite36s p = rhoPointSite36s q :=
    left_site_added.trans ((congrArg callSite36s label_added).trans right_site_added.symm)
  have pair_added := native_rho_window_pair69 s0 store publish0 x u v guard_added precheck_added c2width_added
    left_good_added right_good_added class_added overlap_added p q consumer_added i producer_added
  rw [left_address_added,right_address_added] at pair_added
  exact pair_added
#print axioms native_rho_read_window_pair69
#print axioms rho_site_label69
#print axioms native_rho_point69
end PTOP.AspisPrivacyCertificate62
