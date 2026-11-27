import AspisPrivacyCertificate63_70dl

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35 guarded33

attribute [local irreducible] PTOP.ComposeFactor33P.material33
/-- Any marked block slot is a member of its original block. -/
theorem marked_slot_member70 (k : Nat) (b : Block33) (rs : List (Bytes × State))
    (n : Nat) (a : Bytes × State) (slot_added : rs[n]? = some a) :
    (((k,b,n),a.1),a.2) ∈ markReads36s k b 0 rs := by
  have bound_added := (List.getElem?_eq_some_iff.mp slot_added).1
  have value_added := (List.getElem?_eq_some_iff.mp slot_added).2
  have indexed_added := mark_reads_get36s k b 0 rs n bound_added
  simp only [Nat.zero_add,value_added] at indexed_added
  exact List.mem_of_getElem? indexed_added

/-- The original prelude context as a small explicit record. -/
theorem prelude_context_record70 (H : Hash) (x : AspisRR.Public) (variant : Fin 256) (sec : Secrets) :
    PTOP.ComposeObligations26P.preludeContext26 H ⟨x,variant⟩ sec =
      ⟨H x.pubBytes,H (ExtraFrame.precommit x.pubBytes variant (H x.pubBytes) sec.nonce).address,sec.nonce⟩ := by
  rfl

/-- Successful original entropy and reservation lift any local material
read to the labelled prelude. This isolates only the small control match. -/
theorem prelude_material_member70 (H : Hash) (k : Nat) (d : AttemptData) (x : AspisRR.Public)
    (ready : Ready) (q : PreludeSource35 H d x ready)
    (a : (Occurrence33 × Bytes) × State)
    (member_added : a ∈ (eval (nativeLabelHash36s H) (material33 k d.encoder d.witness
      (PTOP.ComposeObligations26P.preludeContext26 H ⟨x,d.variant⟩ q.sec) q.sec q.nextStore)).1) :
    a ∈ (eval (nativeLabelHash36s H)
      (prelude33 k ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).1 := by
  rw [prelude_context_record70] at member_added
  rw [labelled_prelude_reads36s,q.secrets]
  dsimp only
  have reservation_added : reserve (H x.pubBytes) q.sec.nonce d.store = some q.nextStore := q.reservation
  rw [reservation_added]
  exact List.mem_append_right _ member_added

/-- Every opened original C1/C2 salt comes from the exact odd prelude
label and its salt-shaped address. The source Ready, original PreludeSource35
and its salt functions are retained together. -/
theorem prelude_salt_member70 (H : Hash) (k : Nat) (d : AttemptData) (x : AspisRR.Public)
    (guard_added : sourcePublicCheck x = true) (ready : Ready)
    (q : PreludeSource35 H d x ready) (second : Bool) (i : Nat) (bound_added : i < 2^18) :
    ∃ b : Bytes,
      (((k,saltsBlock36s second,2*i+1),b),if second then ready.c2Salt i else ready.c1Salt i) ∈
        (eval (nativeLabelHash36s H)
          (prelude33 k ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).1 ∧
      Shape35 x.pubBytes.length .salt b := by
  let ctx := PTOP.ComposeObligations26P.preludeContext26 H ⟨x,d.variant⟩ q.sec
  let frame := saltFrame H ctx q.sec.saltSeed (treeTag36s (saltsTree36s second)) i
  have slot_added := material_salt_slot70 H (eraseEncoder d.encoder) d.witness ctx q.sec q.nextStore
    q.raw q.accepted second i bound_added
  have marked_added := marked_slot_member70 k (saltsBlock36s second) _ (2*i+1) _ slot_added
  have material_added : (((k,saltsBlock36s second,2*i+1),frame.address),answer H frame) ∈
      (eval (nativeLabelHash36s H) (material33 k d.encoder d.witness ctx q.sec q.nextStore)).1 := by
    rw [labelled_material_reads36s]
    have filtered_added := material_filter36s H k d.encoder d.witness ctx q.sec (saltsBlock36s second)
    rw [← filtered_added] at marked_added
    exact (List.mem_filter.mp marked_added).1
  have prelude_added : (((k,saltsBlock36s second,2*i+1),frame.address),answer H frame) ∈
      (eval (nativeLabelHash36s H)
        (prelude33 k ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).1 := by
    exact prelude_material_member70 H k d x ready q _ material_added
  have value_added : (if second then ready.c2Salt i else ready.c1Salt i) = answer H frame := by
    have salts_added := retained_salts35 H d x ready q i bound_added
    cases second
    · exact salts_added.1
    · exact salts_added.2
  refine ⟨frame.address,?_,?_⟩
  · rw [value_added]
    exact prelude_added
  · exact extra_shape35 x guard_added
      (.salt (answer H (bindingFrame ctx)) ctx.nonce (treeTag36s (saltsTree36s second)) i q.sec.saltSeed) trivial

#print axioms prelude_context_record70
#print axioms prelude_material_member70
#print axioms marked_slot_member70
#print axioms prelude_salt_member70
end PTOP.AspisPrivacyCertificate62
