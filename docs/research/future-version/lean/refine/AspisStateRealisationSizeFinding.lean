import AspisStateMarkerPost
import AspisTransactionRealisation21

/-! Status: target not yet established. A source-linked interface countermodel,
not a claim that the validator or the Rust resizes a marker. Round 21 leaves
atom/invoke open and SourceCall21 does not identify the physical child events. -/
noncomputable section
namespace AspisRefine.State
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment

/-- A SINGLE selected root suffices: no other handler, dispatcher or later
transaction instruction is involved. The open semantics admit arbitrary
physical endpoints alongside the exact successful emitted source call. -/
theorem successful_source_arbitrary_endpoints
    (r : PaymentRun19) (success : HandlerSuccess19 r)
    (before after : PhysicalAccountState) :
    ∃ t : Transaction21,
      TransactionRealisation21 (fun _ _ => True)
        (fun _ _ _ _ _ _ _ => True) (fun _ _ _ _ => True) r t ∧
      t.committed = true ∧ t.instructions.length = 1 ∧
      t.entry = before ∧ t.after = after := by
  let ix : solana_instruction.Instruction :=
    { program_id := r.program, accounts := ⟨Slice.from [] (by simp)⟩, data := ⟨r.data⟩ }
  let e : Execution21 := .call ix r.accounts [] before after true (.atom before after)
  let t : Transaction21 := ⟨[e],before,before,after,before,true⟩
  refine ⟨t,?_,rfl,rfl,rfl,rfl⟩
  refine ⟨True.intro,by intro _; trivial,?_,?_,?_,e,by simp [t],?_⟩
  · exact .cons e [] before after rfl (.nil after)
  · intro e' he'
    have he : e' = e := by simpa [t] using he'
    subst e'
    exact ⟨True.intro,True.intro,rfl,rfl⟩
  · constructor
    · intro _ e' he'
      have he : e' = e := by simpa [t] using he'
      subst e'
      rfl
    · intro _; rfl
  · exact ⟨rfl,rfl,rfl,.Ok (),success,rfl⟩

/-- Uniform physical state of a chosen small byte length. This is a model
witness, never an SDK or validator semantics definition. -/
def sizedState (program : solana_pubkey.Pubkey) (n : Nat)
    (bound : n ≤ Usize.max) : PhysicalAccountState :=
  fun _ =>
    { copied_owner := program
      copied_lamports := (0#u64)
      copied_data := ⟨Slice.from (List.replicate n (0#u8)) (by simpa using bound)⟩ }

/-- The actual terminal source reaches its request-derived encoded marker
write, while the present realisation interface also admits a 209-byte physical
post-state. MARKER-SIZE cannot be transported through this interface alone.
The only assertion premise is the reused successful emitted terminal call. -/
theorem terminal_source_size_countermodel
    (r : PaymentRun19) (success : HandlerSuccess19 r) :
    ∃ (t : Transaction21) (inputs : pair_forest.TerminalInputsV1)
      (layout : pair_forest.PairForestSpendLayoutV1)
      (payload : aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
      (image : Array U8 208#usize) (account : solana_account_info.AccountInfo),
      TransactionRealisation21 (fun _ _ => True)
        (fun _ _ _ _ _ _ _ => True) (fun _ _ _ _ => True) r t ∧
      t.committed = true ∧ t.instructions.length = 1 ∧
      pair_forest.load_terminal_inputs_v1 r.program r.accounts r.data = .ok (.Ok inputs) ∧
      inputs.request.public.nullifier = .ok payload.nullifier ∧
      aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker payload =
        .ok (.Ok image) ∧
      Slice.index_usize r.accounts layout.marker_index = .ok account ∧
      account_write.write_account_data_v1 account 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice image) = .ok (.Ok ()) ∧
      (t.entry account.key).copied_owner = r.program ∧
      (t.entry account.key).copied_data.deref.val.length = 208 ∧
      (t.after account.key).copied_owner = r.program ∧
      (t.after account.key).copied_data.deref.val.length = 209 := by
  obtain ⟨inputs,layout,payload,image,account,hl,hn,he,ha,hw⟩ :=
    terminal_marker_image r.program r.accounts r.data r.slot r.rent r.before r.after success
  obtain ⟨t,hr,hc,hs,hb,ht⟩ := successful_source_arbitrary_endpoints r success
    (sizedState r.program 208 (by rcases Usize.bounds_eq with h|h <;> rw [h] <;> norm_num [U32.max,U64.max,U32.numBits,U64.numBits])) (sizedState r.program 209 (by rcases Usize.bounds_eq with h|h <;> rw [h] <;> norm_num [U32.max,U64.max,U32.numBits,U64.numBits]))
  refine ⟨t,inputs,layout,payload,image,account,hr,hc,hs,hl,hn,he,ha,hw,?_,?_,?_,?_⟩
  all_goals simp only [hb,ht,sizedState,alloc.vec.Vec.deref,alloc.vec.Vec.val,
    Slice.from_val,List.length_replicate]

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @successful_source_arbitrary_endpoints
#check @terminal_source_size_countermodel
#print axioms successful_source_arbitrary_endpoints
#print axioms terminal_source_size_countermodel
end AspisRefine.State
end
