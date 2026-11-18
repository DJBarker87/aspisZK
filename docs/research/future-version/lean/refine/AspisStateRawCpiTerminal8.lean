import AspisStateRawCpiShapes8
import AspisVaultPoolSource16
noncomputable section
namespace AspisRefine.State.RawCpi8
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31 AspisRefine.State.Log5
open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.State.Fold9 AspisRefine.State.MarkerFold33
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

def GoodScope8 {R : Type} (key : solana_pubkey.Pubkey) (log : List (Entry R)) : Prop :=
  ∀ e ∈ log, match e with
    | .pool c => SafeIx8 key (instruction c)
    | .WRITE _ _ _ _ _ => True
    | .verifier (.invoke_for_return_data _ _ ix _ _) => ∀ k, ¬ instructionWritable ix k

theorem scope_of_good8 {R : Type} (key : solana_pubkey.Pubkey) (log : List (Entry R))
    (good : GoodEntries8 key log) : GoodScope8 key log := by
  intro e mem
  have h := good e mem
  cases e with
  | pool _ => exact h
  | WRITE _ _ _ _ _ => trivial
  | verifier c => exact False.elim h

theorem scope_append8 {R : Type} (key : solana_pubkey.Pubkey) (a b : List (Entry R)) :
    GoodScope8 key (a ++ b) ↔ GoodScope8 key a ∧ GoodScope8 key b := by
  simp only [GoodScope8,List.mem_append,or_imp,forall_and]

theorem scope_pool8 {R : Type} (key : solana_pubkey.Pubkey) (r : R) (calls : List (CallRecord R))
    (h : GoodLog8 key (r,calls)) : GoodScope8 key (calls.map Entry.pool) :=
  scope_of_good8 key _ (good_pool8 key r calls h)
theorem scope_root8 {R : Type} (key : solana_pubkey.Pubkey) (a : solana_account_info.AccountInfo)
    (pw : pair_forest.RootPageWriteV1) (initial out : List (Entry R))
    (h : rootWrites a pw initial = .ok (.Ok (),out))
    (good : GoodScope8 key initial) : GoodScope8 key out := by
  cases pw <;> unfold rootWrites write emit at h
  all_goals
    trace_steps h
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    try casesm* Unit
    subst_vars
    try simp only [List.append_assoc]
    first | exact good | exact (scope_append8 key _ _).mpr ⟨good,by simp [GoodScope8]⟩

theorem terminal_scope8
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (entry : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun k => (entry k).copied_data.deref))
    (key : solana_pubkey.Pubkey)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (r a : processor.SolanaPoolCpiRuntimeV1) (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (h : run solana program accounts data slot rent r [] = .ok ((.Ok (),a),out)) :
    Fold8.ExistingMarker8 program entry key → GoodScope8 key out := by
  intro old
  unfold run at h
  trace_steps h
  all_goals
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    obtain ⟨inputs,layout,ready,plan,created,r1,verified,host1,master,image,l1,l2,l3,hp,hv,hs,hw⟩ :=
      terminal_stages solana program accounts data slot rent r _ _ _ (by assumption)
    unfold prepareTrace at hp
    obtain ⟨pre,prepare,preEq⟩ := collect_inv _ Entry.pool [] l1 _ r1 hp
    have pg : GoodScope8 key l1 := by
      rw [preEq]
      simp only [List.nil_append]
      exact scope_pool8 key _ pre (safe_pair_forest_prepare_terminal_marker_v1 key solana _ _ _ _ _ _ _ prepare (by simp [GoodLog8]))
    obtain ⟨master0,ma,payer,system,planned,hm,hma,hpayer,hsystem,hplan,hmake⟩ :=
      prepare_terminal_creation_exact (logged solana) program accounts inputs rent (r,[]) (r1,pre)
        layout ready plan created prepare
    obtain ⟨ix,infos,p,d,call,verEq,readonly⟩ := verifyTrace_readonly metas _ _ _ _ _ _ _ _ _ _ hv
    have vg : GoodScope8 key l2 := by
      rw [verEq]
      exact (scope_append8 key _ _).mpr ⟨pg,by simpa [GoodScope8] using readonly⟩
    have sg : GoodScope8 key l3 := by
      cases plan with
      | none =>
        unfold settleTrace at hs
        obtain ⟨post,settled,postEq⟩ := collect_inv _ Entry.pool l2 l3 _ _ hs
        rw [settlement_none] at settled
        have equal := Result.ok_injective settled
        cases equal
        simpa [postEq] using vg
      | some plan =>
        unfold settleTrace at hs
        obtain ⟨post,settled,postEq⟩ := collect_inv _ Entry.pool l2 l3 _ _ hs
        obtain ⟨ai,bytes,va,da,call,log⟩ := settlement_log solana _ _ [] post _ _ _ plan settled
        have safe : SafeIx8 key plan.instruction := Or.inr
          (withdrawal_root_writable_exclusion9 eqRow metas entry borrow program accounts master0 inputs.master
            inputs.request layout.token_start inputs.hints plan hplan key old)
        rw [postEq,log]
        apply (scope_append8 key _ _).mpr
        refine ⟨vg,?_⟩
        intro e mem
        simp only [List.nil_append,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
        subst e
        exact safe
    unfold terminalWrites write emit at hw
    simp only [bind_ok,pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value] at hw
    trace_steps hw
    all_goals
      have he := Result.ok_injective hw
      try casesm* _ × _
      cases he
      try casesm* Unit
      simp_all only [Aeneas.Std.lift,Result.ok.injEq]
      subst_vars
      apply (scope_append8 key _ _).mpr
      refine ⟨?_,by simp [GoodScope8]⟩
      apply scope_root8 key _ _ _ _ (by assumption)
      exact (scope_append8 key _ _).mpr ⟨sg,by simp [GoodScope8]⟩


#print axioms scope_of_good8
#print axioms scope_append8
#print axioms scope_pool8
#print axioms scope_root8
#print axioms terminal_scope8
end AspisRefine.State.RawCpi8
end
