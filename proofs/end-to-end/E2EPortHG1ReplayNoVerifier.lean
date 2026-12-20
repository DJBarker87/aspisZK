import E2EPortHG1ReplayOutcome

namespace AspisE2E.PortH.G1

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine.Pool AspisRefine.Pool.Combined30 AspisRefine.Pool.Logged28
open AspisRefine.State.Log5

set_option autoImplicit false
noncomputable section

variable {R α β : Type}

/-- A returning execution cannot introduce a verifier record that was
absent from its input. We use this with an empty initial log. -/
def NoNewVerifier (m : Trace R α) : Prop :=
  ∀ initial z out, m initial = .ok (z, out) →
    ∀ c, .verifier c ∈ out → .verifier c ∈ initial

private theorem no_bind {m : Trace R α} {f : α → Trace R β}
    (head : NoNewVerifier m) (tail : ∀ x, NoNewVerifier (f x)) :
    NoNewVerifier (m >>= f) := by
  intro initial z out h c hc
  dsimp only [StateT.instMonad, Bind.bind] at h
  obtain ⟨⟨x, l⟩, hm, ht⟩ := bind_ok_inv _ _ _ h
  exact head _ _ _ hm c (tail x l z out ht c hc)

private theorem no_plain {m : Result α} : NoNewVerifier (R := R) (plain m) := by
  intro initial z out h
  unfold plain at h
  obtain ⟨_, _, he⟩ := bind_ok_inv _ _ _ h
  cases Result.ok_injective he
  exact fun _ hc => hc

private theorem no_write {account : solana_account_info.AccountInfo} {i j : Usize} {bytes : Slice U8} :
    NoNewVerifier (R := R) (write account i j bytes) := by
  intro initial z out h
  unfold write emit at h
  obtain ⟨_, _, he⟩ := bind_ok_inv _ _ _ h
  cases Result.ok_injective he
  intro c hc
  exact (List.mem_append.mp hc).resolve_right (by simp)

private theorem no_collect {S : Type} {m : Result (α × (S × List (CallRecord R)))} :
    NoNewVerifier (collect m Entry.pool) := by
  rintro initial ⟨x, s⟩ out h c hc
  obtain ⟨calls, _, he⟩ := collect_inv _ _ _ _ _ _ h
  rw [he] at hc
  exact (List.mem_append.mp hc).resolve_right (by simp)

private theorem no_root (page : solana_account_info.AccountInfo)
    (w : pair_forest.RootPageWriteV1) : NoNewVerifier (R := R) (rootWrites page w) := by
  unfold rootWrites
  cases w
  all_goals
    repeat' first
      | (apply no_bind; case' tail => intro x)
      | apply no_plain
      | apply no_write
      | split

local macro "no_vr_writes" : tactic => `(tactic|
  repeat' first
    | (apply no_bind; case' tail => intro x; try casesm* _ × _)
    | apply no_plain
    | apply no_write
    | exact no_root _ _
    | (fail_if_no_progress dsimp only)
    | split)

private theorem no_init_writes (accounts : Slice solana_account_info.AccountInfo)
    (created : pair_forest.InitializeCreatedV1) (master : Array U8 384#usize)
    (lanes : Slice (Array U8 768#usize)) :
    NoNewVerifier (R := R) (initializeWrites accounts created master lanes) := by
  unfold initializeWrites
  no_vr_writes

private theorem no_checkpoint_writes (checkpoint master : solana_account_info.AccountInfo)
    (len : Usize) (image : Array U8 192#usize) (next : Array U8 384#usize) :
    NoNewVerifier (R := R) (checkpointWrites checkpoint master len image next) := by
  unfold checkpointWrites
  no_vr_writes

private theorem no_deposit_writes (accounts : Slice solana_account_info.AccountInfo)
    (index : Usize) (created : Option Usize) (mode : pair_forest.PairForestDepositPageModeV1)
    (inputs : pair_forest.DepositInputsV1) :
    NoNewVerifier (R := R) (depositWrites accounts index created mode inputs) := by
  unfold depositWrites
  no_vr_writes

variable (inst : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (r : R)

private theorem no_native_init (init : state.PoolInitializationV1) :
    NoNewVerifier (nativeInitializeTrace inst pool accounts init rent r) := by
  unfold nativeInitializeTrace create_native_initialize_accounts_v1Trace
  repeat' first
    | apply no_plain
    | apply no_collect
    | exact no_init_writes _ _ _ _
    | (apply no_bind; case' tail => intro x; try casesm* _ × _)
    | (fail_if_no_progress dsimp only)
    | split

theorem initialize_no_verifier :
    NoNewVerifier (initializeTrace inst pool accounts data rent r) := by
  unfold initializeTrace create_initialize_accounts_v1Trace
  repeat' first
    | apply no_plain
    | apply no_collect
    | exact no_init_writes _ _ _ _
    | exact no_native_init _ _ _ _ _ _
    | (apply no_bind; case' tail => intro x; try casesm* _ × _)
    | (fail_if_no_progress dsimp only)
    | split

theorem checkpoint_no_verifier :
    NoNewVerifier (checkpointTrace inst pool accounts data rent r) := by
  unfold checkpointTrace create_checkpoint_account_if_needed_v1Trace
  repeat' first
    | apply no_plain
    | apply no_collect
    | exact no_checkpoint_writes _ _ _ _ _
    | (apply no_bind; case' tail => intro x; try casesm* _ × _)
    | (fail_if_no_progress dsimp only)
    | split

theorem deposit_no_verifier :
    NoNewVerifier (depositTrace inst pool accounts data rent r) := by
  unfold depositTrace prepare_deposit_writable_page_v1Trace settle_deposit_transfer_v1Trace
  repeat' first
    | apply no_plain
    | apply no_collect
    | exact no_deposit_writes _ _ _ _ _
    | (apply no_bind; case' tail => intro x; try casesm* _ × _)
    | (fail_if_no_progress dsimp only)
    | split

#print axioms initialize_no_verifier
#print axioms checkpoint_no_verifier
#print axioms deposit_no_verifier
end
end AspisE2E.PortH.G1
