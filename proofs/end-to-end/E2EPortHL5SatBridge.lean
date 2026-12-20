import E2EPortHL5SatNative

/-! Transfer from the funded creation helper to the full successful native
initialize trace under the selected plan, including its write suffix. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section


namespace AspisE2E.PortH.L5.Sat.Nine.Input

open Aeneas Aeneas.Std AspisX2
open AspisRefine.Pool AspisRefine.Payment AspisRefine.Payment.Codecs
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7
open AspisSequenceInvariants.NativeBounds32
open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Write6
open AspisRefine.Pool.VaultConfig.Handlers12 AspisRefine.Pool.VaultConfig.Prefix8
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.BorrowFix6Corrected
open AspisRefine.State.Log5 AspisRefine.State.Runtime6 AspisRefine.State.Fold8
open AspisRefine.State.MarkerFold33 AspisRefine.State.RawMarker8
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix43 AspisRefine.BorrowFix44
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash3.Cert AspisRefine.PoolHash4
open AspisE2E.MerkleForest AspisE2E.ForestBase AspisE2E.PoolDispatch32 AspisE2E.CheckpointRoots AspisE2E.LeafTreeCore
attribute [local instance] Classical.propDecidable
local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Adapter
open AspisE2E.LeafProvenance AspisE2E.LeafTreeCore AspisE2E.PortH.G3 AspisE2E.PortH.M1

private theorem wrapping_add_1_k (k : Nat) (hk : k < 8) :
    Std.Usize.wrapping_add 1#usize (Usize.ofNatCore k (by scalar_tac)) =
      Usize.ofNatCore (1 + k) (by scalar_tac) := by
  apply UScalar.eq_of_val_eq
  have hSz : 20 < UScalar.size .Usize := by simpa [Usize.size] using (20#usize).hSize
  have h1 : (1#usize).val = 1 := rfl
  rw [Usize.wrapping_add_val_eq, h1]
  have hkV : (Usize.ofNatCore k (by scalar_tac)).val = k := rfl
  have h1kV : (Usize.ofNatCore (1 + k) (by scalar_tac)).val = 1 + k := rfl
  rw [hkV, h1kV, Nat.mod_eq_of_lt (by omega)]


open AspisE2E.F16Audit
variable {n : Nine} (x : Input n)

theorem create_run :
    create_native_initialize_accounts_v1Trace solana n.pool x.accounts x.plan x.rent () [] =
      .ok ((.Ok n.created, ()), n.batch.entries n.jobs) := by
  unfold create_native_initialize_accounts_v1Trace collect
  rw [x.accounts_run, bind_ok]
  rfl

def OnlyWrites (wr : List (Entry RS)) : Prop :=
  ∀ e ∈ wr, ∃ a st sp sl res, e = .WRITE a st sp sl res

theorem write_suffix {ac : Infos} {cr : pair_forest.InitializeCreatedV1}
    {im : Array U8 384#usize} {imgs : Slice (Array U8 768#usize)} {pre log : List (Entry RS)}
    (h : initializeWrites ac cr im imgs pre = .ok (.Ok (), log)) :
    ∃ wr, log = pre ++ wr ∧ OnlyWrites wr := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, hLog⟩ :=
    initializeWrites_exact_entries ac cr im imgs pre log h
  refine ⟨_, hLog, ?_⟩
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, _, _, _, rfl⟩

theorem writes_rows (sys pool : PK) (s : SignedInvocationPostState) (st : PhysicalAccountState)
    {wr : List (Entry RS)} (h : OnlyWrites wr) :
    LogRows pool sys idInvokePost s idInvokePost concreteWritePost st wr := by
  induction wr generalizing st with
  | nil => exact ⟨trivial, trivial, trivial, trivial, trivial, by simp, by simp⟩
  | cons e rest ih =>
    obtain ⟨a, b, c, d, r, rfl⟩ := h e (List.mem_cons_self ..)
    refine cat_rows (a := [.WRITE a b c d r]) (z := rest) ?_
      (ih _ (fun e he => h _ (List.mem_cons_of_mem _ he)))
    refine ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩,
      ?_, by simp⟩
    intro e he; obtain rfl := List.mem_singleton.mp he; trivial

variable {data : Slice U8} {log : List (Entry RS)}

theorem split_run
    (hnative : pair_forest.is_native_initialize_instruction_v1 data = .ok true)
    (hplan : pair_forest.plan_native_initialize_accounts_v1 n.pool x.accounts x.rent = .ok (.Ok x.plan))
    (hSrc : initializeTrace solana n.pool x.accounts data x.rent () [] = .ok ((.Ok (), ()), log)) :
    ∃ wr, log = n.batch.entries n.jobs ++ wr ∧ OnlyWrites wr := by
  unfold initializeTrace at hSrc
  obtain ⟨b, hb, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
  cases b with
  | false => rw [hnative] at hb; cases Result.ok_injective hb
  | true =>
    simp only [↓reduceIte] at hSrc
    obtain ⟨rDec, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    obtain ⟨cfDec, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
    cases cfDec with
    | Break _ =>
      dsimp only at hSrc
      obtain ⟨rFR, hFR, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      have hOk := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1
      rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
    | Continue val =>
      dsimp only at hSrc
      unfold nativeInitializeTrace at hSrc
      obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      obtain ⟨cf0, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      cases cf0 with
      | Break _ => dsimp only at hSrc; obtain ⟨_, hFR, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc; have hOk := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
      | Continue _ =>
      dsimp only at hSrc
      obtain ⟨rU, hrU, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      obtain ⟨cfU, hcfU, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      cases cfU with
      | Break _ => dsimp only at hSrc; obtain ⟨_, hFR, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc; have hOk := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
      | Continue _ =>
      dsimp only at hSrc
      obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      obtain ⟨_, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      obtain ⟨cf2, _, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      cases cf2 with
      | Break _ => dsimp only at hSrc; obtain ⟨_, hFR, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc; have hOk := (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1; rw [hOk] at hFR; exact False.elim (from_residual_not_ok _ _ _ hFR)
      | Continue _ =>
      dsimp only at hSrc
      obtain ⟨rPl, hrPl, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      cases rPl with | Err _ => dsimp only at hSrc; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1 | Ok plan =>
      dsimp only at hSrc
      have hpl := core.result.Result.Ok.inj (Result.ok_injective (hrPl.symm.trans hplan))
      subst plan
      obtain ⟨rM, hrM, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      cases rM with | Err _ => dsimp only at hSrc; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1 | Ok masterImg =>
      dsimp only at hSrc
      obtain ⟨rI, hrI, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      cases rI with | Err _ => dsimp only at hSrc; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1 | Ok images =>
      dsimp only at hSrc
      obtain ⟨⟨rCr, rt1⟩, lCpi, hCr, hSrc⟩ := trace_bind_inv _ _ _ _ hSrc
      cases rCr with | Err _ => dsimp only at hSrc; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1 | Ok created =>
      dsimp only at hSrc
      have he := Result.ok_injective (hCr.symm.trans x.create_run)
      obtain ⟨h1, h2⟩ := Prod.mk.inj he
      obtain ⟨h3, _⟩ := Prod.mk.inj h1
      have h4 := core.result.Result.Ok.inj h3
      subst created lCpi
      obtain ⟨rZ, hZero, hSrc⟩ := trace_lift_inv _ _ _ _ hSrc
      cases rZ with | Err _ => dsimp only at hSrc; cases (Prod.mk.inj (trace_pure_ok_inv _ _ _ _ hSrc).1).1 | Ok _ =>
      dsimp only at hSrc
      obtain ⟨rW, lW, hW, hSrc⟩ := trace_bind_inv _ _ _ _ hSrc
      have hEnd := trace_pure_ok_inv _ _ _ _ hSrc
      have hRWOk : rW = .Ok () := (Prod.mk.inj hEnd.1).1
      have hLWEq : lW = log := hEnd.2
      subst hRWOk; subst lW
      exact write_suffix hW

theorem realized
    (hnative : pair_forest.is_native_initialize_instruction_v1 data = .ok true)
    (hplan : pair_forest.plan_native_initialize_accounts_v1 n.pool x.accounts x.rent = .ok (.Ok x.plan))
    (hSrc : initializeTrace solana n.pool x.accounts data x.rent () [] = .ok ((.Ok (), ()), log)) :
    LogRows n.pool n.sys idInvokePost n.batch.signed idInvokePost concreteWritePost x.root.pre log ∧
    InitializeCreatedCopyFaithful n.pool idInvokePost n.batch.signed idInvokePost concreteWritePost
      x.accounts data x.rent () () log x.root.pre := by
  obtain ⟨wr, hsplit, hw⟩ := x.split_run hnative hplan hSrc
  constructor
  · rw [hsplit]
    exact cat_rows (x.checks.rows x.ready) (writes_rows _ _ _ _ hw)
  intro _ cp tail he hc ht
  let p : Entry RS → Bool := fun e => match e with | .pool _ => true | _ => false
  have ha : cp.filter p = cp := List.filter_eq_self.mpr (by
    intro e hm; obtain ⟨_, rfl⟩ := hc _ hm; rfl)
  have hb : tail.filter p = [] := List.filter_eq_nil_iff.mpr (by
    intro e hm; obtain ⟨_, _, _, _, _, rfl⟩ := ht _ hm; simp [p])
  have hz : wr.filter p = [] := List.filter_eq_nil_iff.mpr (by
    intro e hm; obtain ⟨_, _, _, _, _, rfl⟩ := hw _ hm; simp [p])
  have hd : (n.batch.entries n.jobs).filter p = n.batch.entries n.jobs :=
    List.filter_eq_self.mpr (by
      intro e hm; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm; rfl)
  have hcp := congrArg (List.filter p) (he.symm.trans hsplit)
  rw [List.filter_append, List.filter_append, ha, hb, hz, hd, List.append_nil, List.append_nil] at hcp
  subst cp
  have paid := x.ready.paid
  constructor
  · intro a hi
    have he := x.masterInput.entry
    unfold pair_forest.FOREST_MASTER_ACCOUNT_INDEX at he
    have hk : a = x.ma := Result.ok_injective (hi.symm.trans he)
    have hp := paid.fresh n.first (List.mem_cons_self ..)
    change (n.batch.run x.root.pre n.jobs a.key).copied_owner = _ ∧
      (n.batch.run x.root.pre n.jobs a.key).copied_data.deref.val.length = _
    rw [hk, x.masterInput.key, hp, Fixture.fresh_bytes, List.length_replicate]
    exact ⟨rfl, rfl⟩
  · intro i a hi
    have he := (x.laneInput i).entry
    unfold laneIndex pair_forest.FOREST_FIRST_LANE_ACCOUNT_INDEX laneId at he
    rw [wrapping_add_1_k i.val i.isLt] at he
    have hk : a = x.la i := Result.ok_injective (hi.symm.trans he)
    have hp := paid.fresh (n.atLane i) (n.atLane_mem i)
    change (n.batch.run x.root.pre n.jobs a.key).copied_owner = _ ∧
      (n.batch.run x.root.pre n.jobs a.key).copied_data.deref.val.length = _
    rw [hk, (x.laneInput i).key, hp, Fixture.fresh_bytes, List.length_replicate]
    exact ⟨rfl, rfl⟩

#print axioms create_run
#print axioms realized
end AspisE2E.PortH.L5.Sat.Nine.Input
