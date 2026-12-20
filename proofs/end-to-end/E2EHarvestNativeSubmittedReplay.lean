import E2EHarvestNativeSubmittedPositions
import E2EHarvestNativeVerifierMagic

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.RuntimeNP

open Aeneas Aeneas.Std AspisX2
open AspisRefine AspisRefine.Payment AspisRefine.Pool AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.NativeSol AspisRefine.Pool.InvocationEnv7 AspisRefine.Pool.InvocationEnv7.PortS
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS
open AspisE2E.PortH AspisE2E.PortH.G1 AspisE2E.PortH.G3 AspisE2E.PortH.G4 AspisE2E.PortH.Night.Sha
open AspisE2E.OracleRow AspisE2E.AsmGlue.Custody AspisE2E.AsmGlue.Custody.PortS
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw

local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
attribute [local instance] Classical.propDecidable

private theorem bind_plain32_inv {R A B : Type} (m : Result A) (k : A → Trace32 R B)
    (log0 log1 : List (Entry32 R)) (v : B)
    (h : StateT.bind (plain32 m) k log0 = .ok (v, log1)) :
    ∃ a, m = .ok a ∧ k a log0 = .ok (v, log1) := by
  change (Aeneas.Std.bind (Aeneas.Std.bind m fun a => .ok (a, log0))
    fun p => k p.1 p.2) = .ok (v, log1) at h
  obtain ⟨⟨a, l⟩, hm, hk⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨a', ha, hp⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hm
  cases Result.ok_injective hp
  exact ⟨a, ha, hk⟩

private theorem plain32_ok_inv {R A : Type} (m : Result A)
    (log0 log1 : List (Entry32 R)) (v : A)
    (h : (plain32 m : Trace32 R A) log0 = .ok (v, log1)) :
    m = .ok v ∧ log1 = log0 := by
  change (Aeneas.Std.bind m fun a => .ok (a, log0)) = .ok (v, log1) at h
  obtain ⟨a, ha, hp⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  have eq := Result.ok_injective hp
  cases (Prod.mk.inj eq).1
  exact ⟨ha, (Prod.mk.inj eq).2.symm⟩

private theorem bind_trace32_inv {R A B : Type} (m : Trace32 R A) (k : A → Trace32 R B)
    (log0 log2 : List (Entry32 R)) (v : B)
    (h : StateT.bind m k log0 = .ok (v, log2)) :
    ∃ a log1, m log0 = .ok (a, log1) ∧ k a log1 = .ok (v, log2) := by
  change (Aeneas.Std.bind (m log0) fun p => k p.1 p.2) = .ok (v, log2) at h
  obtain ⟨⟨a, l⟩, hm, hk⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  exact ⟨a, l, hm, hk⟩

private theorem from_residual_ne_ok_local (e : solana_program_error.ProgramError) (v : Unit) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Unit (core.convert.FromSame solana_program_error.ProgramError)
      (core.result.Result.Err e) ≠
      .ok (core.result.Result.Ok v) := by
  simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    Bind.bind, Aeneas.Std.bind]
  intro h
  obtain ⟨_, _, hres⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  cases Result.ok_injective hres

private theorem from_residual_ne_ok_nested
    (e : solana_program_error.ProgramError)
    (x : core.result.Result Unit solana_program_error.ProgramError) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      (core.result.Result Unit solana_program_error.ProgramError)
      (core.convert.FromSame solana_program_error.ProgramError)
      (core.result.Result.Err e) ≠
      .ok (core.result.Result.Ok x) := by
  simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    Bind.bind, Aeneas.Std.bind]
  intro h
  obtain ⟨_, _, hres⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  cases Result.ok_injective hres

private theorem array_slice_val_4 (a b c d : U8) {s : Slice U8}
    (h : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice U8))
      (Array.make 4#usize [a, b, c, d]) () = .ok s) :
    s.val = [a, b, c, d] := by
  simp only [core.array.Array.index, core.ops.index.IndexSlice] at h
  have eq := Result.ok_injective h
  rw [← eq]
  simp [Array.to_slice, Array.make, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse]

/-- A successful traced dispatcher call with the terminal ASQ8 magic
executes the terminal trace with the exact same log. -/
theorem processTraceAt7S_terminal_of_magic {sp : TerminalSpec}
    (env : InvocationSyscalls7) (pool : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (h : processTraceAt7S sp env pool accounts data [] = .ok (.Ok (), log))
    (hMagic : data.val.take 4 = [65#u8, 83#u8, 81#u8, 56#u8]) :
    ∃ (clock : solana_clock.Clock) (rent : solana_rent.Rent),
      env.clock = .ok (.Ok clock) ∧ env.rent = .ok (.Ok rent) ∧
      terminalTrace32S sp solana pool accounts data clock.slot rent () () [] =
        .ok ((.Ok (), (), ()), log) := by
  unfold processTraceAt7S at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift,
    SeqRight.seqRight] at h
  obtain ⟨_, _, h⟩ := bind_plain32_inv _ _ _ _ _ h
  obtain ⟨_, _, h⟩ := bind_plain32_inv _ _ _ _ _ h
  obtain ⟨_, _, h⟩ := bind_plain32_inv _ _ _ _ _ h
  obtain ⟨r0, _, h⟩ := bind_plain32_inv _ _ _ _ _ h
  obtain ⟨cf, hcf, h⟩ := bind_plain32_inv _ _ _ _ _ h
  cases r0 with
  | Err e =>
    have hcfEq : cf = .Break (.Err e) := Result.ok_injective hcf.symm
    subst cf
    obtain ⟨hBad, _⟩ := plain32_ok_inv _ _ _ _ h
    exact absurd hBad (from_residual_ne_ok_local e ())
  | Ok u0 =>
    have hcfEq : cf = .Continue u0 := Result.ok_injective hcf.symm
    subst cf
    by_cases hLt : Slice.len data < 4#usize
    · simp only [hLt, ↓reduceIte] at h
      obtain ⟨hBad, _⟩ := plain32_ok_inv _ _ _ _ h
      cases Result.ok_injective hBad
    · simp only [hLt, ↓reduceIte] at h
      obtain ⟨r1, log1, hD, h⟩ := bind_trace32_inv _ _ _ _ _ h
      have hDisp : ∃ x, dispatchTraceAt7S (sp := sp) env pool accounts data [] =
          .ok (.Ok (.Ok x), log) := by
        cases r1 with
        | Err e =>
          obtain ⟨hBad, _⟩ := plain32_ok_inv _ _ _ _ h
          cases Result.ok_injective hBad
        | Ok res =>
          cases res with
          | Ok x =>
            obtain ⟨_, hLog⟩ := plain32_ok_inv _ _ _ _ h
            subst hLog
            exact ⟨x, hD⟩
          | Err e =>
            obtain ⟨_, _, h⟩ := bind_plain32_inv _ _ _ _ _ h
            obtain ⟨_, _, h⟩ := bind_plain32_inv _ _ _ _ _ h
            obtain ⟨hBad, _⟩ := plain32_ok_inv _ _ _ _ h
            cases Result.ok_injective hBad
      obtain ⟨_, hD⟩ := hDisp
      clear h
      unfold dispatchTraceAt7S at hD
      dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at hD
      obtain ⟨magic, hMagicSlice, hD⟩ := bind_plain32_inv _ _ _ _ _ hD
      have hMagVal : magic.val = data.val.take 4 := by
        simp only [core.slice.index.Slice.index] at hMagicSlice
        unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at hMagicSlice
        dsimp only at hMagicSlice
        split at hMagicSlice
        · have he := Result.ok_injective hMagicSlice
          rw [← he]
          simp [Slice.val, Slice.from, List.slice, Data.ListN.ListN.from_to_inverse]
        · have hLen : (data.val.take 4).length = 4 := by rw [hMagic]; rfl
          rw [List.length_take] at hLen
          have hDL : data.val.length = data.length := by simp [Slice.val, Slice.length]
          rw [hDL] at hLen
          have h4 : (4#usize).val = 4 := rfl
          simp only [Slice.len] at *
          omega
      have hmag : magic.val = [65#u8, 83#u8, 81#u8, 56#u8] := hMagVal.trans hMagic
      have neq : ∀ t : Slice U8, t.val ≠ [65#u8, 83#u8, 81#u8, 56#u8] →
          core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic t = .ok false := by
        intro t hne
        rw [AspisRefine.PoolHash3.byte_slice_eq3]
        congr 1
        apply decide_eq_false
        intro hEq
        exact hne ((congrArg Slice.val hEq).symm.trans hmag)
      obtain ⟨s0, hs0, hD⟩ := bind_plain32_inv _ _ _ _ _ hD
      obtain ⟨b0, hb0, hD⟩ := bind_plain32_inv _ _ _ _ _ hD
      have hb0F : b0 = false := Result.ok_injective
        (hb0.symm.trans (neq s0 (by rw [array_slice_val_4 _ _ _ _ hs0]; decide)))
      subst hb0F
      simp only [Bool.false_eq_true, ↓reduceIte] at hD
      obtain ⟨s1, hs1, hD⟩ := bind_plain32_inv _ _ _ _ _ hD
      obtain ⟨b1, hb1, hD⟩ := bind_plain32_inv _ _ _ _ _ hD
      have hb1F : b1 = false := Result.ok_injective
        (hb1.symm.trans (neq s1 (by rw [array_slice_val_4 _ _ _ _ hs1]; decide)))
      subst hb1F
      simp only [Bool.false_eq_true, ↓reduceIte] at hD
      obtain ⟨s2, hs2, hD⟩ := bind_plain32_inv _ _ _ _ _ hD
      obtain ⟨b2, hb2, hD⟩ := bind_plain32_inv _ _ _ _ _ hD
      have hb2F : b2 = false := Result.ok_injective
        (hb2.symm.trans (neq s2 (by rw [array_slice_val_4 _ _ _ _ hs2]; decide)))
      subst hb2F
      simp only [Bool.false_eq_true, ↓reduceIte] at hD
      obtain ⟨s3, hs3, hD⟩ := bind_plain32_inv _ _ _ _ _ hD
      obtain ⟨b3, hb3, hD⟩ := bind_plain32_inv _ _ _ _ _ hD
      have hb3T : b3 = true := by
        have hEqSlice : magic = s3 := by
          rw [Slice.eq_iff]
          exact hmag.trans (array_slice_val_4 _ _ _ _ hs3).symm
        have hEq3 : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic s3 = .ok true := by
          rw [AspisRefine.PoolHash3.byte_slice_eq3]
          congr 1
          exact decide_eq_true hEqSlice
        exact Result.ok_injective (hb3.symm.trans hEq3)
      subst hb3T
      simp only [↓reduceIte] at hD
      obtain ⟨rc, hrc, hD⟩ := bind_plain32_inv _ _ _ _ _ hD
      obtain ⟨cfc, hcfc, hD⟩ := bind_plain32_inv _ _ _ _ _ hD
      cases rc with
      | Err e =>
        have hEq : cfc = .Break (.Err e) := Result.ok_injective hcfc.symm
        subst cfc
        obtain ⟨hBad, _⟩ := plain32_ok_inv _ _ _ _ hD
        exact absurd hBad (from_residual_ne_ok_nested e _)
      | Ok clock =>
        have hEq : cfc = .Continue clock := Result.ok_injective hcfc.symm
        subst cfc
        obtain ⟨rr, hrr, hD⟩ := bind_plain32_inv _ _ _ _ _ hD
        obtain ⟨cfr, hcfr, hD⟩ := bind_plain32_inv _ _ _ _ _ hD
        cases rr with
        | Err e =>
          have hEq : cfr = .Break (.Err e) := Result.ok_injective hcfr.symm
          subst cfr
          obtain ⟨hBad, _⟩ := plain32_ok_inv _ _ _ _ hD
          exact absurd hBad (from_residual_ne_ok_nested e _)
        | Ok rent =>
          have hEq : cfr = .Continue rent := Result.ok_injective hcfr.symm
          subst cfr
          obtain ⟨⟨res, rtOut⟩, log2, hRun, hD⟩ := bind_trace32_inv _ _ _ _ _ hD
          obtain ⟨hOk, hLog⟩ := plain32_ok_inv _ _ _ _ hD
          have hRes : res = .Ok () := by
            have := core.result.Result.Ok.inj (Result.ok_injective hOk)
            cases this
            rfl
          subst hRes
          subst hLog
          cases rtOut
          unfold run32S at hRun
          change Aeneas.Std.bind (terminalTrace32S sp solana pool accounts data clock.slot rent () () []) _ = _
            at hRun
          obtain ⟨⟨⟨answer, rt, host⟩, emitted⟩, trace, projected⟩ :=
            AspisRefine.Pool.bind_ok_inv _ _ _ hRun
          change Result.ok ((answer, rt), emitted) = .ok ((.Ok (), ()), log) at projected
          cases Result.ok_injective projected
          exact ⟨clock, rent, hrc, hrr, trace⟩

/-- From a concrete committed terminal root and the real SDK digest law,
recover the source receipt together with the verifier reply agreement
directly from the emitted payment source. -/
theorem native_receipt_real_of_root
    {dc : DataCells} {lc : LamportCells} {H : Oracle} {pool : solana_pubkey.Pubkey}
    {bytes : PoolCellBytes} {lamports : PoolCellLamports}
    {natives : List NativeVaultSpec} {create : SignedCopyOneSemantics}
    {u v : InvocationPostState} {s : SignedInvocationPostState} {w : WriteDataPostState}
    {lp : TransferLamportsPostState} {e : Execution21}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (digest : AspisContracts.RuntimeSha256Value.digest H)
    (root : ConcreteRoot dc lc pool bytes lamports natives create u s v w lp e)
    (terminal : terminalRoot pool e) :
    ∃ receipt : NativeReceiptSource,
      nativeReceiptAt pool e receipt ∧
      ReplyOn32 solanaSpec (oracleSpec dc lc H) receipt.log := by
  cases root with
  | nonPoolRoot _ _ _ _ _ _ _ foreign _ _ _ _ _ => exact False.elim (foreign terminal.1)
  | poolRoot env _ success entry _ _ attributed _ =>
    cases entry with
    | mk ix infos sg before after ok body eq prog proc _ _ _ _ _ =>
      cases eq
      obtain ⟨_, log, src, _⟩ := native_process_replay_real metas digest env pool infos ix.data.slice
        proc (attributed ix infos sg before after ok body rfl)
      obtain ⟨clock, rent, clockRun, rentRun, traced⟩ :=
        processTraceAt7S_terminal_of_magic env pool infos ix.data.slice log src terminal.2
      have replies : ReplyOn32 solanaSpec (oracleSpec dc lc H) log :=
        replyOn32_real dc lc H env pool infos ix.data.slice log digest src
          (fun ix' infos' ret member returned =>
            concrete_of_payment_reply_cell
              (dispatched_verifier_is_payment metas env pool infos ix.data.slice log src
                ix' infos' (.Ok ret) member)
              (attributed ix infos sg before after ok body rfl log src ix' infos' ret member returned))
      exact ⟨⟨env, clock, rent, log⟩, ⟨prog, success, clockRun, rentRun, traced⟩, replies⟩

private theorem sublist_of_strictMono_positions {A : Type} :
    ∀ {k : Nat} {ys : List A} (f : Fin k → Fin ys.length),
      StrictMono f → (List.ofFn (fun i => ys.get (f i))).Sublist ys
  | 0, ys, _, _ => by
    simpa only [List.ofFn_zero] using List.nil_sublist ys
  | k + 1, [], f, _ => Fin.elim0 (f 0)
  | k + 1, y :: ys, f, mono => by
    by_cases h0 : (f 0).val = 0
    · have head : (y :: ys).get (f 0) = y := by
        change (y :: ys)[(f 0).val] = y
        simp [h0]
      let g : Fin k → Fin ys.length := fun i =>
        ⟨(f i.succ).val - 1, by
          have gt : 0 < (f i.succ).val := h0 ▸ mono (Fin.succ_pos i)
          have lt := (f i.succ).isLt
          simp only [List.length_cons] at lt
          omega⟩
      have gMono : StrictMono g := by
        intro i j hij
        have hlt : (f i.succ).val < (f j.succ).val := mono (Fin.succ_lt_succ_iff.mpr hij)
        have gt : 0 < (f i.succ).val := h0 ▸ mono (Fin.succ_pos i)
        change (f i.succ).val - 1 < (f j.succ).val - 1
        omega
      have tailEq : List.ofFn (fun i : Fin k => (y :: ys).get (f i.succ)) =
          List.ofFn (fun i : Fin k => ys.get (g i)) := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.getElem_ofFn]
          let idx : Fin k := ⟨i, by simpa using h1⟩
          have gt : 0 < (f idx.succ).val := h0 ▸ mono (Fin.succ_pos idx)
          have lt : (f idx.succ).val < ys.length + 1 := by simpa using (f idx.succ).isLt
          cases hv : (f idx.succ).val with
          | zero => omega
          | succ m =>
            have hm : m < ys.length := by omega
            change (y :: ys)[(f idx.succ).val] = ys[(g idx).val]
            simp only [g, hv, Nat.add_sub_cancel, List.getElem_cons_succ]
      rw [List.ofFn_succ, head, tailEq]
      exact (sublist_of_strictMono_positions g gMono).cons_cons y
    · let g : Fin (k + 1) → Fin ys.length := fun i =>
        ⟨(f i).val - 1, by
          have ge0 : (f 0).val ≤ (f i).val := mono.monotone (Fin.zero_le i)
          have gt : 0 < (f i).val := by omega
          have lt := (f i).isLt
          simp only [List.length_cons] at lt
          omega⟩
      have gMono : StrictMono g := by
        intro i j hij
        have hlt : (f i).val < (f j).val := mono hij
        have ge0 : (f 0).val ≤ (f i).val := mono.monotone (Fin.zero_le i)
        have gt : 0 < (f i).val := by omega
        change (f i).val - 1 < (f j).val - 1
        omega
      have allEq : List.ofFn (fun i : Fin (k + 1) => (y :: ys).get (f i)) =
          List.ofFn (fun i : Fin (k + 1) => ys.get (g i)) := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.getElem_ofFn]
          let idx : Fin (k + 1) := ⟨i, by simpa using h1⟩
          have ge0 : (f 0).val ≤ (f idx).val := mono.monotone (Fin.zero_le idx)
          have gt : 0 < (f idx).val := by omega
          have lt : (f idx).val < ys.length + 1 := by simpa using (f idx).isLt
          cases hv : (f idx).val with
          | zero => omega
          | succ m =>
            have hm : m < ys.length := by omega
            change (y :: ys)[(f idx).val] = ys[(g idx).val]
            simp only [g, hv, Nat.add_sub_cancel, List.getElem_cons_succ]
      rw [allEq]
      exact (sublist_of_strictMono_positions g gMono).cons y

private theorem forall₂_ofFn_get {A B : Type} {R : A → B → Prop} (xs : List A)
    (g : Fin xs.length → B) (h : ∀ i : Fin xs.length, R (xs.get i) (g i)) :
    List.Forall₂ R xs (List.ofFn g) := by
  induction xs with
  | nil =>
    simpa only [List.length_nil, List.ofFn_zero] using List.Forall₂.nil
  | cons x rest ih =>
    rw [List.ofFn_succ]
    exact .cons (h 0) (ih (fun i => g i.succ) (fun i => h i.succ))

/-- Connect the physical submitted-position injection with the real
emitted source receipts for every committed terminal root. -/
theorem committed_native_roots_with_real_receipts
    {dc : DataCells} {lc : LamportCells} {H : Oracle} {pool system : solana_pubkey.Pubkey}
    {bytes : PoolCellBytes} {lamports : PoolCellLamports}
    {natives : List NativeVaultSpec} {create : SignedCopyOneSemantics}
    {u v : InvocationPostState} {s : SignedInvocationPostState} {w : WriteDataPostState}
    {lp : TransferLamportsPostState}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (digest : AspisContracts.RuntimeSha256Value.digest H)
    (ts : List ObservedTransaction13)
    (submitted : List solana_instruction.Instruction)
    (physical : (executedRoots ts).Sublist submitted)
    (source : ∀ t ∈ ts, ConcreteTx dc lc pool system bytes lamports natives create u s v w lp t) :
    let roots := committedTerminals pool ts
    ∃ subPos : Fin roots.length → Fin submitted.length,
      StrictMono subPos ∧
      ∀ i : Fin roots.length,
        rootIx (roots.get i) = some (submitted.get (subPos i)) ∧
        ∃ receipt : NativeReceiptSource,
          nativeReceiptAt pool (roots.get i) receipt ∧
          ReplyOn32 solanaSpec (oracleSpec dc lc H) receipt.log := by
  obtain ⟨subPos, mono, aligned⟩ :=
    committed_native_roots_at_submitted_positions pool ts submitted physical
  refine ⟨subPos, mono, fun i => ⟨aligned i, ?_⟩⟩
  have member : (committedTerminals pool ts).get i ∈ committedTerminals pool ts :=
    List.get_mem _ i
  obtain ⟨t, txMem, rootMem⟩ := List.mem_flatMap.mp member
  by_cases committed : t.1.committed = true
  · have txSource := source t txMem
    simp only [ConcreteTx, committed, ite_true] at txSource
    simp only [committed, ite_true, List.mem_filter] at rootMem
    exact native_receipt_real_of_root metas digest (txSource.2.2 _ rootMem.1)
      (of_decide_eq_true rootMem.2)
  · simp [committed] at rootMem

/-- Connect committed_native_roots_at_submitted_positions and
receipt_order_of_native_requests to ConcreteTx and the real SDK digest
law. Both the source receipt and verifier ReplyOn32 are derived from
source; the remaining physical provenance is the monotone submitted-to-
visible call join carrying loaded runtime infos, clock/rent, and reached
Pool preparation digest agreement. -/
theorem receipt_order_of_submitted_real_sources {S : Type}
    {dc : DataCells} {lc : LamportCells} {H : Oracle} {pool system : solana_pubkey.Pubkey}
    {bytes : PoolCellBytes} {lamports : PoolCellLamports}
    {natives : List NativeVaultSpec} {create : SignedCopyOneSemantics}
    {u v : InvocationPostState} {s : SignedInvocationPostState} {w : WriteDataPostState}
    {lp : TransferLamportsPostState}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (digest : AspisContracts.RuntimeSha256Value.digest H)
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (n : Nat) (state : S) (ts : List ObservedTransaction13)
    (submitted : List solana_instruction.Instruction)
    (physical : (executedRoots ts).Sublist submitted)
    (source : ∀ t ∈ ts, ConcreteTx dc lc pool system bytes lamports natives create u s v w lp t)
    (provenance :
      let roots := committedTerminals pool ts
      let stream := (eval H (canonicalShaCampaign dc lc select step n state [])).2.map ShaFrame.visible
      ∀ (subPos : Fin roots.length → Fin submitted.length),
        StrictMono subPos →
        (∀ i, rootIx (roots.get i) = some (submitted.get (subPos i))) →
        ∃ callPos : Fin roots.length → Fin stream.length,
          StrictMono callPos ∧
          ∀ i : Fin roots.length,
            ∀ receipt : NativeReceiptSource,
              nativeReceiptAt pool (roots.get i) receipt →
              nativeReceiptRequest pool (roots.get i) receipt = some (stream.get (callPos i)).1 ∧
              match roots.get i with
              | .call _ infos _ _ _ _ _ =>
                reachedAgreement H pool infos (submitted.get (subPos i)).data.slice receipt.rent
              | _ => False) :
    receiptOrder pool ts ((eval H (canonicalShaCampaign dc lc select step n state [])).2.map ShaFrame.visible) := by
  let roots := committedTerminals pool ts
  let stream := (eval H (canonicalShaCampaign dc lc select step n state [])).2.map ShaFrame.visible
  obtain ⟨subPos, subMono, rows⟩ :=
    committed_native_roots_with_real_receipts metas digest ts submitted physical source
  obtain ⟨callPos, callMono, joined⟩ := provenance subPos subMono (fun i => (rows i).1)
  let picked : List VisibleCall := List.ofFn (fun i => stream.get (callPos i))
  have ordered : picked.Sublist stream := sublist_of_strictMono_positions callPos callMono
  apply receipt_order_of_native_requests dc lc H pool select step n state ts picked ordered
  apply forall₂_ofFn_get roots (fun i => stream.get (callPos i))
  intro i
  obtain ⟨atSub, receipt, atRoot, replies⟩ := rows i
  obtain ⟨req, digestEq⟩ := joined i receipt atRoot
  refine ⟨receipt, atRoot, req, ?_⟩
  cases hRoot : roots.get i with
  | atom => rw [hRoot] at atRoot; exact False.elim atRoot
  | seq => rw [hRoot] at atRoot; exact False.elim atRoot
  | call ix infos sg b a ok body =>
    rw [hRoot] at atSub digestEq
    have ixEq : ix = submitted.get (subPos i) := Option.some.inj atSub
    exact ⟨replies, ixEq ▸ digestEq⟩

#print axioms processTraceAt7S_terminal_of_magic
#print axioms native_receipt_real_of_root
#print axioms committed_native_roots_with_real_receipts
#print axioms receipt_order_of_submitted_real_sources
end AspisE2E.PortH.RuntimeNP
