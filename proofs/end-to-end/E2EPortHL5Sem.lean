import E2EPortHL5Accts

/-!
# E2EPortHL5Sem: from the slot decomposition to owner and length of the nine slots

The semantic half of L5.  Given an ordered `Done slots A cps` (E2EPortHL5Accts), the rows on the log (`LogRows`: the zero-assign row, the G5
row `SystemCreationLog`, the adopted `AssignSetsOwnerRow` and `TransferPreservesRow`, and the named hypothesis
`AllocatePreservesOwnerRow`), the frames (`unsignedFrame`, `signedFrame`, the adopted `UnseededWritableRow`, `transferWritable`
and the named hypothesis `CopyOwnerAndAccountFrame`), distinctness of the slot and payer keys, and the entry-state facts of the
slots, every slot account of `slots` is, in the state after A (before the vault suffix), owned by the pool with data length equal to its size.

NAMED HYPOTHESES, NOT ADOPTED: `AllocatePreservesOwnerRow` (E2EPortHL5Core), `CopyOwnerAndAccountFrame`, `DataIsEmptyLink` (proposed
to the owner, `F16-PORTH-RESULT.md` section 18.2).  No `sorry`, no `native_decide`, no new axiom.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.L5

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32 AspisRefine.Pool.InvocationEnv7
open AspisRefine.NativeSol AspisRefine.Pool.VaultConfig AspisRefine.BorrowFix6Corrected
open AspisE2E.ForestBase AspisE2E.PortH.G3 AspisE2E.PortH.M1

/-- **NOT ADOPTED (proposed).**  The writable-set frame of `invoke_signed_copy_owner_and_account_v1`, in the shape of `copyOneFrame`:
a successful call leaves every key that the instruction does not list as writable unchanged. -/
def CopyOwnerAndAccountFrame (post : SignedInvocationPostState) : Prop :=
  ∀ ix infos seeds oi ai own cp before,
    account_write.invoke_signed_copy_owner_and_account_v1 ix infos seeds oi ai = .ok (.Ok (own, cp)) →
    ∀ key, ¬ instructionWritable ix key → post ix infos seeds before key = before key

/-- **NOT ADOPTED (proposed).**  `AccountInfo.data_is_empty` returning true for an indexed entry implies that its carried data is empty. -/
def DataIsEmptyLink (cellBytes : PoolCellBytes) (ac : Slice solana_account_info.AccountInfo) : Prop :=
  ∀ i a, Slice.index_usize ac i = .ok a →
    solana_account_info.AccountInfo.data_is_empty a = .ok true → (cellBytes a.data).val = []

theorem dataIsEmptyLink_of_equation {cells : PoolCellBytes} (ac : Slice solana_account_info.AccountInfo)
    (h : ∀ a : solana_account_info.AccountInfo,
      solana_account_info.AccountInfo.data_is_empty a = .ok (decide ((cells a.data).val = []))) :
    DataIsEmptyLink cells ac := by
  intro i a _ he
  rw [h] at he
  exact of_decide_eq_true (Result.ok_injective he)

structure LogRows (pool system : solana_pubkey.Pubkey) (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState) (st0 : PhysicalAccountState) (L : List (Entry RS)) : Prop where
  zero : ZeroAssignCpiLog pool u s v w st0 L
  sys : SystemCreationLog system u s v w st0 L
  assign : AssignSetsOwnerRow system u s v w st0 L
  trans : TransferPreservesRow system u s v w st0 L
  alloc : AllocatePreservesOwnerRow system u s v w st0 L
  ok : ∀ e ∈ L, EntryCpiOk e
  foreign : ∀ c, Entry.pool c ∈ L → (instruction c).program_id ≠ pool

theorem systemCreationLog_append (system : solana_pubkey.Pubkey) (u : InvocationPostState)
    (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState) :
    ∀ (st : PhysicalAccountState) (a b : List (Entry RS)),
      SystemCreationLog system u s v w st (a ++ b) ↔
        SystemCreationLog system u s v w st a ∧ SystemCreationLog system u s v w (fold u s v w st a) b := by
  intro st a
  induction a generalizing st with
  | nil => intro b; exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons e rest ih =>
    intro b
    simp only [List.cons_append, SystemCreationLog]
    have hf : fold u s v w st (e :: rest) = fold u s v w (effect u s v w st e) rest := rfl
    rw [hf, ih (effect u s v w st e) b]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

theorem LogRows.split {pool system : solana_pubkey.Pubkey} {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState} {st0 : PhysicalAccountState} {a b : List (Entry RS)}
    (h : LogRows pool system u s v w st0 (a ++ b)) :
    LogRows pool system u s v w st0 a ∧ LogRows pool system u s v w (fold u s v w st0 a) b := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact ((zeroAssignCpiLog_append pool u s v w _ _ _).mp h.zero).1
  · exact ((systemCreationLog_append system u s v w _ _ _).mp h.sys).1
  · exact ((systemClauseLog_append _ system u s v w _ _ _).mp h.assign).1
  · exact ((systemClauseLog_append _ system u s v w _ _ _).mp h.trans).1
  · exact ((systemClauseLog_append _ system u s v w _ _ _).mp h.alloc).1
  · exact fun e he => h.ok e (List.mem_append_left _ he)
  · exact fun c hc => h.foreign c (List.mem_append_left _ hc)
  · exact ((zeroAssignCpiLog_append pool u s v w _ _ _).mp h.zero).2
  · exact ((systemCreationLog_append system u s v w _ _ _).mp h.sys).2
  · exact ((systemClauseLog_append _ system u s v w _ _ _).mp h.assign).2
  · exact ((systemClauseLog_append _ system u s v w _ _ _).mp h.trans).2
  · exact ((systemClauseLog_append _ system u s v w _ _ _).mp h.alloc).2
  · exact fun e he => h.ok e (List.mem_append_right _ he)
  · exact fun c hc => h.foreign c (List.mem_append_right _ hc)

/-! ## Frames of the creation records -/

section frames
variable {u : InvocationPostState} {s : SignedInvocationPostState}
  (hU : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u) (hS : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
  (hC : CopyOwnerAndAccountFrame s) (hUW : UnseededWritableRow)
  (hTW : AspisContracts.SdkInstructionBuilders.transferWritable)
include hU hS hC hUW hTW

theorem rec_untouched {sys pk k po : solana_pubkey.Pubkey} {n : U64} {c : CallRecord RS}
    {st : PhysicalAccountState} {k' : solana_pubkey.Pubkey} (hk1 : k' ≠ pk) (hk2 : k' ≠ k)
    (hc : TransferRec sys pk k c ∨ AllocRec sys k n c ∨ CreateRec sys pk k n po c ∨ AssignRec sys k po c) :
    poolEffect u s st c k' = st k' := by
  rcases hc with ⟨b, a, ix, infos, amt, rfl, hi, _, hraw⟩ | ⟨b, a, ix, infos, seeds, rfl, hi, _, hraw⟩ |
    ⟨b, a, ix, infos, seeds, oi, ai, own, cp, lam, rfl, hi, _, hraw⟩ | ⟨b, a, ix, infos, seeds, oi, ai, own, cp, rfl, hi, _, hraw⟩
  · exact hU ix infos st hraw k' (fun hw => by
      rcases hTW pk k amt ix hi k' hw with h | h
      · exact hk1 h
      · exact hk2 h)
  · exact hS ix infos seeds st hraw k' (fun hw => hk2 (hUW.2.1 k n ix hi k' hw))
  · exact hC ix infos seeds oi ai own cp st hraw k' (fun hw => by
      rcases hUW.1 pk k lam n po ix hi k' hw with h | h
      · exact hk1 h
      · exact hk2 h)
  · exact hC ix infos seeds oi ai own cp st hraw k' (fun hw => hk2 (hUW.2.2 k po ix hi k' hw))

end frames

theorem fold_untouched_of {v : InvocationPostState} {w : WriteDataPostState} {u : InvocationPostState}
    {s : SignedInvocationPostState} {k' : solana_pubkey.Pubkey} :
    ∀ (L : List (CallRecord RS)) (st : PhysicalAccountState),
      (∀ c ∈ L, ∀ st', poolEffect u s st' c k' = st' k') →
      fold u s v w st (L.map Entry.pool) k' = st k' := by
  intro L
  induction L with
  | nil => intro st _; rfl
  | cons c rest ih =>
    intro st h
    have e1 : fold u s v w st ((c :: rest).map Entry.pool) = fold u s v w (poolEffect u s st c) (rest.map Entry.pool) := rfl
    rw [e1, ih _ (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))]
    exact h c (List.mem_cons_self ..) st

section
variable {sys po pk k : solana_pubkey.Pubkey} {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState} {st : PhysicalAccountState}
    {n : U64} {S : List (CallRecord RS)}

theorem prim_records (h : PrimSeg sys pk k n po S) (c : CallRecord RS) (hc : c ∈ S) :
    TransferRec sys pk k c ∨ AllocRec sys k n c ∨ CreateRec sys pk k n po c ∨ AssignRec sys k po c := by
  rcases h with ⟨x, rfl, hx⟩ | ⟨x, y, z, rfl, hx, hy, hz⟩ | ⟨y, z, rfl, hy, hz⟩
  · obtain rfl := List.mem_singleton.mp hc
    exact .inr (.inr (.inl hx))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact .inl hx
    · exact .inr (.inl hy)
    · exact .inr (.inr (.inr hz))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact .inr (.inl hy)
    · exact .inr (.inr (.inr hz))

def Sized (po : solana_pubkey.Pubkey) (st : PhysicalAccountState) (k : solana_pubkey.Pubkey) (n : Nat) : Prop :=
  (st k).copied_owner = po ∧ (st k).copied_data.deref.val.length = n

theorem prim_final (h : PrimSeg sys pk k n po S)
    (hr : LogRows po sys u s v w st (S.map Entry.pool))
    (ho : (st k).copied_owner = sys) (hd : (st k).copied_data.deref.val = []) :
    Sized po (fold u s v w st (S.map Entry.pool)) k n.val := by
  rcases h with ⟨x, rfl, hx⟩ | ⟨x, y, z, rfl, hx, hy, hz⟩ | ⟨y, z, rfl, hy, hz⟩
  · obtain ⟨b, a, ix, infos, seeds, oi, ai, own, cp, lam, rfl, hi, hp, _⟩ := hx
    exact pathA_final hr.sys (hr.ok _ (List.mem_cons_self ..)) hp hi ho hd
  · obtain ⟨b, a, ix, infos, amt, rfl, hi, hp, _⟩ := hx
    obtain ⟨_, _, _, _, _, rfl, hj, hq, _⟩ := hy
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl, hl, hs, _⟩ := hz
    exact pathB_final hr.sys hr.assign hr.trans hr.alloc
      (hr.ok _ (List.mem_cons_self ..)) (hr.ok _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (hr.ok _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      hp hq hs hi hj hl ho hd
  · obtain ⟨_, _, _, _, _, rfl, hj, hq, _⟩ := hy
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl, hl, hs, _⟩ := hz
    exact pathC_final hr.sys hr.assign hr.alloc (hr.ok _ (List.mem_cons_self ..))
      (hr.ok _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hq hs hj hl ho hd

theorem sized_preserved (ownerRow : PoolCpiOwnerWriteRow po u s v)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (hr : LogRows po sys u s v w st (S.map Entry.pool)) {size : Nat} (h : Sized po st k size) :
    Sized po (fold u s v w st (S.map Entry.pool)) k size := by
  have hPres := (fold_preserves_unwritten_pool_key_ofRow po u s v w ownerRow writeFrame
    st (S.map Entry.pool) k hr.zero hr.ok (by
      intro e he
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
      exact hr.foreign c (List.mem_map.mpr ⟨c, hc, rfl⟩))).1 h.1
  exact ⟨hPres.1, by rw [hPres.2]; exact h.2⟩

theorem fold_cat (a b : List (Entry RS)) :
    fold u s v w st (a ++ b) = fold u s v w (fold u s v w st a) b := by
  induction a generalizing st with
  | nil => rfl
  | cons e a ih => exact ih (st := effect u s v w st e)

variable {ac : Slice solana_account_info.AccountInfo} {pay : Usize}
    {slots : List (Usize × Usize)} {cps : List (Option account_write.AccountCopyV1)}

def Ordered : List (Usize × Usize) → Prop
  | [] => True
  | (i, _) :: rest => i.val = rest.length ∧ Ordered rest

theorem Ordered.lt {i nb : Usize} (ho : Ordered slots) (h : (i, nb) ∈ slots) : i.val < slots.length := by
  induction slots with
  | nil => contradiction
  | cons x rest ih =>
    obtain ⟨j, n⟩ := x
    obtain ⟨hj, ho⟩ := ho
    rw [List.length_cons]
    rcases List.mem_cons.mp h with he | he
    · cases he; omega
    · exact Nat.lt_succ_of_lt (ih ho he)

theorem Done.length_eq (h : Done sys ac po pay slots S cps) : cps.length = slots.length := by
  induction slots generalizing S cps with
  | nil => rw [h.2]; rfl
  | cons x rest ih =>
    obtain ⟨j, n⟩ := x
    obtain ⟨A, B, cs, cp, _, rfl, hA, _⟩ := h
    rw [List.length_append, ih hA]; rfl

def Separated (ac : Slice solana_account_info.AccountInfo) (pay : Usize) (bound : Nat) : Prop :=
  ∀ (i j : Usize) a b, i.val < bound → (j.val < i.val ∨ j = pay) →
    Slice.index_usize ac i = .ok a → Slice.index_usize ac j = .ok b → a.key ≠ b.key

structure Frames (u : InvocationPostState) (s : SignedInvocationPostState) : Prop where
  unsigned : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u
  signed : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s
  copyOA : CopyOwnerAndAccountFrame s
  unseeded : UnseededWritableRow
  transfer : AspisContracts.SdkInstructionBuilders.transferWritable

theorem Done.frame (f : Frames u s) (h : Done sys ac po pay slots S cps)
    (o : Ordered slots) {i : Usize} {a : solana_account_info.AccountInfo} (hi : Slice.index_usize ac i = .ok a)
    (hsep : Separated ac pay (i.val + 1)) (hle : slots.length ≤ i.val) :
    fold u s v w st (S.map Entry.pool) a.key = st a.key := by
  apply fold_untouched_of
  induction slots generalizing S cps with
  | nil => rw [h.1]; simp
  | cons x rest ih =>
    obtain ⟨j, nb⟩ := x
    obtain ⟨A, B, cs, cp, rfl, _, hA, hB⟩ := h
    obtain ⟨hj, o⟩ := o
    intro c hc st'
    rw [List.length_cons] at hle
    rcases List.mem_append.mp hc with hx | hx
    · exact ih hA o (by omega) c hx st'
    rcases hB with ⟨rfl, _⟩ | ⟨b, pa, _, hb, hp, hs, _⟩
    · contradiction
    exact rec_untouched f.unsigned f.signed f.copyOA f.unseeded f.transfer
      (hsep i pay a pa (by omega) (.inr rfl) hi hp)
      (hsep i j a b (by omega) (.inl (by omega)) hi hb) (prim_records hs c hx)

def SkipOK (po : solana_pubkey.Pubkey) (ac : Slice solana_account_info.AccountInfo) (st : PhysicalAccountState)
    (slots : List (Usize × Usize)) (cps : List (Option account_write.AccountCopyV1)) : Prop :=
  ∀ i nb, (i, nb) ∈ slots → cps[i.val]? = some none →
    ∀ a, Slice.index_usize ac i = .ok a → Sized po st a.key (UScalar.cast UScalarTy.U64 nb).val

theorem Done.sized (f : Frames u s) (ownerRow : PoolCpiOwnerWriteRow po u s v)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    {cells : PoolCellBytes} (he : DataIsEmptyLink cells ac)
    (howner : ∀ i a, Slice.index_usize ac i = .ok a → a.owner = (st a.key).copied_owner)
    (hdata : ∀ i a, Slice.index_usize ac i = .ok a → cells a.data = (st a.key).copied_data.deref)
    (h : Done sys ac po pay slots S cps) (o : Ordered slots)
    (hsep : Separated ac pay slots.length) (hskip : SkipOK po ac st slots cps)
    (hr : LogRows po sys u s v w st (S.map Entry.pool))
    {i nb : Usize} (hm : (i, nb) ∈ slots)
    {a : solana_account_info.AccountInfo} (hi : Slice.index_usize ac i = .ok a) :
    Sized po (fold u s v w st (S.map Entry.pool)) a.key (UScalar.cast UScalarTy.U64 nb).val := by
  induction slots generalizing S cps with
  | nil => contradiction
  | cons x rest ih =>
    obtain ⟨j, nbytes⟩ := x
    obtain ⟨A, B, cs, cp, rfl, rfl, hA, hB⟩ := h
    obtain ⟨hj, o⟩ := o
    rw [List.map_append] at hr ⊢
    rw [fold_cat]
    obtain ⟨hrA, hrB⟩ := hr.split
    have hl := hA.length_eq
    rcases List.mem_cons.mp hm with hx | hx
    · cases hx
      have hfr : fold u s v w st (A.map Entry.pool) a.key = st a.key :=
        hA.frame f o hi (by rw [hj]; exact hsep) hj.ge
      rcases hB with ⟨rfl, rfl⟩ | ⟨b, pa, _, hb, _, hs, ho, hd⟩
      · have hnone : (cs ++ [none])[i.val]? = some none := by
          rw [hj, ← hl, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
        have h0 := hskip i nb (List.mem_cons_self ..) hnone a hi
        change Sized po (fold u s v w st (A.map Entry.pool)) a.key _
        unfold Sized
        rw [hfr]
        exact h0
      · have heb := Result.ok_injective (hi.symm.trans hb)
        subst b
        apply prim_final hs hrB
        · rw [hfr, ← howner i a hi]; exact ho
        · rw [hfr, ← hdata i a hi]
          exact he i a hi hd
    · apply sized_preserved ownerRow writeFrame hrB
      apply ih hA o _ _ hrA hx
      · intro x y b c hx' hxy hb hc
        exact hsep x y b c (Nat.lt_succ_of_lt hx') hxy hb hc
      · intro x n hx' he'
        apply hskip x n (List.mem_cons_of_mem _ hx')
        rw [List.getElem?_append_left (by rw [hl]; exact o.lt hx')]
        exact he'

#print axioms Done.sized
end
end AspisE2E.PortH.L5
