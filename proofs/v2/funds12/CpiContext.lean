import funds12.CanonicalOffer

/-!
# Executed CPI Context Determinism and `TwoSliceAgreement` Discharge (`V2-PIN-6`)

Discharges `TwoSliceAgreement` / `OtherCalls` / `Agreement` directly from the pinned `V2-PIN-6`
translated verifier (`AspisV2/Funs.lean` `6449e344`) and Pool (`AspisV2Pool/Funs.lean` `3083671b`),
without introducing any new axiom:

1. **`auth_master_domain_eq_payment`**: proves from `AspisV2.r1_pool_adapter_w24.auth_master_and_registry_w24`
   that for EVERY variable payment request `req` (arbitrary amount, fee, recipient, lane, and slot),
   any accepting return `masterHash` satisfies `PaymentPublic24.deployment_domain req.payment = .ok masterHash`.
2. **`verifiedAt_unique`** and **`invokedOn_unique`**: proves unconditionally from `AspisV2/Funs.lean`
   that once the executed CPI account slice `accounts` is fixed (`InvokedOn id accounts q c`), the
   entire `Call` — including both unhashed slices `c.slices.live_tree_bytes` (848 B) and `c.proof`
   (65,372 B) as well as all 10 public/statement fields — is uniquely determined (`c₁ = c₂`),
   discharging `TwoSliceAgreement` (`invokedOn_two_slices`).
3. **`AcceptedW24On`**: exposes the concrete executed CPI pair `(verifier.key, accounts)` already
   present inside `V2.Funds10.AcceptedW24` via `DispatchLinkW24` and `Forwarded a layout accounts`,
   proving `AcceptedW24 p q ↔ ∃ id accounts, AcceptedW24On p q id accounts` and
   `AcceptedW24On p q id accounts → ∃! c, InvokedOn id accounts q c`.
4. **`PhysicalRuntimeOn`** and **`VisibleRuntimeOn`**: narrows `PhysicalRuntime.replay` from the
   over-broad existential `∀ c, Invoked q c` (which forced proof uniqueness across unrelated
   account slices) to the concrete executed CPI context `InvokedOn (cpi s q).1 (cpi s q).2 q c`.
   Proves `PhysicalRuntimeOn.ofPhysicalRuntime` (strict premise weakening) while deriving the
   exact same `E.authorised`, STARK soundness, physical custody, and chronological UTXO
   conservation conclusions.

Zero `sorry`, zero `native_decide`, zero custom axioms, and zero witness-only liveness rows.
-/

open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace V2.Funds12

open Aeneas Aeneas.Std AspisV2Pool
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2.Funds2.RuntimeRows24 V2.Funds2.VaultCustody24
open V2.Funds5 V2.Funds5P V2.Funds5P.Pin5VerifierCpi V2.Funds10
open V2.Compose V2.Funds11 V2.Campaign V2Model V2.SimSound3 V2.ZK V2.ZK3
open V2.ZK3.Campaign.Seeded.Online.Wire
open V2.Sound.RO.Exchange V2.Redirect2 V2.Cost2

/-! ## 1. Helper Lemmas on Aeneas `Result` and `PartialEqArray` -/

private theorem bind_eq_ok {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases hx : x with
  | ret a => exact ⟨a, rfl, by simpa [hx] using h⟩
  | vis e k => rw [hx] at h; simp [Bind.bind, bind_vis] at h
  | div => rw [hx] at h; simp [Bind.bind, bind_div] at h

private theorem all_eq_u8 (xs ys : List U8) (h : xs.length = ys.length) :
    List.allM (fun x : U8 × U8 => match x with
      | (a, b) => do
        let r ← core.cmp.PartialEqU8.ne a b
        Result.ok (decide (¬ r = true))) (xs.zip ys) =
      Result.ok (decide (xs = ys)) := by
  have hfn : (fun x : U8 × U8 => match x with
      | (a, b) => do
        let r ← core.cmp.PartialEqU8.ne a b
        Result.ok (decide (¬ r = true))) = (fun p => Result.ok (decide (p.1 = p.2))) := by
    funext ⟨a, b⟩
    dsimp only
    simp only [core.cmp.impls.PartialEqU8.ne, liftFun2]
    by_cases h1 : a = b <;> simp [h1]
  rw [hfn]
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [Pure.pure]
    | cons _ _ => simp at h
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.zip_cons_cons, List.allM_cons]
      by_cases hab : a = b
      · subst hab; simp [ih ys h]
      · simp [hab, Pure.pure]

private theorem partialEqArray_u8_eq_iff {n : Usize} (a b : Array U8 n) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = .ok false ↔ a = b := by
  unfold core.array.equality.PartialEqArray.ne
  have heq : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b =
      Result.ok (decide (a.val = b.val)) := by
    unfold core.array.equality.PartialEqArray.eq
    have hlen : a.length = b.length := by
      change a.val.length = b.val.length
      rw [a.property, b.property]
    rw [ite_eq_left hlen]
    exact all_eq_u8 a.val b.val (by rw [a.property, b.property])
  rw [heq, bind_tc_ok]
  by_cases hab : a = b
  · subst hab; simp
  · have hne : a.val ≠ b.val := fun hv => hab ((Array.eq_iff a b).mpr hv)
    simp [hab, hne]

/-! ## 2. General Verifier Determinism (`AspisV2/Funs.lean` `6449e344`) -/

/-- For EVERY variable payment request `req` (arbitrary amount, fee, recipient, anchor, and
clock slot), an accepting call to `AspisV2.r1_pool_adapter_w24.auth_master_and_registry_w24`
returns `masterHash` equal to `PaymentPublic24.deployment_domain req.payment`.
In particular, `masterHash` is independent of `current_slot` and uniquely determined by `req`. -/
theorem auth_master_domain_eq_payment
    {id poolKey : _root_.solana_pubkey.Pubkey}
    {req : AspisV2.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24}
    {ai1 ai4 ai5 : AspisV2.solana_account_info.AccountInfo}
    {slot : U64} {masterHash : Array U8 32#usize}
    (h : AspisV2.r1_pool_adapter_w24.auth_master_and_registry_w24 id poolKey req ai1 ai4 ai5 slot =
      .ok (.Ok masterHash)) :
    AspisV2.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.deployment_domain req.payment =
      .ok masterHash := by
  unfold AspisV2.r1_pool_adapter_w24.auth_master_and_registry_w24 at h
  obtain ⟨⟨r, _⟩, _, h⟩ := bind_eq_ok h
  cases r with
  | Err _ => simp at h
  | Ok v =>
    obtain ⟨s, _, h⟩ := bind_eq_ok h
    obtain ⟨rm, _, h⟩ := bind_eq_ok h
    cases rm with
    | Err e =>
      obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
      obtain ⟨m, _, hr1⟩ := bind_eq_ok (by simpa [core.result.Result.map_err] using hr1)
      have hr1' := Result.ok_injective hr1
      subst hr1'
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        bind_ok] at h
    | Ok val =>
      simp only [core.result.Result.map_err, try_branch_ok, bind_ok, lift] at h
      obtain ⟨s1, _, h⟩ := bind_eq_ok h
      obtain ⟨rp, _, h⟩ := bind_eq_ok h
      cases rp with
      | Err e =>
        obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
        obtain ⟨m, _, hr1⟩ := bind_eq_ok (by simpa [core.result.Result.map_err] using hr1)
        have hr1' := Result.ok_injective hr1
        subst hr1'
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          bind_ok] at h
      | Ok val1 =>
        simp only [try_branch_ok, bind_ok] at h
        obtain ⟨a, _, h⟩ := bind_eq_ok h
        obtain ⟨b0, _, h⟩ := bind_eq_ok h
        cases b0 with
        | true => simp at h
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          split at h
          · simp at h
          · obtain ⟨b1, _, h⟩ := bind_eq_ok h
            cases b1 with
            | true => simp at h
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨a1, _, h⟩ := bind_eq_ok h
              obtain ⟨b2, _, h⟩ := bind_eq_ok h
              cases b2 with
              | true => simp at h
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at h
                obtain ⟨a2, ha2, h⟩ := bind_eq_ok h
                obtain ⟨b3, hne3, h⟩ := bind_eq_ok h
                cases b3 with
                | true => simp at h
                | false =>
                  have hdomEq : a2 = val.identity.deployment_domain :=
                    (partialEqArray_u8_eq_iff _ _).mp hne3
                  simp only [Bool.false_eq_true, ↓reduceIte] at h
                  obtain ⟨m, _, h⟩ := bind_eq_ok h
                  obtain ⟨b4, _, h⟩ := bind_eq_ok h
                  cases b4 with
                  | true => simp at h
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at h
                    obtain ⟨rr, _, h⟩ := bind_eq_ok h
                    cases rr with
                    | Err _ =>
                      simp [core.result.Result.Insts.CoreOpsTry.branch,
                        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                        bind_ok] at h
                    | Ok _ =>
                      simp only [try_branch_ok, bind_ok] at h
                      have hres := core.result.Result.Ok.inj (Result.ok_injective h)
                      rw [ha2, hdomEq, hres]

/-- **General determinism of `VerifiedAt` on `V2-PIN-6` (`AspisV2/Funs.lean` `6449e344`)**:
fixing the forwarded account slice `accounts` and request bytes `data` uniquely determines the
entire `Call` (public statement, `pay_bytes`, `live_tree_bytes`, `afterstate_bytes`, and `proof`)
across every variable payment (arbitrary amounts, fees, recipients, and proofs). -/
theorem verifiedAt_unique
    {id₁ id₂ : _root_.solana_pubkey.Pubkey}
    {accounts : Slice AspisV2.solana_account_info.AccountInfo}
    {data : V2.Funds10.Bytes} {vec₁ vec₂ : alloc.vec.Vec U8} {c₁ c₂ : Call}
    (h₁ : VerifiedAt c₁ id₁ accounts data vec₁)
    (h₂ : VerifiedAt c₂ id₂ accounts data vec₂) :
    c₁ = c₂ := by
  obtain ⟨_, a0₁, a1₁, a2₁, a3₁, a4₁, a5₁, a6₁, req₁, poolId₁, poolKey₁, clk₁, mh₁,
    v0₁, v3₁, b0₁, b3₁, sLane₁, sBuf₁, stmt₁, seq₁, ps₁, pay₁, tb₁, pb₁, live₁, after₁, proof₁,
    ha0₁, ha1₁, _, ha3₁, _, _, _, hreq₁, _, _, _, _, hpk₁, hauth₁, _,
    ht0₁, ht3₁, hd3₁, hd0₁, hbuild₁, hps₁, hpay₁, hlive₁, htb₁, hafter₁, hpb₁, hproof₁,
    _, _, hc₁⟩ := h₁
  obtain ⟨_, a0₂, a1₂, a2₂, a3₂, a4₂, a5₂, a6₂, req₂, poolId₂, poolKey₂, clk₂, mh₂,
    v0₂, v3₂, b0₂, b3₂, sLane₂, sBuf₂, stmt₂, seq₂, ps₂, pay₂, tb₂, pb₂, live₂, after₂, proof₂,
    ha0₂, ha1₂, _, ha3₂, _, _, _, hreq₂, _, _, _, _, hpk₂, hauth₂, _,
    ht0₂, ht3₂, hd3₂, hd0₂, hbuild₂, hps₂, hpay₂, hlive₂, htb₂, hafter₂, hpb₂, hproof₂,
    _, _, hc₂⟩ := h₂
  have ea0 : a0₁ = a0₂ := Result.ok_injective (ha0₁.symm.trans ha0₂)
  have ea1 : a1₁ = a1₂ := Result.ok_injective (ha1₁.symm.trans ha1₂)
  have ea3 : a3₁ = a3₂ := Result.ok_injective (ha3₁.symm.trans ha3₂)
  have ereq : req₁ = req₂ := core.result.Result.Ok.inj (Result.ok_injective (hreq₁.symm.trans hreq₂))
  subst ea0; subst ea1; subst ea3; subst ereq
  have epk : poolKey₁ = poolKey₂ := Result.ok_injective (hpk₁.symm.trans hpk₂)
  have emh : mh₁ = mh₂ :=
    Result.ok_injective ((auth_master_domain_eq_payment hauth₁).symm.trans
      (auth_master_domain_eq_payment hauth₂))
  have ev0 : v0₁ = v0₂ :=
    core.result.Result.Ok.inj (Prod.mk.inj (Result.ok_injective (ht0₁.symm.trans ht0₂))).1
  have ev3 : v3₁ = v3₂ :=
    core.result.Result.Ok.inj (Prod.mk.inj (Result.ok_injective (ht3₁.symm.trans ht3₂))).1
  subst epk; subst emh; subst ev0; subst ev3
  have esLane : sLane₁ = sLane₂ := Result.ok_injective (hd3₁.symm.trans hd3₂)
  have esBuf : sBuf₁ = sBuf₂ := Result.ok_injective (hd0₁.symm.trans hd0₂)
  subst esLane; subst esBuf
  have estmt : stmt₁ = stmt₂ :=
    (Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective (hbuild₁.symm.trans hbuild₂)))).1
  have eps : ps₁ = ps₂ := Result.ok_injective (hps₁.symm.trans hps₂)
  subst eps
  have epay : pay₁ = pay₂ := core.result.Result.Ok.inj (Result.ok_injective (hpay₁.symm.trans hpay₂))
  have elive : live₁ = live₂ := Result.ok_injective (hlive₁.symm.trans hlive₂)
  have etb : tb₁ = tb₂ := Result.ok_injective (htb₁.symm.trans htb₂)
  have epb : pb₁ = pb₂ := Result.ok_injective (hpb₁.symm.trans hpb₂)
  subst etb; subst epb
  have eafter : after₁ = after₂ := Result.ok_injective (hafter₁.symm.trans hafter₂)
  have eproof : proof₁ = proof₂ := Result.ok_injective (hproof₁.symm.trans hproof₂)
  rw [hc₁, hc₂, estmt, epay, elive, eafter, eproof]

/-! ## 3. Narrowed Executed-CPI Predicates (`InvokedOn`, `AcceptedW24On`) -/

/-- Executed verifier invocation on the concrete CPI program ID `id` and forwarded 7-account
slice `accounts`, narrowing `V2.Compose.Invoked` from an existential witness sharing only
`(q.data, q.ret)` to the actual CPI context executed by the Pool. -/
def InvokedOn (id : PK) (accounts : Slice AspisV2.solana_account_info.AccountInfo)
    (q : Query) (c : Call) : Prop :=
  ∃ vec,
    AspisV2.r1_pool_adapter_w24.process_w24 id accounts q.data = .ok (.Ok vec) ∧
    alloc.vec.Vec.deref vec = q.ret ∧
    VerifiedAt c id accounts q.data vec

/-- `InvokedOn` refines `V2.Compose.Invoked` by forgetting `(id, accounts)`. -/
theorem invoked_of_invokedOn {id : PK} {accounts : Slice AspisV2.solana_account_info.AccountInfo}
    {q : Query} {c : Call} (h : InvokedOn id accounts q c) : Invoked q c := by
  obtain ⟨vec, hrun, hret, hver⟩ := h
  exact ⟨id, accounts, vec, hrun, hret, hver⟩

/-- **Unconditional uniqueness on the executed CPI context**: any two calls sharing the
forwarded account slice `accounts` and query `q` are identical. -/
theorem invokedOn_unique {id₁ id₂ : PK} {accounts : Slice AspisV2.solana_account_info.AccountInfo}
    {q : Query} {c₁ c₂ : Call}
    (h₁ : InvokedOn id₁ accounts q c₁) (h₂ : InvokedOn id₂ accounts q c₂) :
    c₁ = c₂ := by
  obtain ⟨_, _, _, hv₁⟩ := h₁
  obtain ⟨_, _, _, hv₂⟩ := h₂
  exact verifiedAt_unique hv₁ hv₂

/-- **`TwoSliceAgreement` discharged from `AspisV2/Funs.lean` (`6449e344`)**: on any executed CPI
context `(id, accounts)` and any variable payment `q`, both unhashed slices (`live_tree_bytes`
and `proof`) and the full `Call` agree unconditionally. -/
theorem invokedOn_two_slices {id₁ id₂ : PK}
    {accounts : Slice AspisV2.solana_account_info.AccountInfo}
    {q : Query} {c₁ c₂ : Call}
    (h₁ : InvokedOn id₁ accounts q c₁) (h₂ : InvokedOn id₂ accounts q c₂) :
    c₁.slices.live_tree_bytes = c₂.slices.live_tree_bytes ∧
    V2.Refine.bytes c₁.proof.val = V2.Refine.bytes c₂.proof.val ∧
    c₁ = c₂ := by
  have heq := invokedOn_unique h₁ h₂
  subst heq
  exact ⟨rfl, rfl, rfl⟩

/-- `V2.Funds10.AcceptedW24` exposing the concrete verifier program ID `id` and forwarded
7-account slice `accounts` already witnessed by `DispatchLinkW24` and `Forwarded a layout accounts`. -/
def AcceptedW24On (p : PK) (q : Query) (id : PK)
    (accounts : Slice AspisV2.solana_account_info.AccountInfo) : Prop :=
  ∃ a ix n req master lane nf m layout verifier vec bytes root idx withdrawal,
    processor.process_instruction p a ix = .ok (.Ok ()) ∧
    AspisV2Pool.aspis_statement.pool_v1.f5w24_types.TERMINAL_REQUEST_24_BYTES = .ok n ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      ix { «end» := n } = .ok q.data ∧
    AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.decode q.data =
      .ok (.Ok req) ∧
    AspisV2Pool.pair_forest_w24.decode_and_validate_inputs_w24 p a req = .ok (.Ok (master, lane)) ∧
    AspisV2Pool.aspis_statement.pool_v1.f5w24_types.PaymentPublic24.nullifier req.payment = .ok nf ∧
    AspisV2Pool.aspis_statement.poseidon24.encode_digest24_canonical nf = .ok q.serial ∧
    Slice.index_usize a 0#usize = .ok m ∧ m.key = q.master ∧
    TerminalVerifierCpiReturn24 a q.data layout q.ret ∧
    Slice.index_usize a layout.verifier_index = .ok verifier ∧
    verifier.key = id ∧
    Forwarded a layout accounts ∧
    AspisV2.r1_pool_adapter_w24.process_w24 id accounts q.data = .ok (.Ok vec) ∧
    AspisV2.set_return_data_v1 (alloc.vec.Vec.deref vec) = .ok () ∧
    Verified id accounts q.data vec ∧ alloc.vec.Vec.deref vec = q.ret ∧
    AspisV2Pool.pair_forest_w24.verify_return_data_w24 req q.master lane q.ret =
      .ok (.Ok (bytes, root, idx)) ∧
    AspisV2Pool.pair_forest_w24.is_withdrawal_24 req.payment = .ok withdrawal ∧
    (∃ hints native rent,
      AspisV2Pool.pair_forest_w24.plan_custody_transfers_w24 p a m master req layout.token_start
        hints native rent = .ok (.Ok (q.withdrawal, q.fee))) ∧
    AspisV2Pool.pair_forest_w24.settle_custody_w24 a m layout.token_start withdrawal
      q.withdrawal q.fee = .ok (.Ok ())

/-- Exact equivalence: `AcceptedW24` is the existential projection of `AcceptedW24On`. -/
theorem acceptedW24_iff_exists_on {p : PK} {q : Query} :
    AcceptedW24 p q ↔ ∃ id accounts, AcceptedW24On p q id accounts := by
  constructor
  · rintro ⟨a, ix, n, req, master, lane, nf, m, layout, verifier, accounts, vec,
      bytes, root, idx, withdrawal, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
    exact ⟨verifier.key, accounts, a, ix, n, req, master, lane, nf, m, layout, verifier, vec,
      bytes, root, idx, withdrawal, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      h11, rfl, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
  · rintro ⟨id, accounts, a, ix, n, req, master, lane, nf, m, layout, verifier, vec,
      bytes, root, idx, withdrawal, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      h11, hid, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
    subst hid
    exact ⟨a, ix, n, req, master, lane, nf, m, layout, verifier, accounts, vec,
      bytes, root, idx, withdrawal, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩

theorem acceptedW24_of_acceptedW24On {p : PK} {q : Query} {id : PK}
    {accounts : Slice AspisV2.solana_account_info.AccountInfo}
    (h : AcceptedW24On p q id accounts) : AcceptedW24 p q :=
  acceptedW24_iff_exists_on.mpr ⟨id, accounts, h⟩

/-- Every `AcceptedW24On` yields a concrete `InvokedOn` call with `c.actual`. -/
theorem invokedOn_of_acceptedOn {p : PK} {q : Query} {id : PK}
    {accounts : Slice AspisV2.solana_account_info.AccountInfo}
    (ok : AcceptedW24On p q id accounts) :
    ∃ c, InvokedOn id accounts q c ∧ c.actual := by
  rcases ok with ⟨_, _, _, _, _, _, _, _, _, _, vec, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, hrun, _, hver, hret, _, _, _, _⟩
  obtain ⟨c, hc, ha⟩ := call_of_verified hver
  exact ⟨c, ⟨vec, hrun, hret, hc⟩, ha⟩

/-- Every `AcceptedW24On` determines a UNIQUE `Call` on `(id, accounts, q)`, which is actual
and also satisfies `Invoked q c`. -/
theorem invokedOn_unique_of_acceptedOn {p : PK} {q : Query} {id : PK}
    {accounts : Slice AspisV2.solana_account_info.AccountInfo}
    (ok : AcceptedW24On p q id accounts) :
    ∃! c, InvokedOn id accounts q c := by
  obtain ⟨c, hc, _⟩ := invokedOn_of_acceptedOn ok
  exact ⟨c, hc, fun c' hc' => invokedOn_unique hc' hc⟩

/-! ## 4. Visible-Trace Sublist Transport for `Call.logged` -/

private theorem trace_mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α]
    {z : List (α × β)} {k : α} {d : β} (h : z.lookup k = some d) : (k, d) ∈ z := by
  induction z with
  | nil => simp [List.lookup] at h
  | cons p xs ih =>
    rcases p with ⟨k', d'⟩
    simp only [List.lookup] at h
    by_cases hk : k = k'
    · subst hk
      simp only [beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · have hbf : (k == k') = false := beq_eq_false_iff_ne.mpr hk
      rw [hbf] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem trace_lookup_eq_some_of_mem_consistent {α β : Type} [BEq α] [LawfulBEq α]
    {z : List (α × β)} (hcons : ∀ k d₁ d₂, (k, d₁) ∈ z → (k, d₂) ∈ z → d₁ = d₂)
    {k : α} {d : β} (hmem : (k, d) ∈ z) : z.lookup k = some d := by
  induction z with
  | nil => cases hmem
  | cons p xs ih =>
    rcases p with ⟨k', d'⟩
    simp only [List.lookup]
    by_cases hk : k = k'
    · subst hk
      simp only [beq_self_eq_true, Option.some.injEq]
      exact hcons k d' d List.mem_cons_self hmem
    · have hbf : (k == k') = false := beq_eq_false_iff_ne.mpr hk
      rw [hbf]
      rcases List.mem_cons.mp hmem with h0 | htl
      · exact False.elim (hk (Prod.mk.inj h0).1)
      · exact ih (fun k₀ d₁ d₂ h1 h2 => hcons k₀ d₁ d₂ (List.mem_cons_of_mem _ h1)
          (List.mem_cons_of_mem _ h2)) htl

/-- If `z₁` is a sublist of a consistent trace `z₂` and every SHA-256 call of `c` is logged
in `z₁`, then every SHA-256 call of `c` is also logged in `z₂`. -/
theorem call_logged_of_sublist {c : Call} {z₁ z₂ : Trace}
    (hsub : z₁.Sublist z₂)
    (hcons : ∀ k d₁ d₂, (k, d₁) ∈ z₂ → (k, d₂) ∈ z₂ → d₁ = d₂)
    (hlog : c.logged z₁) : c.logged z₂ := by
  obtain ⟨H, hsha, hag⟩ := hlog
  refine ⟨H, hsha, fun p hp => ?_⟩
  have h1 := hag p hp
  have hsys : V2.Refine.syscall p = Result.ok (H (V2.Refine.keyBytes p)) := hsha p
  rw [hsys] at h1 ⊢
  unfold V2.Refine.Fwd8.recordedHandler at h1 ⊢
  cases hlu : z₁.lookup (V2.Refine.keyBytes p) with
  | none =>
    rw [hlu] at h1
    simp at h1
  | some d =>
    rw [hlu] at h1
    have hmem₁ : (V2.Refine.keyBytes p, d) ∈ z₁ := trace_mem_of_lookup_eq_some hlu
    have hmem₂ : (V2.Refine.keyBytes p, d) ∈ z₂ := hsub.subset hmem₁
    have hlu₂ : z₂.lookup (V2.Refine.keyBytes p) = some d :=
      trace_lookup_eq_some_of_mem_consistent hcons hmem₂
    rw [hlu₂]
    exact h1

/-! ## 5. Narrowed Physical Runtime Bundles (`PhysicalRuntimeOn`, `VisibleRuntimeOn`) -/

section Runtime

variable {R I V : Type} {h m Q k : ℕ} {lmeter : V2.Funds11.LedgerMeter}

/-- Concrete CPI-context map assigning each `(sample, settled spend)` its executed verifier
program ID and forwarded 7-account slice. -/
abbrev CpiMap (R : Type) (h Q : ℕ) :=
  Sample R h Q → Query → PK × Slice AspisV2.solana_account_info.AccountInfo

/-- Physical runtime premise bundle narrowed to the concrete executed CPI context `cpi s q`
for each settled spend `q ∈ E.spends s`, removing the over-broad existential quantifier
`∀ c, Invoked q c` that forced `TwoSliceAgreement`. -/
structure PhysicalRuntimeOn (E : Experiment R I V h m Q k)
    (spec : VaultCustodySpec E.pool.pid) (cpi : CpiMap R h Q) : Prop where
  vaultEq : E.pool.vault = spec.toVault
  valid : spec.valid
  inv0 : ∀ s, spec.invariant (E.run s).initial
  sdk : AdoptedV1SdkRows24 E.pool.pid E.pool.sys E.pool.cb E.pool.rb E.pool.cl
  alloc : V2.Refine.Rev.VerifierAllocations
  history : ∀ s, PhysicalHistoryW24 E.pool.pid E.pool.sys spec E.pool.cb E.pool.cl
    (E.run s).initial (E.run s).final (E.run s).events
  /-- Each settled spend's Pool execution ran `DispatchLinkW24` with `cpi s q`. -/
  acceptedOn : ∀ s q, q ∈ E.spends s →
    AcceptedW24On E.pool.pid q (cpi s q).1 (cpi s q).2
  /-- Replay applies ONLY to the unique `Call` of the executed CPI context `cpi s q`. -/
  replayOn : ∀ s q, q ∈ E.spends s → ∀ c,
    InvokedOn (cpi s q).1 (cpi s q).2 q c → c.actual →
    ∃ i, E.matchesCall s c i ∧ c.logged (E.trace s)

/-- Executed-CPI authorisation predicate: identical to `E.authorised s q i` except that
the call `c` is pinned to the concrete executed CPI context `cpi s q` rather than an
arbitrary existential witness sharing only `(q.data, q.ret)`. -/
def authorisedOn (E : Experiment R I V h m Q k) (cpi : CpiMap R h Q)
    (s : Sample R h Q) (q : Query) (i : Fin k) : Prop :=
  q ∈ E.spends s ∧ AcceptedW24On E.pool.pid q (cpi s q).1 (cpi s q).2 ∧
    ∃ c, InvokedOn (cpi s q).1 (cpi s q).2 q c ∧ c.actual ∧
      E.matchesCall s c i ∧ c.recorded (E.trace s)

/-- `authorisedOn` directly implies `E.authorised`. -/
theorem authorised_of_authorisedOn {E : Experiment R I V h m Q k} {cpi : CpiMap R h Q}
    {s : Sample R h Q} {q : Query} {i : Fin k}
    (h : authorisedOn E cpi s q i) : E.authorised s q i := by
  obtain ⟨hmem, hacc, c, hinv, hact, hmt, hrec⟩ := h
  exact ⟨hmem, acceptedW24_of_acceptedW24On hacc, c, invoked_of_invokedOn hinv, hact, hmt, hrec⟩

/-- Executed-CPI redirect event: a fresh settled spend authorised on its executed CPI
context `cpi s q` whose adaptively chosen payment matches the protected target nullifier. -/
def redirectOn (E : Experiment R I V h m Q k) (cpi : CpiMap R h Q)
    (s : Sample R h Q) : Prop :=
  ∃ q i, authorisedOn E cpi s q i ∧
    Live.fresh (E.plan s.2.1).family (projectView (E.out s)) (E.offer s i) ∧
    (E.offer s i).pay.nullifier = (publish E.schedule s.2.1).serial E.target

/-- `PhysicalRuntimeOn` is strictly weaker than `funds11.PhysicalRuntime` (every
`PhysicalRuntime` induces a `cpi` map and `PhysicalRuntimeOn`, while `PhysicalRuntimeOn`
never requires `TwoSliceAgreement` across unrelated account slices). -/
theorem PhysicalRuntimeOn.ofPhysicalRuntime {E : Experiment R I V h m Q k}
    {spec : VaultCustodySpec E.pool.pid} (rt : PhysicalRuntime E spec) :
    ∃ cpi : CpiMap R h Q, PhysicalRuntimeOn E spec cpi := by
  have hex : ∀ s q, q ∈ E.spends s → ∃ id accounts, AcceptedW24On E.pool.pid q id accounts := by
    intro s q hq
    exact acceptedW24_iff_exists_on.mp
      ((physical_custody_w24 rt.sdk rt.valid (rt.inv0 s) (rt.history s)).authorisation q hq)
  let emptySlice : Slice AspisV2.solana_account_info.AccountInfo :=
    Slice.from [] (by simp)
  let cpi : CpiMap R h Q :=
    fun s q =>
      if hq : q ∈ E.spends s then
        (Classical.choose (hex s q hq), Classical.choose (Classical.choose_spec (hex s q hq)))
      else
        (E.pool.pid, emptySlice)
  refine ⟨cpi,
    { vaultEq := rt.vaultEq
      valid := rt.valid
      inv0 := rt.inv0
      sdk := rt.sdk
      alloc := rt.alloc
      history := rt.history
      acceptedOn := fun s q hq => by
        dsimp only [cpi]
        rw [dite_eq_left hq]
        exact Classical.choose_spec (Classical.choose_spec (hex s q hq))
      replayOn := fun s q hq c hinv hact =>
        rt.replay s q hq c (invoked_of_invokedOn hinv) hact }⟩

theorem PhysicalRuntimeOn.authorisedOn_of_spend {E : Experiment R I V h m Q k}
    {spec : VaultCustodySpec E.pool.pid} {cpi : CpiMap R h Q}
    (rt : PhysicalRuntimeOn E spec cpi) (s : Sample R h Q) (q : Query)
    (mem : q ∈ E.spends s) : ∃ i, authorisedOn E cpi s q i := by
  have okOn := rt.acceptedOn s q mem
  obtain ⟨c, invOn, actual⟩ := invokedOn_of_acceptedOn okOn
  obtain ⟨i, mt, logged⟩ := rt.replayOn s q mem c invOn actual
  exact ⟨i, mem, okOn, c, invOn, actual, mt, Call.recorded_of_actual actual logged⟩

theorem PhysicalRuntimeOn.authorised_of_spend {E : Experiment R I V h m Q k}
    {spec : VaultCustodySpec E.pool.pid} {cpi : CpiMap R h Q}
    (rt : PhysicalRuntimeOn E spec cpi) (s : Sample R h Q) (q : Query)
    (mem : q ∈ E.spends s) : ∃ i, E.authorised s q i := by
  obtain ⟨i, h⟩ := rt.authorisedOn_of_spend s q mem
  exact ⟨i, authorised_of_authorisedOn h⟩

theorem PhysicalRuntimeOn.extract_of_authorised {E : Experiment R I V h m Q k}
    {spec : VaultCustodySpec E.pool.pid} {cpi : CpiMap R h Q}
    (vf : VerifierRefinesModel5) (rt : PhysicalRuntimeOn E spec cpi)
    {s : Sample R h Q} {q : Query} {i : Fin k}
    (auth : E.authorised s q i) (ok : ¬ E.missed s) :
    ∃ w, E.extracted s i w := by
  obtain ⟨_, _, c, _, _, ⟨caller, bytes, valid⟩, accepted⟩ := auth
  have clean := Classical.not_not.mp ok
  have model := (vf (b := c.proof) (s := ()) rt.alloc caller (hygiene clean)).mp accepted
  rw [bytes] at model
  exact recover clean valid model

theorem PhysicalRuntimeOn.not_starkFailure_of_not_missed {E : Experiment R I V h m Q k}
    {spec : VaultCustodySpec E.pool.pid} {cpi : CpiMap R h Q}
    (vf : VerifierRefinesModel5) (rt : PhysicalRuntimeOn E spec cpi)
    {s : Sample R h Q} (ok : ¬ E.missed s) : ¬ E.starkFailure s := by
  rintro ⟨q, mem, fail⟩
  obtain ⟨i, auth⟩ := rt.authorised_of_spend s q mem
  obtain ⟨w, ext⟩ := rt.extract_of_authorised vf auth ok
  exact fail ⟨i, w, auth, ext⟩

theorem PhysicalRuntimeOn.sound {E : Experiment R I V h m Q k}
    {spec : VaultCustodySpec E.pool.pid} {cpi : CpiMap R h Q}
    (vf : VerifierRefinesModel5) (rt : PhysicalRuntimeOn E spec cpi) :
    mass E.law E.starkFailure ≤ starkTerm Q k + shaTerm Q := by
  refine le_trans (V2.SimSound.yes_pure_decide_le E.law E.starkFailure E.missed ?_) E.missed_le
  intro s hFail
  by_contra hClean
  exact rt.not_starkFailure_of_not_missed vf hClean hFail

theorem PhysicalRuntimeOn.chronoFailure_mass_le (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid} {cpi : CpiMap R h Q}
    {masterKey : PK}
    {events : Sample R h Q → List LedgerEvent24}
    {offers : Sample R h Q → Nat → Option (Fin k)}
    {external allowance : ℕ}
    (vf : VerifierRefinesModel5)
    (rt : PhysicalRuntimeOn E spec cpi)
    (ctx : OrderedNoteContext lmeter E spec masterKey events offers external allowance) :
    mass E.law (chronoFailure E spec events offers) ≤
      starkTerm Q k + shaTerm Q + epsP2Coll24Real (external + allowance) := by
  have sub : ∀ s, chronoFailure E spec events offers s →
      E.missed s ∨ SeqPoseidon2Break24 modelPoseidon24Ops (events s) (derivedExtW E s (offers s)) := by
    intro s hFail
    by_contra hNeither
    push Not at hNeither
    obtain ⟨hNotMiss, hNoBreak⟩ := hNeither
    obtain ⟨lanes, cks, hAuthHist⟩ := ctx.authHistory s
    have hCons := ordered_utxo_and_vault_conservation_of_authenticated rt.sdk rt.valid (rt.inv0 s)
      hAuthHist (fun _ _ _ hAuth => rt.extract_of_authorised vf hAuth hNotMiss) hNoBreak
    apply hFail
    unfold chronoLedgerSafe
    rw [rt.vaultEq]
    exact hCons
  have hUnion := splitMass E.law (chronoFailure E spec events offers)
    E.missed (fun s => SeqPoseidon2Break24 modelPoseidon24Ops (events s) (derivedExtW E s (offers s))) sub
  have hP2 := seqPoseidon2Break24_mass_le_game ctx.chargeLe ctx.poseidon2 ctx.paid
  linarith only [hUnion, E.missed_le, hP2]

theorem PhysicalRuntimeOn.chronoFailure_mass_le_level (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid} {cpi : CpiMap R h Q}
    {masterKey : PK}
    {events : Sample R h Q → List LedgerEvent24}
    {offers : Sample R h Q → Nat → Option (Fin k)}
    {external allowance : ℕ}
    (vf : VerifierRefinesModel5)
    (rt : PhysicalRuntimeOn E spec cpi)
    (ctx : OrderedNoteContext lmeter E spec masterKey events offers external allowance)
    (hBudget : external + allowance ≤ 2 ^ 128) :
    mass E.law (chronoFailure E spec events offers) ≤
      starkTerm Q k + shaTerm Q + level (external + allowance) :=
  (PhysicalRuntimeOn.chronoFailure_mass_le E vf rt ctx).trans
    (add_le_add le_rfl (epsP2Coll24Real_le_level hBudget).2)

/-- Visible-trace specialization of `PhysicalRuntimeOn` used by `v2_theoremB6_pin5`: the
unique `Call` of the executed CPI context `cpi s q` has its verifier SHA-256 calls recorded
in the public visible trace `(E.out s).1` (which automatically implies logging in `E.trace s`
under `C.asks : (E.out s).1.Sublist (E.trace s)`). -/
structure VisibleRuntimeOn (E : Experiment R I V h m Q k)
    (spec : VaultCustodySpec E.pool.pid) (cpi : CpiMap R h Q) : Prop where
  vaultEq : E.pool.vault = spec.toVault
  valid : spec.valid
  inv0 : ∀ s, spec.invariant (E.run s).initial
  sdk : AdoptedV1SdkRows24 E.pool.pid E.pool.sys E.pool.cb E.pool.rb E.pool.cl
  alloc : V2.Refine.Rev.VerifierAllocations
  history : ∀ s, PhysicalHistoryW24 E.pool.pid E.pool.sys spec E.pool.cb E.pool.cl
    (E.run s).initial (E.run s).final (E.run s).events
  acceptedOn : ∀ s q, q ∈ E.spends s →
    AcceptedW24On E.pool.pid q (cpi s q).1 (cpi s q).2
  /-- The unique `Call` of the executed CPI context matches an offer `i` and has all of its
  verifier SHA-256 calls recorded in the visible trace `(E.out s).1`. -/
  replayVisible : ∀ s q, q ∈ E.spends s → ∀ c,
    InvokedOn (cpi s q).1 (cpi s q).2 q c → c.actual →
    ∃ i, E.matchesCall s c i ∧ c.logged (E.out s).1

/-- Under `C.asks : (E.out s).1.Sublist (E.trace s)`, every `VisibleRuntimeOn` lifts directly
into `PhysicalRuntimeOn`. -/
theorem VisibleRuntimeOn.toPhysicalRuntimeOn {E : Experiment R I V h m Q k}
    {spec : VaultCustodySpec E.pool.pid} {cpi : CpiMap R h Q}
    (rt : VisibleRuntimeOn E spec cpi)
    (hAsks : ∀ s, (E.out s).1.Sublist (E.trace s)) :
    PhysicalRuntimeOn E spec cpi where
  vaultEq := rt.vaultEq
  valid := rt.valid
  inv0 := rt.inv0
  sdk := rt.sdk
  alloc := rt.alloc
  history := rt.history
  acceptedOn := rt.acceptedOn
  replayOn := fun s q hq c hinv hact => by
    obtain ⟨i, hmt, hlog⟩ := rt.replayVisible s q hq c hinv hact
    exact ⟨i, hmt, call_logged_of_sublist (hAsks s) (byteRun_consistent _ _ _) hlog⟩

/-- Under `VisibleRuntimeOn`, any `authorisedOn E cpi s q i` automatically has its call `c`
recorded on the visible trace `(E.out s).1` (by uniqueness of `InvokedOn`, requiring no extra
premise). -/
theorem VisibleRuntimeOn.visible_recorded_of_authorisedOn {E : Experiment R I V h m Q k}
    {spec : VaultCustodySpec E.pool.pid} {cpi : CpiMap R h Q}
    (rt : VisibleRuntimeOn E spec cpi) {s : Sample R h Q} {q : Query} {i : Fin k}
    (auth : authorisedOn E cpi s q i) :
    ∃ c, E.matchesCall s c i ∧ c.recorded (E.out s).1 := by
  obtain ⟨hmem, _, c, hinv, hact, hmt, _⟩ := auth
  obtain ⟨_, _, hlog⟩ := rt.replayVisible s q hmem c hinv hact
  exact ⟨c, hmt, Call.recorded_of_actual hact hlog⟩

/-! ## 6. Discharging `replayOn` and `replayVisible` via Canonical Offer Extraction and `ExecutedExperiment` -/

/-- Pool-accepted spend whose unique executed verifier CPI call on `(id, accounts)` evaluates
its SHA-256 calls against the experiment's shared random-oracle trace `z` (`c.recorded z`).
Requires NO `E.offer`, NO `E.matchesCall`, NO `replayOn`, and NO `replayVisible`. -/
def AcceptedW24OnRO (p : PK) (q : Query) (id : PK)
    (accounts : Slice AspisV2.solana_account_info.AccountInfo) (z : Trace) : Prop :=
  AcceptedW24On p q id accounts ∧
  ∀ c, InvokedOn id accounts q c → c.recorded z

/-- Every `AcceptedW24On` whose executed call is logged in `z` satisfies `AcceptedW24OnRO`. -/
theorem acceptedW24OnRO_of_logged {p : PK} {q : Query} {id : PK}
    {accounts : Slice AspisV2.solana_account_info.AccountInfo} {z : Trace}
    (hAcc : AcceptedW24On p q id accounts)
    (hLog : ∀ c, InvokedOn id accounts q c → c.actual → c.logged z) :
    AcceptedW24OnRO p q id accounts z := by
  refine ⟨hAcc, fun c hc => ?_⟩
  obtain ⟨c0, hc0, hact0⟩ := invokedOn_of_acceptedOn hAcc
  have heq : c = c0 := invokedOn_unique hc hc0
  subst heq
  exact Call.recorded_of_actual hact0 (hLog c hc hact0)

private theorem byteRun_traceConsistent (u : User) (Q : ℕ) (y : Words Q) :
    V2.Refine.Fwd8.TraceConsistent (byteRun u Q [] y) :=
  fun {_ _ _} h1 h2 => byteRun_consistent u Q y _ _ _ h1 h2

/-- Transport `AcceptedW24OnRO` along any trace sublist `z₁.Sublist z₂` of a consistent trace `z₂`. -/
theorem acceptedW24OnRO_of_sublist {p : PK} {q : Query} {id : PK}
    {accounts : Slice AspisV2.solana_account_info.AccountInfo} {z₁ z₂ : Trace}
    (hRO : AcceptedW24OnRO p q id accounts z₁)
    (hsub : z₁.Sublist z₂) (hcons : V2.Refine.Fwd8.TraceConsistent z₂) :
    AcceptedW24OnRO p q id accounts z₂ :=
  ⟨hRO.1, fun c hc => call_recorded_of_sublist hsub hcons (hRO.2 c hc)⟩

/-- From `AcceptedW24OnRO` on any consistent trace `z`, the unique executed verifier `Call`
canonically determines a valid `(payOfPub c.pub, envOfPub c.pub, offerOfCall c)` satisfying all
three conjuncts of `Experiment.matchesCall` directly from `AspisV2/Funs.lean` and
`AspisV2Pool/Funs.lean`, with ZERO `replayOn`, ZERO `replayVisible`, and unified V2-PIN-6
externals. -/
theorem canonical_offer_of_acceptedOnRO {p : PK} {q : Query} {id : PK}
    {accounts : Slice AspisV2.solana_account_info.AccountInfo} {z : Trace}
    (hRO : AcceptedW24OnRO p q id accounts z) (hcons : V2.Refine.Fwd8.TraceConsistent z) :
    ∃! c, InvokedOn id accounts q c ∧ c.actual ∧ c.recorded z ∧
      V2.Refine.Iff.CommonCaller c.pub (some c.slices) (payOfPub c.pub) (envOfPub c.pub) ∧
      V2.Refine.bytes c.proof.val = (offerOfCall c).proof ∧
      V2.Sound.IOP.Payment.validate (payOfPub c.pub) = some (payOfPub c.pub).toStatement := by
  obtain ⟨c, hinv, hact⟩ := invokedOn_of_acceptedOn hRO.1
  have hrec : c.recorded z := hRO.2 c hinv
  obtain ⟨hcom, hbytes, hval⟩ := canonical_offer_of_acceptedOn
    (acceptedW24_of_acceptedW24On hRO.1) hinv hcons hrec
  refine ⟨c, ⟨hinv, hact, hrec, hcom, hbytes, hval⟩, ?_⟩
  intro c' hc'
  exact invokedOn_unique hc'.1 hinv

/-- **Call-level `ExecutedPhysicalRuntime` (ZERO `replayOn`, ZERO `replayVisible`)**: replaces
`PhysicalRuntimeOn.acceptedOn` + `PhysicalRuntimeOn.replayOn` with the single RO-recorded
verifier execution condition `AcceptedW24OnRO` on `E.trace s`, for ANY `E : Experiment`. -/
structure ExecutedPhysicalRuntime (E : Experiment R I V h m Q k)
    (spec : VaultCustodySpec E.pool.pid) (cpi : CpiMap R h Q) : Prop where
  vaultEq : E.pool.vault = spec.toVault
  valid : spec.valid
  inv0 : ∀ s, spec.invariant (E.run s).initial
  sdk : AdoptedV1SdkRows24 E.pool.pid E.pool.sys E.pool.cb E.pool.rb E.pool.cl
  alloc : V2.Refine.Rev.VerifierAllocations
  history : ∀ s, PhysicalHistoryW24 E.pool.pid E.pool.sys spec E.pool.cb E.pool.cl
    (E.run s).initial (E.run s).final (E.run s).events
  /-- Each settled spend's Pool execution ran the verifier CPI against the shared random-oracle
  trace `E.trace s`. No `E.matchesCall` or `replayOn` premise is assumed. -/
  acceptedRO : ∀ s q, q ∈ E.spends s →
    AcceptedW24OnRO E.pool.pid q (cpi s q).1 (cpi s q).2 (E.trace s)

/-- Strict weakening: every `PhysicalRuntimeOn` immediately gives `ExecutedPhysicalRuntime`
by dropping `replayOn`'s harness-slot matching obligation. -/
theorem ExecutedPhysicalRuntime.ofPhysicalRuntimeOn {E : Experiment R I V h m Q k}
    {spec : VaultCustodySpec E.pool.pid} {cpi : CpiMap R h Q}
    (rt : PhysicalRuntimeOn E spec cpi) :
    ExecutedPhysicalRuntime E spec cpi where
  vaultEq := rt.vaultEq
  valid := rt.valid
  inv0 := rt.inv0
  sdk := rt.sdk
  alloc := rt.alloc
  history := rt.history
  acceptedRO := fun s q hq =>
    acceptedW24OnRO_of_logged (rt.acceptedOn s q hq)
      (fun c hinv hact => by
        obtain ⟨_, _, hlog⟩ := rt.replayOn s q hq c hinv hact
        exact hlog)

/-- Call-level authorisation on the executed CPI context `cpi s q` (independent of `E.offer`
and `Fin k`). -/
def authorisedCall (E : Experiment R I V h m Q k) (cpi : CpiMap R h Q)
    (s : Sample R h Q) (q : Query) (c : Call) : Prop :=
  q ∈ E.spends s ∧ AcceptedW24On E.pool.pid q (cpi s q).1 (cpi s q).2 ∧
    InvokedOn (cpi s q).1 (cpi s q).2 q c ∧ c.actual ∧ c.recorded (E.trace s)

/-- Call-level D1 spend-witness extraction for the canonical payment `(payOfPub c.pub, envOfPub c.pub)`
and proof bytes `(offerOfCall c).proof` derived directly from the executed verifier call `c`. -/
def extractedCall (E : Experiment R I V h m Q k) (s : Sample R h Q) (c : Call)
    (w : V2.Sound.IOP.Witness V2.Sound.M) : Prop :=
  Extracts (payOfPub c.pub) (envOfPub c.pub) Q (E.trace s) (offerOfCall c).proof w

/-- Call-level STARK soundness failure event (independent of `replayOn` and `E.offer`). -/
def starkFailureCall (E : Experiment R I V h m Q k) (cpi : CpiMap R h Q)
    (s : Sample R h Q) : Prop :=
  ∃ q ∈ E.spends s, ¬ ∃ c w, authorisedCall E cpi s q c ∧ extractedCall E s c w

theorem ExecutedPhysicalRuntime.authorisedCall_unique_of_spend {E : Experiment R I V h m Q k}
    {spec : VaultCustodySpec E.pool.pid} {cpi : CpiMap R h Q}
    (rt : ExecutedPhysicalRuntime E spec cpi) (s : Sample R h Q) (q : Query)
    (mem : q ∈ E.spends s) : ∃! c, authorisedCall E cpi s q c := by
  have hRO := rt.acceptedRO s q mem
  obtain ⟨c, hinv, hact⟩ := invokedOn_of_acceptedOn hRO.1
  refine ⟨c, ⟨mem, hRO.1, hinv, hact, hRO.2 c hinv⟩, ?_⟩
  intro c' hc'
  exact invokedOn_unique hc'.2.2.1 hinv

theorem ExecutedPhysicalRuntime.extract_of_authorisedCall {E : Experiment R I V h m Q k}
    {spec : VaultCustodySpec E.pool.pid} {cpi : CpiMap R h Q}
    (vf : VerifierRefinesModel5) (rt : ExecutedPhysicalRuntime E spec cpi)
    {s : Sample R h Q} {q : Query} {c : Call}
    (auth : authorisedCall E cpi s q c) (ok : ¬ E.missed s) :
    ∃ w, extractedCall E s c w := by
  obtain ⟨_, hAcc, hinv, _, hrec⟩ := auth
  obtain ⟨hcom, hbytes, hval⟩ := canonical_offer_of_acceptedOn
    (acceptedW24_of_acceptedW24On hAcc) hinv (byteRun_traceConsistent _ _ _) hrec
  have clean := Classical.not_not.mp ok
  have model := (vf (b := c.proof) (s := ()) rt.alloc hcom (hygiene clean)).mp hrec
  rw [hbytes] at model
  exact recover clean hval model

theorem ExecutedPhysicalRuntime.sound_call {E : Experiment R I V h m Q k}
    {spec : VaultCustodySpec E.pool.pid} {cpi : CpiMap R h Q}
    (vf : VerifierRefinesModel5) (rt : ExecutedPhysicalRuntime E spec cpi) :
    mass E.law (starkFailureCall E cpi) ≤ starkTerm Q k + shaTerm Q := by
  refine le_trans (V2.SimSound.yes_pure_decide_le E.law (starkFailureCall E cpi) E.missed ?_) E.missed_le
  rintro s ⟨q, mem, fail⟩ clean
  obtain ⟨c, auth, _⟩ := rt.authorisedCall_unique_of_spend s q mem
  obtain ⟨w, ext⟩ := rt.extract_of_authorisedCall vf auth (fun bad => bad clean)
  exact fail ⟨c, w, auth, ext⟩

/-- **Restated Experiment (`ExecutedExperiment`)**: identical to `V2.Compose.Experiment` except
that the adversary's `k` submission slots submit optional concrete executed verifier calls
`submittedCalls : Public h m → View I → Fin k → Option Call` (with an unconstrained
`fallbackOffer` for unexecuted slots), deriving the model `Offer` of every executed slot
canonically as `offerOfCall c`. Thus `matchesCall` holds BY CONSTRUCTION from the verifier CPI
semantics (`canonical_offer_of_acceptedOn`), eliminating `replayOn` and `replayVisible` without
restricting the adversary (proved in `executedGame_of_visibleRuntimeOn`). -/
structure ExecutedExperiment (R I V : Type) (h m Q k : ℕ) where
  coins : PMF R
  schedule : Schedule h m
  family : Public h m → I → PublicPayment
  client : Public h m → Client I V Npriv Qpriv
  submittedCalls : Public h m → View I → Fin k → Option Call
  fallbackOffer : Public h m → View I → Fin k → Offer
  queries : R → Keys h → User
  observe : R → Keys h → Trace → Live.CampaignOut I V
  pool : Pool
  execution : Live.CampaignOut I V → Execution
  target : Fin m

def ExecutedExperiment.build (G : ExecutedExperiment R I V h m Q k) (pub : Public h m) :
    Live.Plan I V Npriv Qpriv k where
  family := G.family pub
  client := G.client pub
  submit := fun v i =>
    match G.submittedCalls pub v i with
    | some c => offerOfCall c
    | none => G.fallbackOffer pub v i

def ExecutedExperiment.toExperiment (G : ExecutedExperiment R I V h m Q k) :
    Experiment R I V h m Q k where
  coins := G.coins
  schedule := G.schedule
  build := G.build
  queries := G.queries
  observe := G.observe
  pool := G.pool
  execution := G.execution
  target := G.target

/-- **Visible-trace runtime for `ExecutedExperiment` (ZERO `replayVisible`, ZERO `replayOn`)**:
each settled spend `q ∈ G.toExperiment.spends s` ran the verifier CPI against the public RO
trace `(G.toExperiment.out s).1`, and its executed verifier call `c` is one of the `k` calls
submitted by the adversary in `G.submittedCalls`. Both `matchesCall` and `c.recorded` on
`(G.toExperiment.out s).1` and `G.toExperiment.trace s` are PROVED as theorems. -/
structure ExecutedVisibleRuntime (G : ExecutedExperiment R I V h m Q k)
    (spec : VaultCustodySpec G.pool.pid) (cpi : CpiMap R h Q) : Prop where
  vaultEq : G.pool.vault = spec.toVault
  valid : spec.valid
  inv0 : ∀ s, spec.invariant (G.toExperiment.run s).initial
  sdk : AdoptedV1SdkRows24 G.pool.pid G.pool.sys G.pool.cb G.pool.rb G.pool.cl
  alloc : V2.Refine.Rev.VerifierAllocations
  history : ∀ s, PhysicalHistoryW24 G.pool.pid G.pool.sys spec G.pool.cb G.pool.cl
    (G.toExperiment.run s).initial (G.toExperiment.run s).final (G.toExperiment.run s).events
  /-- Each settled spend's executed verifier CPI ran against the adversary's public RO trace
  `(G.toExperiment.out s).1`. -/
  acceptedVisibleRO : ∀ s q, q ∈ G.toExperiment.spends s →
    AcceptedW24OnRO G.pool.pid q (cpi s q).1 (cpi s q).2 (G.toExperiment.out s).1
  /-- Each settled spend's executed verifier call `c` was submitted in some adversary slot `i`. -/
  submittedOfSpend : ∀ s q, q ∈ G.toExperiment.spends s →
    ∃ i c, InvokedOn (cpi s q).1 (cpi s q).2 q c ∧
      G.submittedCalls (publish G.schedule s.2.1) (projectView (G.toExperiment.out s)) i = some c

/-- Under `C.asks : (out s).1.Sublist (trace s)`, every `ExecutedVisibleRuntime` yields
`ExecutedPhysicalRuntime` via `call_recorded_of_sublist` (no `replayOn`). -/
theorem ExecutedVisibleRuntime.toExecutedPhysicalRuntime {G : ExecutedExperiment R I V h m Q k}
    {spec : VaultCustodySpec G.pool.pid} {cpi : CpiMap R h Q}
    (rt : ExecutedVisibleRuntime G spec cpi)
    (hAsks : ∀ s, (G.toExperiment.out s).1.Sublist (G.toExperiment.trace s)) :
    ExecutedPhysicalRuntime G.toExperiment spec cpi where
  vaultEq := rt.vaultEq
  valid := rt.valid
  inv0 := rt.inv0
  sdk := rt.sdk
  alloc := rt.alloc
  history := rt.history
  acceptedRO := fun s q hq =>
    acceptedW24OnRO_of_sublist (rt.acceptedVisibleRO s q hq) (hAsks s) (byteRun_traceConsistent _ _ _)

/-- **Derived `matchesCall` theorem (ZERO `replayVisible`, ZERO `replayOn`)**: for any settled
spend `q` in an `ExecutedExperiment` with `ExecutedVisibleRuntime`, the unique executed verifier
call `c` automatically satisfies `G.toExperiment.matchesCall s c i` and `c.recorded` on both
the visible trace `(G.toExperiment.out s).1` and the full trace `G.toExperiment.trace s`. -/
theorem ExecutedVisibleRuntime.matchesCall_and_recorded_of_spend
    {G : ExecutedExperiment R I V h m Q k}
    {spec : VaultCustodySpec G.pool.pid} {cpi : CpiMap R h Q}
    (rt : ExecutedVisibleRuntime G spec cpi)
    (hAsks : ∀ s, (G.toExperiment.out s).1.Sublist (G.toExperiment.trace s))
    {s : Sample R h Q} {q : Query} (hq : q ∈ G.toExperiment.spends s)
    {c : Call} (hinv : InvokedOn (cpi s q).1 (cpi s q).2 q c) :
    ∃ i, G.toExperiment.matchesCall s c i ∧
      c.recorded (G.toExperiment.out s).1 ∧
      c.recorded (G.toExperiment.trace s) := by
  have hROvis := rt.acceptedVisibleRO s q hq
  have hROtr := acceptedW24OnRO_of_sublist hROvis (hAsks s) (byteRun_traceConsistent _ _ _)
  obtain ⟨i, c', hinv', hsub⟩ := rt.submittedOfSpend s q hq
  have hcEq : c' = c := invokedOn_unique hinv' hinv
  subst c'
  have hrecVis : c.recorded (G.toExperiment.out s).1 := hROvis.2 c hinv
  have hrecTr : c.recorded (G.toExperiment.trace s) := hROtr.2 c hinv
  obtain ⟨hcom, hbytes, hval⟩ := canonical_offer_of_acceptedOn
    (acceptedW24_of_acceptedW24On hROvis.1) hinv (byteRun_traceConsistent _ _ _) hrecTr
  refine ⟨i, ?_, hrecVis, hrecTr⟩
  have hOff : G.toExperiment.offer s i = offerOfCall c := by
    change (match G.submittedCalls (publish G.schedule s.2.1) (projectView (G.toExperiment.out s)) i with
      | some c => offerOfCall c
      | none => G.fallbackOffer (publish G.schedule s.2.1) (projectView (G.toExperiment.out s)) i) = _
    rw [hsub]
  unfold Experiment.matchesCall
  rw [hOff]
  exact ⟨hcom, hbytes, hval⟩

/-- Derived `authorisedOn` for `ExecutedVisibleRuntime` (ZERO `replayVisible`, ZERO `replayOn`). -/
theorem ExecutedVisibleRuntime.authorisedOn_of_spend {G : ExecutedExperiment R I V h m Q k}
    {spec : VaultCustodySpec G.pool.pid} {cpi : CpiMap R h Q}
    (rt : ExecutedVisibleRuntime G spec cpi)
    (hAsks : ∀ s, (G.toExperiment.out s).1.Sublist (G.toExperiment.trace s))
    (s : Sample R h Q) (q : Query) (hq : q ∈ G.toExperiment.spends s) :
    ∃ i, authorisedOn G.toExperiment cpi s q i := by
  have hROvis := rt.acceptedVisibleRO s q hq
  obtain ⟨c, hinv, hact⟩ := invokedOn_of_acceptedOn hROvis.1
  obtain ⟨i, hmt, _, hrecTr⟩ := rt.matchesCall_and_recorded_of_spend hAsks hq hinv
  exact ⟨i, hq, hROvis.1, c, hinv, hact, hmt, hrecTr⟩

theorem ExecutedVisibleRuntime.authorised_of_spend {G : ExecutedExperiment R I V h m Q k}
    {spec : VaultCustodySpec G.pool.pid} {cpi : CpiMap R h Q}
    (rt : ExecutedVisibleRuntime G spec cpi)
    (hAsks : ∀ s, (G.toExperiment.out s).1.Sublist (G.toExperiment.trace s))
    (s : Sample R h Q) (q : Query) (hq : q ∈ G.toExperiment.spends s) :
    ∃ i, G.toExperiment.authorised s q i := by
  obtain ⟨i, h⟩ := rt.authorisedOn_of_spend hAsks s q hq
  exact ⟨i, authorised_of_authorisedOn h⟩

theorem ExecutedVisibleRuntime.extract_of_authorised {G : ExecutedExperiment R I V h m Q k}
    {spec : VaultCustodySpec G.pool.pid} {cpi : CpiMap R h Q}
    (vf : VerifierRefinesModel5) (rt : ExecutedVisibleRuntime G spec cpi)
    {s : Sample R h Q} {q : Query} {i : Fin k}
    (auth : G.toExperiment.authorised s q i) (ok : ¬ G.toExperiment.missed s) :
    ∃ w, G.toExperiment.extracted s i w := by
  obtain ⟨_, _, c, _, _, ⟨caller, bytes, valid⟩, accepted⟩ := auth
  have clean := Classical.not_not.mp ok
  have model := (vf (b := c.proof) (s := ()) rt.alloc caller (hygiene clean)).mp accepted
  rw [bytes] at model
  exact recover clean valid model

theorem ExecutedVisibleRuntime.sound {G : ExecutedExperiment R I V h m Q k}
    {spec : VaultCustodySpec G.pool.pid} {cpi : CpiMap R h Q}
    (vf : VerifierRefinesModel5) (rt : ExecutedVisibleRuntime G spec cpi)
    (hAsks : ∀ s, (G.toExperiment.out s).1.Sublist (G.toExperiment.trace s)) :
    mass G.toExperiment.law G.toExperiment.starkFailure ≤ starkTerm Q k + shaTerm Q := by
  refine le_trans (V2.SimSound.yes_pure_decide_le G.toExperiment.law
    G.toExperiment.starkFailure G.toExperiment.missed ?_) G.toExperiment.missed_le
  rintro s ⟨q, mem, fail⟩ clean
  obtain ⟨i, auth⟩ := rt.authorised_of_spend hAsks s q mem
  obtain ⟨w, ext⟩ := rt.extract_of_authorised vf auth (fun bad => bad clean)
  exact fail ⟨i, w, auth, ext⟩

theorem ExecutedVisibleRuntime.chronoFailure_mass_le (G : ExecutedExperiment R I V h m Q k)
    {spec : VaultCustodySpec G.pool.pid} {cpi : CpiMap R h Q}
    {masterKey : PK}
    {events : Sample R h Q → List LedgerEvent24}
    {offers : Sample R h Q → Nat → Option (Fin k)}
    {external allowance : ℕ}
    (vf : VerifierRefinesModel5)
    (rt : ExecutedVisibleRuntime G spec cpi)
    (ctx : OrderedNoteContext lmeter G.toExperiment spec masterKey events offers external allowance) :
    mass G.toExperiment.law (chronoFailure G.toExperiment spec events offers) ≤
      starkTerm Q k + shaTerm Q + epsP2Coll24Real (external + allowance) := by
  have sub : ∀ s, chronoFailure G.toExperiment spec events offers s →
      G.toExperiment.missed s ∨
      SeqPoseidon2Break24 modelPoseidon24Ops (events s) (derivedExtW G.toExperiment s (offers s)) := by
    intro s hFail
    by_contra hNeither
    push Not at hNeither
    obtain ⟨hNotMiss, hNoBreak⟩ := hNeither
    obtain ⟨lanes, cks, hAuthHist⟩ := ctx.authHistory s
    have hCons := ordered_utxo_and_vault_conservation_of_authenticated rt.sdk rt.valid (rt.inv0 s)
      hAuthHist (fun _ _ _ hAuth => rt.extract_of_authorised vf hAuth hNotMiss) hNoBreak
    apply hFail
    unfold chronoLedgerSafe
    change spec.invariant (G.toExperiment.run s).final ∧ _ ∧ _ ∧ _ ∧
      cash G.pool.vault (G.toExperiment.run s).initial +
        (List.map reserve (G.toExperiment.run s).events).sum ≤
      cash G.pool.vault (G.toExperiment.run s).final
    rw [rt.vaultEq]
    exact hCons
  have hUnion := splitMass G.toExperiment.law (chronoFailure G.toExperiment spec events offers)
    G.toExperiment.missed
    (fun s => SeqPoseidon2Break24 modelPoseidon24Ops (events s) (derivedExtW G.toExperiment s (offers s)))
    sub
  have hP2 := seqPoseidon2Break24_mass_le_game ctx.chargeLe ctx.poseidon2 ctx.paid
  linarith only [hUnion, G.toExperiment.missed_le, hP2]

/-- Derived visible-trace recording for any `authorisedOn` call in `ExecutedVisibleRuntime`
(ZERO `replayVisible`). -/
theorem ExecutedVisibleRuntime.visible_recorded_of_authorisedOn
    {G : ExecutedExperiment R I V h m Q k}
    {spec : VaultCustodySpec G.pool.pid} {cpi : CpiMap R h Q}
    (rt : ExecutedVisibleRuntime G spec cpi) {s : Sample R h Q} {q : Query} {i : Fin k}
    (auth : authorisedOn G.toExperiment cpi s q i) :
    ∃ c, G.toExperiment.matchesCall s c i ∧ c.recorded (G.toExperiment.out s).1 := by
  obtain ⟨hmem, _, c, hinv, _, hmt, _⟩ := auth
  exact ⟨c, hmt, (rt.acceptedVisibleRO s q hmem).2 c hinv⟩

/-- Concrete `ExecutedExperiment` constructed from ANY original `(E : Experiment)` and `cpi`
map, keeping `coins`, `schedule`, `family`, `client`, `queries`, `observe`, `pool`, `execution`,
and `target` definitionally identical while binding every executed slot `i` to its unique
`InvokedOn` verifier call `c`. -/
def executedOfVisible (E : Experiment R I V h m Q k) (cpi : CpiMap R h Q) :
    ExecutedExperiment R I V h m Q k where
  coins := E.coins
  schedule := E.schedule
  family := fun pub => (E.build pub).family
  client := fun pub => (E.build pub).client
  submittedCalls := fun pub v i =>
    let hasCall (c : Call) : Prop :=
      ∃ s q, publish E.schedule s.2.1 = pub ∧ projectView (E.out s) = v ∧
        q ∈ E.spends s ∧ InvokedOn (cpi s q).1 (cpi s q).2 q c ∧
        E.matchesCall s c i ∧ c.recorded (E.out s).1
    if h : ∃ c, hasCall c then some (Classical.choose h) else none
  fallbackOffer := fun pub v i => (E.build pub).submit v i
  queries := E.queries
  observe := E.observe
  pool := E.pool
  execution := E.execution
  target := E.target

/-- `E.Coupling` transfers verbatim to `(executedOfVisible E cpi).toExperiment` because
`Coupling` depends only on `family` and `client`, which are definitionally unchanged. -/
def executedOfVisible_coupling (E : Experiment R I V h m Q k) (cpi : CpiMap R h Q)
    (C : E.Coupling) : (executedOfVisible E cpi).toExperiment.Coupling where
  honest := C.honest
  model :=
    { keysUniform := C.model.keysUniform
      seedLaw := C.model.seedLaw
      seedEntropy := C.model.seedEntropy
      rustMasked := C.model.rustMasked }
  marginal := C.marginal
  asks := C.asks

/-- **Game Equivalence (Forward — ZERO restriction of the attacker)**: EVERY original
`(E : Experiment)` + `VisibleRuntimeOn E spec cpi` + `C : E.Coupling` embeds into
`G := executedOfVisible E cpi` with `ExecutedVisibleRuntime G spec cpi` such that:
1. `G.toExperiment` has the EXACT SAME `law`, `trace`, `out`, `run`, `spends`, `observed`,
   `simulated`, and `Coupling` (`executedOfVisible_coupling`) as `E`;
2. for EVERY `(pub, v, i)`, the offer `(G.build pub).submit v i` agrees with `(E.build pub).submit v i`
   on `publicBytes`, `nullifier`, and `proof` (hence `Live.fresh` and `wireAlgorithm` are
   pointwise identical);
3. for EVERY sample `s`, `redirectOn G.toExperiment cpi s ↔ redirectOn E cpi s` pointwise. -/
theorem executedGame_of_visibleRuntimeOn {E : Experiment R I V h m Q k}
    {spec : VaultCustodySpec E.pool.pid} {cpi : CpiMap R h Q}
    (rt : VisibleRuntimeOn E spec cpi) (C : E.Coupling) :
    let G := executedOfVisible E cpi
    ExecutedVisibleRuntime G spec cpi ∧
    G.toExperiment.law = E.law ∧
    G.toExperiment.observed = E.observed ∧
    G.toExperiment.simulated = E.simulated ∧
    G.toExperiment.spends = E.spends ∧
    (∀ pub v i,
      V2.Sound.RO.Exchange.Strict.Run.publicBytes
        ((G.build pub).submit v i).pay ((G.build pub).submit v i).env =
      V2.Sound.RO.Exchange.Strict.Run.publicBytes
        ((E.build pub).submit v i).pay ((E.build pub).submit v i).env ∧
      ((G.build pub).submit v i).pay.nullifier = ((E.build pub).submit v i).pay.nullifier ∧
      ((G.build pub).submit v i).proof = ((E.build pub).submit v i).proof) ∧
    (∀ s, redirectOn G.toExperiment cpi s ↔ redirectOn E cpi s) := by
  dsimp only
  let G := executedOfVisible E cpi
  let hasCall (pub : Public h m) (v : View I) (i : Fin k) (c : Call) : Prop :=
    ∃ s q, publish E.schedule s.2.1 = pub ∧ projectView (E.out s) = v ∧
      q ∈ E.spends s ∧ InvokedOn (cpi s q).1 (cpi s q).2 q c ∧
      E.matchesCall s c i ∧ c.recorded (E.out s).1
  have hUnique : ∀ pub v i c₁ c₂, hasCall pub v i c₁ → hasCall pub v i c₂ → c₁ = c₂ := by
    rintro pub v i c₁ c₂ ⟨s₁, q₁, hp₁, hv₁, _, hinv₁, hm₁, _⟩ ⟨s₂, q₂, hp₂, hv₂, _, hinv₂, hm₂, _⟩
    have hOffEq : E.offer s₁ i = E.offer s₂ i := by
      unfold Experiment.offer Experiment.plan
      rw [hp₁, hp₂, hv₁, hv₂]
    rcases hinv₁ with ⟨vec₁, _, _, hver₁⟩
    rcases hinv₂ with ⟨vec₂, _, _, hver₂⟩
    unfold Experiment.matchesCall at hm₁ hm₂
    rw [hOffEq] at hm₁
    exact call_unique_of_matchesOffer hver₁ hver₂ ⟨hm₁.1, hm₁.2.1⟩ ⟨hm₂.1, hm₂.2.1⟩
  have hSubEq : ∀ pub v i c, hasCall pub v i c → G.submittedCalls pub v i = some c := by
    intro pub v i c hc
    have hex : ∃ c', hasCall pub v i c' := ⟨c, hc⟩
    change (if h : ∃ c', hasCall pub v i c' then some (Classical.choose h) else none) = some c
    rw [dite_eq_left hex]
    exact congrArg some (hUnique pub v i _ c (Classical.choose_spec hex) hc)
  have hGsub : ∀ pub v i, (G.build pub).submit v i =
      match G.submittedCalls pub v i with
      | some c => offerOfCall c
      | none => (E.build pub).submit v i := fun _ _ _ => rfl
  have hExecRT : ExecutedVisibleRuntime G spec cpi :=
    { vaultEq := rt.vaultEq
      valid := rt.valid
      inv0 := rt.inv0
      sdk := rt.sdk
      alloc := rt.alloc
      history := rt.history
      acceptedVisibleRO := fun s q hq =>
        acceptedW24OnRO_of_logged (rt.acceptedOn s q hq)
          (fun c hinv hact => by
            obtain ⟨_, _, hlog⟩ := rt.replayVisible s q hq c hinv hact
            exact hlog)
      submittedOfSpend := fun s q hq => by
        obtain ⟨c, hinv, hact⟩ := invokedOn_of_acceptedOn (rt.acceptedOn s q hq)
        obtain ⟨i, hmt, hlog⟩ := rt.replayVisible s q hq c hinv hact
        have hhc : hasCall (publish E.schedule s.2.1) (projectView (E.out s)) i c :=
          ⟨s, q, rfl, rfl, hq, hinv, hmt, Call.recorded_of_actual hact hlog⟩
        exact ⟨i, c, hinv, hSubEq _ _ _ _ hhc⟩ }
  have hOfferAgree : ∀ pub v i,
      V2.Sound.RO.Exchange.Strict.Run.publicBytes
        ((G.build pub).submit v i).pay ((G.build pub).submit v i).env =
      V2.Sound.RO.Exchange.Strict.Run.publicBytes
        ((E.build pub).submit v i).pay ((E.build pub).submit v i).env ∧
      ((G.build pub).submit v i).pay.nullifier = ((E.build pub).submit v i).pay.nullifier ∧
      ((G.build pub).submit v i).proof = ((E.build pub).submit v i).proof := by
    intro pub v i
    rw [hGsub pub v i]
    by_cases hex : ∃ c, hasCall pub v i c
    · obtain ⟨c, hc⟩ := hex
      rw [hSubEq pub v i c hc]
      rcases hc with ⟨s, q, hp, hv, hq, hinv, hmt, hrecVis⟩
      have hOff : E.offer s i = (E.build pub).submit v i := by
        unfold Experiment.offer Experiment.plan
        rw [hp, hv]
      unfold Experiment.matchesCall at hmt
      rw [hOff] at hmt
      have hrecTr : c.recorded (E.trace s) :=
        call_recorded_of_sublist (C.asks s) (byteRun_traceConsistent _ _ _) hrecVis
      obtain ⟨hCan, _, _⟩ := canonical_offer_of_acceptedOn
        (acceptedW24_of_acceptedW24On (rt.acceptedOn s q hq)) hinv (byteRun_traceConsistent _ _ _) hrecTr
      obtain ⟨hPB, hNf⟩ := commonCaller_publicBytes_and_nullifier_eq hCan hmt.1
      exact ⟨hPB.symm, hNf.symm, hmt.2.1⟩
    · have hnone : G.submittedCalls pub v i = none := by
        change (if h : ∃ c', hasCall pub v i c' then some (Classical.choose h) else none) = none
        rw [dite_eq_right hex]
      rw [hnone]
      exact ⟨rfl, rfl, rfl⟩
  have hRedIff : ∀ s, redirectOn G.toExperiment cpi s ↔ redirectOn E cpi s := by
    intro s
    have hGoffDef : ∀ i, G.toExperiment.offer s i =
        (G.build (publish E.schedule s.2.1)).submit (projectView (E.out s)) i := fun _ => rfl
    have hEoffDef : ∀ i, E.offer s i =
        (E.build (publish E.schedule s.2.1)).submit (projectView (E.out s)) i := fun _ => rfl
    constructor
    · rintro ⟨q, i, ⟨hmem, hacc, c, hinv, hact, hmtG, hrec⟩, hfreshG, hnfG⟩
      have ⟨hPB, hNf, _⟩ := hOfferAgree (publish E.schedule s.2.1) (projectView (E.out s)) i
      have hfreshE : Live.fresh (E.plan s.2.1).family (projectView (E.out s)) (E.offer s i) := by
        intro j hj
        have h1 := hfreshG j hj
        rw [hGoffDef i, hPB, ← hEoffDef i] at h1
        exact h1
      have hnfE : (E.offer s i).pay.nullifier = (publish E.schedule s.2.1).serial E.target := by
        rw [hGoffDef i, hNf, ← hEoffDef i] at hnfG
        exact hnfG
      have hmtE : E.matchesCall s c i := by
        by_cases hex : ∃ c', hasCall (publish E.schedule s.2.1) (projectView (E.out s)) i c'
        · obtain ⟨c', hc'⟩ := hex
          have hsub := hSubEq (publish E.schedule s.2.1) (projectView (E.out s)) i c' hc'
          have hGoff : G.toExperiment.offer s i = offerOfCall c' := by
            rw [hGoffDef i, hGsub, hsub]
          unfold Experiment.matchesCall at hmtG
          rw [hGoff] at hmtG
          rcases hc' with ⟨s', q', hp', hv', hq', hinv', hmt'', hrecVis'⟩
          have hOff' : E.offer s' i = E.offer s i := by
            unfold Experiment.offer Experiment.plan
            rw [hp', hv']
          have hrecTr' : c'.recorded (E.trace s') :=
            call_recorded_of_sublist (C.asks s') (byteRun_traceConsistent _ _ _) hrecVis'
          obtain ⟨hCan', hBy', _⟩ := canonical_offer_of_acceptedOn
            (acceptedW24_of_acceptedW24On (rt.acceptedOn s' q' hq')) hinv'
            (byteRun_traceConsistent _ _ _) hrecTr'
          rcases hinv with ⟨_, _, _, hver⟩
          rcases hinv' with ⟨_, _, _, hver'⟩
          have hcEq : c = c' := call_unique_of_matchesOffer hver hver'
            ⟨hmtG.1, hmtG.2.1⟩ ⟨hCan', hBy'⟩
          subst hcEq
          unfold Experiment.matchesCall at hmt'' ⊢
          rwa [hOff'] at hmt''
        · have hnone : G.submittedCalls (publish E.schedule s.2.1) (projectView (E.out s)) i = none := by
            change (if h : ∃ c', hasCall (publish E.schedule s.2.1) (projectView (E.out s)) i c'
              then some (Classical.choose h) else none) = none
            rw [dite_eq_right hex]
          have hGoff : G.toExperiment.offer s i = E.offer s i := by
            rw [hGoffDef i, hGsub, hnone, ← hEoffDef i]
          unfold Experiment.matchesCall at hmtG ⊢
          rwa [hGoff] at hmtG
      exact ⟨q, i, ⟨hmem, hacc, c, hinv, hact, hmtE, hrec⟩, hfreshE, hnfE⟩
    · rintro ⟨q, i, ⟨hmem, hacc, c, hinv, hact, hmtE, hrec⟩, hfreshE, hnfE⟩
      have ⟨hPB, hNf, _⟩ := hOfferAgree (publish E.schedule s.2.1) (projectView (E.out s)) i
      have hfreshG : Live.fresh (G.toExperiment.plan s.2.1).family (projectView (G.toExperiment.out s))
          (G.toExperiment.offer s i) := by
        intro j hj
        have h1 := hfreshE j hj
        rw [hGoffDef i, hPB, ← hEoffDef i]
        exact h1
      have hnfG : (G.toExperiment.offer s i).pay.nullifier =
          (publish G.schedule s.2.1).serial G.target := by
        rw [hGoffDef i, hNf, ← hEoffDef i]
        exact hnfE
      have hrecVis : c.recorded (E.out s).1 := by
        obtain ⟨_, _, hlog⟩ := rt.replayVisible s q hmem c hinv hact
        exact Call.recorded_of_actual hact hlog
      have hsub := hSubEq (publish E.schedule s.2.1) (projectView (E.out s)) i c
        ⟨s, q, rfl, rfl, hmem, hinv, hmtE, hrecVis⟩
      obtain ⟨hCan, hBy, hVal⟩ := canonical_offer_of_acceptedOn
        (acceptedW24_of_acceptedW24On hacc) hinv (byteRun_traceConsistent _ _ _) hrec
      have hGoff : G.toExperiment.offer s i = offerOfCall c := by
        rw [hGoffDef i, hGsub, hsub]
      have hmtG : G.toExperiment.matchesCall s c i := by
        unfold Experiment.matchesCall
        rw [hGoff]
        exact ⟨hCan, hBy, hVal⟩
      exact ⟨q, i, ⟨hmem, hacc, c, hinv, hact, hmtG, hrec⟩, hfreshG, hnfG⟩
  exact ⟨hExecRT, rfl, rfl, rfl, rfl, hOfferAgree, hRedIff⟩

/-- **Game Equivalence (Backward)**: whenever the host SHA-256 syscall implements the adversary's
visible RO trace on executed verifier calls (`c.logged (G.toExperiment.out s).1`), every
`ExecutedVisibleRuntime G spec cpi` recovers `VisibleRuntimeOn G.toExperiment spec cpi` with
`replayVisible` proved as a theorem. -/
theorem visibleRuntimeOn_of_executed {G : ExecutedExperiment R I V h m Q k}
    {spec : VaultCustodySpec G.pool.pid} {cpi : CpiMap R h Q}
    (rt : ExecutedVisibleRuntime G spec cpi)
    (hAsks : ∀ s, (G.toExperiment.out s).1.Sublist (G.toExperiment.trace s))
    (hSyscall : ∀ s q, q ∈ G.toExperiment.spends s → ∀ c,
      InvokedOn (cpi s q).1 (cpi s q).2 q c → c.actual →
      c.logged (G.toExperiment.out s).1) :
    VisibleRuntimeOn G.toExperiment spec cpi where
  vaultEq := rt.vaultEq
  valid := rt.valid
  inv0 := rt.inv0
  sdk := rt.sdk
  alloc := rt.alloc
  history := rt.history
  acceptedOn := fun s q hq => (rt.acceptedVisibleRO s q hq).1
  replayVisible := fun s q hq c hinv hact => by
    obtain ⟨i, hmt, _, _⟩ := rt.matchesCall_and_recorded_of_spend hAsks hq hinv
    exact ⟨i, hmt, hSyscall s q hq c hinv hact⟩

/-! ## 7. Deriving `AcceptedW24On` from `PhysicalHistoryW24` + `Asq2VerifierCpiRow24`, `REFINE` RO Bridge, and Genesis-Initialised Runtimes -/

/-- Narrowest random-oracle instantiation residual on the concrete executed verifier CPI context
`(id, accounts)` for settled spend `q` and trace `z`: every executed `InvokedOn id accounts q c`
call accepts under `recordedHandler z` (`c.recorded z`).

Because `AcceptedW24On` (and hence `c.actual`) is derived directly from `PhysicalHistoryW24`
and adopted `Asq2VerifierCpiRow24`, `acceptedW24OnRO_of_sha_and_traceContains` proves via
`V2.Refine.Iff.recordedHandler_iff_oracle_contains` (`refine/iff/InterfaceBridge.lean`) that
whenever `V2.Refine.SHA H` and `TraceSound H z`, this residual is equivalent to
`TraceContains z (V2.Refine.value ∘ H) (V2.Refine.OnlineProof.Requests c.pub (some c.slices) c.proof () H)`. -/
def VerifierRoLogged24 (id : PK) (accounts : Slice AspisV2.solana_account_info.AccountInfo)
    (q : Query) (z : Trace) : Prop :=
  ∀ c, InvokedOn id accounts q c → c.recorded z

/-- **`REFINE` bridge (`InterfaceBridge.lean` `recordedHandler_iff_oracle_contains` + `sha_dispatch`)**:
given `AcceptedW24On` (derived from `PhysicalHistoryW24` + `Asq2VerifierCpiRow24`), host SHA-256
instantiation `V2.Refine.SHA H`, trace soundness `TraceSound H z`, and `TraceContains` on
`V2.Refine.Iff.Requests`, derives `VerifierRoLogged24` and `AcceptedW24OnRO`. -/
theorem acceptedW24OnRO_of_sha_and_traceContains {p : PK} {q : Query} {id : PK}
    {accounts : Slice AspisV2.solana_account_info.AccountInfo}
    {z : Trace} {H : V2.Sound.RO.Exchange.Bytes → V2.Refine.Block}
    (hAcc : AcceptedW24On p q id accounts)
    (hSha : V2.Refine.SHA H)
    (hCons : V2.Refine.Fwd8.TraceConsistent z)
    (hSound : V2.Refine.Rev.TraceSound H z)
    (hContains : ∀ c, InvokedOn id accounts q c →
      V2.Refine.Fwd8.TraceContains z (V2.Refine.value ∘ H)
        (V2.Refine.OnlineProof.Requests c.pub (some c.slices) c.proof () H)) :
    AcceptedW24OnRO p q id accounts z := by
  refine ⟨hAcc, fun c hc => ?_⟩
  obtain ⟨c0, hc0, hact0⟩ := invokedOn_of_acceptedOn hAcc
  have heq : c = c0 := invokedOn_unique hc hc0
  subst heq
  have hiff := V2.Refine.Iff.recordedHandler_iff_oracle_contains hCons hSound
    (pub := c.pub) (o := some c.slices) (b := c.proof) (s := ())
  rw [← V2.Refine.Fwd8.sha_dispatch hSha] at hiff
  exact hiff.mpr ⟨hact0, hContains c hc⟩

/-- Exact converse characterization via `V2.Refine.Iff.recordedHandler_iff_oracle_contains`:
under `V2.Refine.SHA H`, `TraceConsistent z`, and `TraceSound H z`, `VerifierRoLogged24`
is equivalent to `TraceContains` for the unique executed call `c` of `AcceptedW24On`. -/
theorem verifierRoLogged24_iff_traceContains {p : PK} {q : Query} {id : PK}
    {accounts : Slice AspisV2.solana_account_info.AccountInfo}
    {z : Trace} {H : V2.Sound.RO.Exchange.Bytes → V2.Refine.Block}
    (hAcc : AcceptedW24On p q id accounts)
    (hSha : V2.Refine.SHA H)
    (hCons : V2.Refine.Fwd8.TraceConsistent z)
    (hSound : V2.Refine.Rev.TraceSound H z) :
    VerifierRoLogged24 id accounts q z ↔
      ∀ c, InvokedOn id accounts q c →
        V2.Refine.Fwd8.TraceContains z (V2.Refine.value ∘ H)
          (V2.Refine.OnlineProof.Requests c.pub (some c.slices) c.proof () H) := by
  constructor
  · intro hLog c hc
    have hiff := V2.Refine.Iff.recordedHandler_iff_oracle_contains hCons hSound
      (pub := c.pub) (o := some c.slices) (b := c.proof) (s := ())
    exact (hiff.mp (hLog c hc)).2
  · intro hCont
    exact (acceptedW24OnRO_of_sha_and_traceContains hAcc hSha hCons hSound hCont).2

/-- Transport `VerifierRoLogged24` along any sublist `z₁.Sublist z₂` of a consistent trace `z₂`. -/
theorem verifierRoLogged24_of_sublist {id : PK}
    {accounts : Slice AspisV2.solana_account_info.AccountInfo}
    {q : Query} {z₁ z₂ : Trace}
    (hLog : VerifierRoLogged24 id accounts q z₁)
    (hsub : z₁.Sublist z₂) (hcons : V2.Refine.Fwd8.TraceConsistent z₂) :
    VerifierRoLogged24 id accounts q z₂ :=
  fun c hc => call_recorded_of_sublist hsub hcons (hLog c hc)

/-- **Genuine RO-boundary gap proof**: whenever `c` makes at least one SHA-256 request
(`Requests ... ≠ []`), `c.recorded []` is `False`, regardless of whether `c.actual` holds on
the fixed external axiom `solana_sha256_hasher.hashv`. Thus `c.actual` alone cannot entail
`c.recorded z` without a per-sample RO-instantiation and trace-coverage hypothesis. -/
theorem recorded_empty_false_of_request {c : Call}
    {H : V2.Sound.RO.Exchange.Bytes → V2.Refine.Block}
    (hReq : ∃ k, k ∈ V2.Refine.OnlineProof.Requests c.pub (some c.slices) c.proof () H) :
    ¬ c.recorded [] := by
  intro hRec
  have hCons : V2.Refine.Fwd8.TraceConsistent [] := fun h1 _ => by cases h1
  have hSound : V2.Refine.Rev.TraceSound H [] :=
    fun _ _ h => False.elim (List.not_mem_nil h)
  have hCont := (V2.Refine.Iff.recordedHandler_iff_oracle_contains hCons hSound
    (pub := c.pub) (o := some c.slices) (b := c.proof) (s := ())).mp hRec
  obtain ⟨k, hk⟩ := hReq
  exact List.not_mem_nil (hCont.2 k hk)

/-- **Genuine `k`-submission-slot game-boundary gap proof**: when the adversary has `k = 0`
submission slots (`Fin 0`), `submittedOfSpend` is uninhabited whenever any spend settles
(`q ∈ G.toExperiment.spends s`), even if `PhysicalHistoryW24` and `As2iGenesis24` hold.
Hence `submittedOfSpend` is part of the `k`-slot security game definition, not a derivable
consequence of Pool or verifier execution. -/
theorem submittedOfSpend_impossible_zero_slots
    {G : ExecutedExperiment R I V h m Q 0}
    {cpi : CpiMap R h Q} {s : Sample R h Q} {q : Query} :
    ¬ ∃ (i : Fin 0) (c : Call), InvokedOn (cpi s q).1 (cpi s q).2 q c ∧
      G.submittedCalls (publish G.schedule s.2.1) (projectView (G.toExperiment.out s)) i = some c := by
  rintro ⟨i, _⟩
  exact Fin.elim0 i

/-- Derive `spec.valid`, `E.pool.vault = spec.toVault`, and `∀ s, spec.invariant (E.run s).initial`
directly from per-sample real width-24 `AS2I` pool initialisation `As2iGenesis24` and
`PMF.support_nonempty E.law`. -/
theorem genesis_derives_experiment_base (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid}
    (sdk : AdoptedV1SdkRows24 E.pool.pid E.pool.sys E.pool.cb E.pool.rb E.pool.cl)
    (hGen : ∀ s, ∃ sPre,
      As2iGenesis24 E.pool.pid E.pool.sys spec E.pool.vault E.pool.cb E.pool.cl
        sPre (E.run s).initial) :
    spec.valid ∧
    E.pool.vault = spec.toVault ∧
    (∀ s, spec.invariant (E.run s).initial) := by
  obtain ⟨s0, _⟩ := PMF.support_nonempty E.law
  obtain ⟨_, g0⟩ := hGen s0
  exact ⟨as2i_genesis_derives_valid g0,
    as2i_genesis_derives_vaultEq g0,
    fun s => let ⟨_, gs⟩ := hGen s; as2i_genesis_derives_inv0 sdk gs⟩

/-- Canonical executed CPI context map derived directly from `PhysicalHistoryW24` and
adopted `Asq2VerifierCpiRow24` (via `physical_custody_w24` and `acceptedW24_iff_exists_on`),
eliminating both the caller-supplied `cpi` parameter and the `AcceptedW24On` premise. -/
def cpiOfGenesis (E : Experiment R I V h m Q k) {spec : VaultCustodySpec E.pool.pid}
    (sdk : AdoptedV1SdkRows24 E.pool.pid E.pool.sys E.pool.cb E.pool.rb E.pool.cl)
    (hGen : ∀ s, ∃ sPre,
      As2iGenesis24 E.pool.pid E.pool.sys spec E.pool.vault E.pool.cb E.pool.cl
        sPre (E.run s).initial)
    (hHist : ∀ s, PhysicalHistoryW24 E.pool.pid E.pool.sys spec E.pool.cb E.pool.cl
      (E.run s).initial (E.run s).final (E.run s).events) : CpiMap R h Q :=
  fun s q =>
    if hq : q ∈ E.spends s then
      let hBase := genesis_derives_experiment_base E sdk hGen
      let hex : ∃ id accounts, AcceptedW24On E.pool.pid q id accounts :=
        acceptedW24_iff_exists_on.mp
          ((physical_custody_w24 sdk hBase.1 (hBase.2.2 s) (hHist s)).authorisation q hq)
      (Classical.choose hex, Classical.choose (Classical.choose_spec hex))
    else
      (E.pool.pid, Slice.from [] (by simp))

/-- **Derived `AcceptedW24On` from `PhysicalHistoryW24` + `Asq2VerifierCpiRow24`**:
for every settled spend `q ∈ E.spends s`, `AcceptedW24On` holds on the canonical derived
executed CPI context `cpiOfGenesis E sdk hGen hHist s q`. -/
theorem acceptedW24On_of_genesis_history (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid}
    (sdk : AdoptedV1SdkRows24 E.pool.pid E.pool.sys E.pool.cb E.pool.rb E.pool.cl)
    (hGen : ∀ s, ∃ sPre,
      As2iGenesis24 E.pool.pid E.pool.sys spec E.pool.vault E.pool.cb E.pool.cl
        sPre (E.run s).initial)
    (hHist : ∀ s, PhysicalHistoryW24 E.pool.pid E.pool.sys spec E.pool.cb E.pool.cl
      (E.run s).initial (E.run s).final (E.run s).events)
    (s : Sample R h Q) (q : Query) (hq : q ∈ E.spends s) :
    AcceptedW24On E.pool.pid q
      (cpiOfGenesis E sdk hGen hHist s q).1
      (cpiOfGenesis E sdk hGen hHist s q).2 := by
  dsimp only [cpiOfGenesis]
  rw [dite_eq_left hq]
  let hBase := genesis_derives_experiment_base E sdk hGen
  let hex : ∃ id accounts, AcceptedW24On E.pool.pid q id accounts :=
    acceptedW24_iff_exists_on.mp
      ((physical_custody_w24 sdk hBase.1 (hBase.2.2 s) (hHist s)).authorisation q hq)
  exact Classical.choose_spec (Classical.choose_spec hex)

/-- **Genesis-initialised, `AcceptedW24On`-derived physical runtime (`GenesisExecutedPhysicalRuntime`)**
for `v2_theoremA5_pin5_call`:
- Derives `vaultEq`, `valid` (`True` for native; pre-genesis static key validity for SPL), and
  `inv0` from real width-24 `AS2I` pool initialisation (`As2iGenesis24`);
- Derives `cpi` (`cpiOfGenesis`) and `AcceptedW24On` from `PhysicalHistoryW24` + adopted
  `Asq2VerifierCpiRow24`;
- Retains ONLY the narrowest RO-instantiation residual `VerifierRoLogged24` on `E.trace s`;
- Takes ZERO `submittedOfSpend`, ZERO `hAsks`, ZERO `replayOn`, and ZERO `TwoSliceAgreement`. -/
structure GenesisExecutedPhysicalRuntime (E : Experiment R I V h m Q k)
    (spec : VaultCustodySpec E.pool.pid) : Prop where
  sdk : AdoptedV1SdkRows24 E.pool.pid E.pool.sys E.pool.cb E.pool.rb E.pool.cl
  alloc : V2.Refine.Rev.VerifierAllocations
  genesis : ∀ s, ∃ sPre,
    As2iGenesis24 E.pool.pid E.pool.sys spec E.pool.vault E.pool.cb E.pool.cl
      sPre (E.run s).initial
  history : ∀ s, PhysicalHistoryW24 E.pool.pid E.pool.sys spec E.pool.cb E.pool.cl
    (E.run s).initial (E.run s).final (E.run s).events
  /-- Narrowest RO-instantiation residual on the canonical executed CPI derived from `history`
  and `Asq2VerifierCpiRow24` (equivalent to `SHA H ∧ TraceSound H (E.trace s) ∧ TraceContains`
  via `verifierRoLogged24_iff_traceContains`). -/
  roLogged : ∀ s q, q ∈ E.spends s →
    let cpi := cpiOfGenesis E sdk genesis history
    VerifierRoLogged24 (cpi s q).1 (cpi s q).2 q (E.trace s)

/-- Canonical derived `CpiMap` of a `GenesisExecutedPhysicalRuntime`. -/
def GenesisExecutedPhysicalRuntime.cpi {E : Experiment R I V h m Q k}
    {spec : VaultCustodySpec E.pool.pid}
    (rt : GenesisExecutedPhysicalRuntime E spec) : CpiMap R h Q :=
  cpiOfGenesis E rt.sdk rt.genesis rt.history

/-- Lift `GenesisExecutedPhysicalRuntime` to `ExecutedPhysicalRuntime` by deriving `vaultEq`,
`valid`, `inv0`, and `AcceptedW24On`. -/
theorem GenesisExecutedPhysicalRuntime.toExecutedPhysicalRuntime
    {E : Experiment R I V h m Q k} {spec : VaultCustodySpec E.pool.pid}
    (rt : GenesisExecutedPhysicalRuntime E spec) :
    ExecutedPhysicalRuntime E spec rt.cpi :=
  let hBase := genesis_derives_experiment_base E rt.sdk rt.genesis
  { vaultEq := hBase.2.1
    valid := hBase.1
    inv0 := hBase.2.2
    sdk := rt.sdk
    alloc := rt.alloc
    history := rt.history
    acceptedRO := fun s q hq =>
      ⟨acceptedW24On_of_genesis_history E rt.sdk rt.genesis rt.history s q hq,
       rt.roLogged s q hq⟩ }

/-- **Genesis-initialised trace runtime for unaided `v2_theoremA5_pin5` (`GenesisExecutedTraceRuntime`)**:
- Derives `vaultEq`, `valid`, `inv0`, `NoPoolCheckpointsAt24`, `EmptyPoolLanesAt24` from real
  width-24 `AS2I` pool initialisation (`As2iGenesis24`);
- Derives `cpi` and `AcceptedW24On` from `PhysicalHistoryW24` + `Asq2VerifierCpiRow24`;
- Uses full-trace `VerifierRoLogged24` on `G.toExperiment.trace s` (eliminating `hAsks` from
  unaided `v2_theoremA5_pin5` completely!);
- Retains `submittedOfSpend` as the `k`-submission-slot adversary game-definition boundary. -/
structure GenesisExecutedTraceRuntime (G : ExecutedExperiment R I V h m Q k)
    (spec : VaultCustodySpec G.pool.pid) : Prop where
  sdk : AdoptedV1SdkRows24 G.pool.pid G.pool.sys G.pool.cb G.pool.rb G.pool.cl
  alloc : V2.Refine.Rev.VerifierAllocations
  genesis : ∀ s, ∃ sPre,
    As2iGenesis24 G.pool.pid G.pool.sys spec G.pool.vault G.pool.cb G.pool.cl
      sPre (G.toExperiment.run s).initial
  history : ∀ s, PhysicalHistoryW24 G.pool.pid G.pool.sys spec G.pool.cb G.pool.cl
    (G.toExperiment.run s).initial (G.toExperiment.run s).final (G.toExperiment.run s).events
  /-- Narrowest RO-instantiation residual on the full sample trace `G.toExperiment.trace s`
  (no visible-trace sublist `hAsks` needed for unaided `v2_theoremA5_pin5`). -/
  roLogged : ∀ s q, q ∈ G.toExperiment.spends s →
    let cpi := cpiOfGenesis G.toExperiment sdk genesis history
    VerifierRoLogged24 (cpi s q).1 (cpi s q).2 q (G.toExperiment.trace s)
  /-- Game-definition `k`-submission-slot boundary: each settled spend's executed verifier call
  was submitted in some adversary slot `i : Fin k`. -/
  submittedOfSpend : ∀ s q, q ∈ G.toExperiment.spends s →
    let cpi := cpiOfGenesis G.toExperiment sdk genesis history
    ∃ i c, InvokedOn (cpi s q).1 (cpi s q).2 q c ∧
      G.submittedCalls (publish G.schedule s.2.1) (projectView (G.toExperiment.out s)) i = some c

def GenesisExecutedTraceRuntime.cpi {G : ExecutedExperiment R I V h m Q k}
    {spec : VaultCustodySpec G.pool.pid}
    (rt : GenesisExecutedTraceRuntime G spec) : CpiMap R h Q :=
  cpiOfGenesis G.toExperiment rt.sdk rt.genesis rt.history

theorem GenesisExecutedTraceRuntime.matchesCall_and_recorded_of_spend
    {G : ExecutedExperiment R I V h m Q k} {spec : VaultCustodySpec G.pool.pid}
    (rt : GenesisExecutedTraceRuntime G spec)
    {s : Sample R h Q} {q : Query} (hq : q ∈ G.toExperiment.spends s)
    {c : Call} (hinv : InvokedOn (rt.cpi s q).1 (rt.cpi s q).2 q c) :
    ∃ i, G.toExperiment.matchesCall s c i ∧ c.recorded (G.toExperiment.trace s) := by
  have hAcc := acceptedW24On_of_genesis_history G.toExperiment rt.sdk rt.genesis rt.history s q hq
  obtain ⟨i, c', hinv', hsub⟩ := rt.submittedOfSpend s q hq
  have hcEq : c' = c := invokedOn_unique hinv' hinv
  subst c'
  have hrecTr : c.recorded (G.toExperiment.trace s) := rt.roLogged s q hq c hinv
  obtain ⟨hcom, hbytes, hval⟩ := canonical_offer_of_acceptedOn
    (acceptedW24_of_acceptedW24On hAcc) hinv (byteRun_traceConsistent _ _ _) hrecTr
  refine ⟨i, ?_, hrecTr⟩
  have hOff : G.toExperiment.offer s i = offerOfCall c := by
    change (match G.submittedCalls (publish G.schedule s.2.1) (projectView (G.toExperiment.out s)) i with
      | some c => offerOfCall c
      | none => G.fallbackOffer (publish G.schedule s.2.1) (projectView (G.toExperiment.out s)) i) = _
    rw [hsub]
  unfold Experiment.matchesCall
  rw [hOff]
  exact ⟨hcom, hbytes, hval⟩

theorem GenesisExecutedTraceRuntime.authorisedOn_of_spend
    {G : ExecutedExperiment R I V h m Q k} {spec : VaultCustodySpec G.pool.pid}
    (rt : GenesisExecutedTraceRuntime G spec)
    (s : Sample R h Q) (q : Query) (hq : q ∈ G.toExperiment.spends s) :
    ∃ i, authorisedOn G.toExperiment rt.cpi s q i := by
  have hAcc := acceptedW24On_of_genesis_history G.toExperiment rt.sdk rt.genesis rt.history s q hq
  obtain ⟨c, hinv, hact⟩ := invokedOn_of_acceptedOn hAcc
  obtain ⟨i, hmt, hrecTr⟩ := rt.matchesCall_and_recorded_of_spend hq hinv
  exact ⟨i, hq, hAcc, c, hinv, hact, hmt, hrecTr⟩

theorem GenesisExecutedTraceRuntime.authorised_of_spend
    {G : ExecutedExperiment R I V h m Q k} {spec : VaultCustodySpec G.pool.pid}
    (rt : GenesisExecutedTraceRuntime G spec)
    (s : Sample R h Q) (q : Query) (hq : q ∈ G.toExperiment.spends s) :
    ∃ i, G.toExperiment.authorised s q i := by
  obtain ⟨i, h⟩ := rt.authorisedOn_of_spend s q hq
  exact ⟨i, authorised_of_authorisedOn h⟩

theorem GenesisExecutedTraceRuntime.extract_of_authorised
    {G : ExecutedExperiment R I V h m Q k} {spec : VaultCustodySpec G.pool.pid}
    (vf : VerifierRefinesModel5) (rt : GenesisExecutedTraceRuntime G spec)
    {s : Sample R h Q} {q : Query} {i : Fin k}
    (auth : G.toExperiment.authorised s q i) (ok : ¬ G.toExperiment.missed s) :
    ∃ w, G.toExperiment.extracted s i w := by
  obtain ⟨_, _, c, _, _, ⟨caller, bytes, valid⟩, accepted⟩ := auth
  have clean := Classical.not_not.mp ok
  have model := (vf (b := c.proof) (s := ()) rt.alloc caller (hygiene clean)).mp accepted
  rw [bytes] at model
  exact recover clean valid model

theorem GenesisExecutedTraceRuntime.sound
    {G : ExecutedExperiment R I V h m Q k} {spec : VaultCustodySpec G.pool.pid}
    (vf : VerifierRefinesModel5) (rt : GenesisExecutedTraceRuntime G spec) :
    mass G.toExperiment.law G.toExperiment.starkFailure ≤ starkTerm Q k + shaTerm Q := by
  refine le_trans (V2.SimSound.yes_pure_decide_le G.toExperiment.law
    G.toExperiment.starkFailure G.toExperiment.missed ?_) G.toExperiment.missed_le
  rintro s ⟨q, mem, fail⟩ clean
  obtain ⟨i, auth⟩ := rt.authorised_of_spend s q mem
  obtain ⟨w, ext⟩ := rt.extract_of_authorised vf auth (fun bad => bad clean)
  exact fail ⟨i, w, auth, ext⟩

theorem GenesisExecutedTraceRuntime.chronoFailure_mass_le
    (G : ExecutedExperiment R I V h m Q k) {spec : VaultCustodySpec G.pool.pid}
    {masterKey : PK}
    {events : Sample R h Q → List LedgerEvent24}
    {offers : Sample R h Q → Nat → Option (Fin k)}
    {external allowance : ℕ}
    (vf : VerifierRefinesModel5)
    (rt : GenesisExecutedTraceRuntime G spec)
    (ctx : GenesisOrderedNoteContext lmeter G.toExperiment spec masterKey events offers external allowance) :
    mass G.toExperiment.law (chronoFailure G.toExperiment spec events offers) ≤
      starkTerm Q k + shaTerm Q + epsP2Coll24Real (external + allowance) := by
  have hBase := genesis_derives_experiment_base G.toExperiment rt.sdk rt.genesis
  have ctxFull := ctx.toOrderedNoteContext rt.sdk rt.genesis
  have sub : ∀ s, chronoFailure G.toExperiment spec events offers s →
      G.toExperiment.missed s ∨
      SeqPoseidon2Break24 modelPoseidon24Ops (events s) (derivedExtW G.toExperiment s (offers s)) := by
    intro s hFail
    by_contra hNeither
    push Not at hNeither
    obtain ⟨hNotMiss, hNoBreak⟩ := hNeither
    obtain ⟨lanes, cks, hAuthHist⟩ := ctxFull.authHistory s
    have hCons := ordered_utxo_and_vault_conservation_of_authenticated rt.sdk hBase.1 (hBase.2.2 s)
      hAuthHist (fun _ _ _ hAuth => rt.extract_of_authorised vf hAuth hNotMiss) hNoBreak
    apply hFail
    unfold chronoLedgerSafe
    change spec.invariant (G.toExperiment.run s).final ∧ _ ∧ _ ∧ _ ∧
      cash G.toExperiment.pool.vault (G.toExperiment.run s).initial +
        (List.map reserve (G.toExperiment.run s).events).sum ≤
      cash G.toExperiment.pool.vault (G.toExperiment.run s).final
    rw [hBase.2.1]
    exact hCons
  have hUnion := splitMass G.toExperiment.law (chronoFailure G.toExperiment spec events offers)
    G.toExperiment.missed
    (fun s => SeqPoseidon2Break24 modelPoseidon24Ops (events s) (derivedExtW G.toExperiment s (offers s)))
    sub
  have hP2 := seqPoseidon2Break24_mass_le_game ctxFull.chargeLe ctxFull.poseidon2 ctxFull.paid
  linarith only [hUnion, G.toExperiment.missed_le, hP2]

/-- **Genesis-initialised visible-trace runtime for composed `v2_theoremB6_pin5` /
`v2_theoremB6_pin5_level` (`GenesisExecutedVisibleRuntime`)**:
- Derives `vaultEq`, `valid`, `inv0`, `NoPoolCheckpointsAt24`, `EmptyPoolLanesAt24` from real
  width-24 `AS2I` pool initialisation (`As2iGenesis24`);
- Derives `cpi` and `AcceptedW24On` from `PhysicalHistoryW24` + `Asq2VerifierCpiRow24`;
- Retains ONLY the narrowest visible-trace RO-instantiation residual `VerifierRoLogged24` on
  `(G.toExperiment.out s).1` (needed for redirect simulation) and the `k`-submission-slot
  game-definition boundary `submittedOfSpend`. -/
structure GenesisExecutedVisibleRuntime (G : ExecutedExperiment R I V h m Q k)
    (spec : VaultCustodySpec G.pool.pid) : Prop where
  sdk : AdoptedV1SdkRows24 G.pool.pid G.pool.sys G.pool.cb G.pool.rb G.pool.cl
  alloc : V2.Refine.Rev.VerifierAllocations
  genesis : ∀ s, ∃ sPre,
    As2iGenesis24 G.pool.pid G.pool.sys spec G.pool.vault G.pool.cb G.pool.cl
      sPre (G.toExperiment.run s).initial
  history : ∀ s, PhysicalHistoryW24 G.pool.pid G.pool.sys spec G.pool.cb G.pool.cl
    (G.toExperiment.run s).initial (G.toExperiment.run s).final (G.toExperiment.run s).events
  /-- Narrowest RO-instantiation residual on the adversary's public visible trace
  `(G.toExperiment.out s).1`. -/
  roLoggedVisible : ∀ s q, q ∈ G.toExperiment.spends s →
    let cpi := cpiOfGenesis G.toExperiment sdk genesis history
    VerifierRoLogged24 (cpi s q).1 (cpi s q).2 q (G.toExperiment.out s).1
  /-- Game-definition `k`-submission-slot boundary. -/
  submittedOfSpend : ∀ s q, q ∈ G.toExperiment.spends s →
    let cpi := cpiOfGenesis G.toExperiment sdk genesis history
    ∃ i c, InvokedOn (cpi s q).1 (cpi s q).2 q c ∧
      G.submittedCalls (publish G.schedule s.2.1) (projectView (G.toExperiment.out s)) i = some c

def GenesisExecutedVisibleRuntime.cpi {G : ExecutedExperiment R I V h m Q k}
    {spec : VaultCustodySpec G.pool.pid}
    (rt : GenesisExecutedVisibleRuntime G spec) : CpiMap R h Q :=
  cpiOfGenesis G.toExperiment rt.sdk rt.genesis rt.history

/-- Lift `GenesisExecutedVisibleRuntime` to `GenesisExecutedTraceRuntime` via `C.asks`. -/
theorem GenesisExecutedVisibleRuntime.toGenesisExecutedTraceRuntime
    {G : ExecutedExperiment R I V h m Q k} {spec : VaultCustodySpec G.pool.pid}
    (rt : GenesisExecutedVisibleRuntime G spec)
    (hAsks : ∀ s, (G.toExperiment.out s).1.Sublist (G.toExperiment.trace s)) :
    GenesisExecutedTraceRuntime G spec where
  sdk := rt.sdk
  alloc := rt.alloc
  genesis := rt.genesis
  history := rt.history
  roLogged := fun s q hq =>
    verifierRoLogged24_of_sublist (rt.roLoggedVisible s q hq) (hAsks s) (byteRun_traceConsistent _ _ _)
  submittedOfSpend := rt.submittedOfSpend

/-- Lift `GenesisExecutedVisibleRuntime` to `ExecutedVisibleRuntime` by deriving `vaultEq`,
`valid`, `inv0`, and `AcceptedW24On`. -/
theorem GenesisExecutedVisibleRuntime.toExecutedVisibleRuntime
    {G : ExecutedExperiment R I V h m Q k} {spec : VaultCustodySpec G.pool.pid}
    (rt : GenesisExecutedVisibleRuntime G spec) :
    ExecutedVisibleRuntime G spec rt.cpi :=
  let hBase := genesis_derives_experiment_base G.toExperiment rt.sdk rt.genesis
  { vaultEq := hBase.2.1
    valid := hBase.1
    inv0 := hBase.2.2
    sdk := rt.sdk
    alloc := rt.alloc
    history := rt.history
    acceptedVisibleRO := fun s q hq =>
      ⟨acceptedW24On_of_genesis_history G.toExperiment rt.sdk rt.genesis rt.history s q hq,
       rt.roLoggedVisible s q hq⟩
    submittedOfSpend := rt.submittedOfSpend }

end Runtime

#print axioms auth_master_domain_eq_payment
#print axioms verifiedAt_unique
#print axioms invokedOn_unique
#print axioms invokedOn_two_slices
#print axioms acceptedW24_iff_exists_on
#print axioms invokedOn_of_acceptedOn
#print axioms invokedOn_unique_of_acceptedOn
#print axioms call_logged_of_sublist
#print axioms PhysicalRuntimeOn.ofPhysicalRuntime
#print axioms PhysicalRuntimeOn.authorisedOn_of_spend
#print axioms PhysicalRuntimeOn.authorised_of_spend
#print axioms PhysicalRuntimeOn.sound
#print axioms PhysicalRuntimeOn.chronoFailure_mass_le
#print axioms VisibleRuntimeOn.toPhysicalRuntimeOn
#print axioms VisibleRuntimeOn.visible_recorded_of_authorisedOn
#print axioms canonical_offer_of_acceptedOnRO
#print axioms ExecutedPhysicalRuntime.ofPhysicalRuntimeOn
#print axioms ExecutedPhysicalRuntime.authorisedCall_unique_of_spend
#print axioms ExecutedPhysicalRuntime.extract_of_authorisedCall
#print axioms ExecutedPhysicalRuntime.sound_call
#print axioms ExecutedVisibleRuntime.toExecutedPhysicalRuntime
#print axioms ExecutedVisibleRuntime.matchesCall_and_recorded_of_spend
#print axioms ExecutedVisibleRuntime.authorisedOn_of_spend
#print axioms ExecutedVisibleRuntime.sound
#print axioms ExecutedVisibleRuntime.chronoFailure_mass_le
#print axioms ExecutedVisibleRuntime.visible_recorded_of_authorisedOn
#print axioms executedGame_of_visibleRuntimeOn
#print axioms visibleRuntimeOn_of_executed
#print axioms acceptedW24OnRO_of_sha_and_traceContains
#print axioms verifierRoLogged24_iff_traceContains
#print axioms verifierRoLogged24_of_sublist
#print axioms recorded_empty_false_of_request
#print axioms submittedOfSpend_impossible_zero_slots
#print axioms genesis_derives_experiment_base
#print axioms acceptedW24On_of_genesis_history
#print axioms GenesisExecutedPhysicalRuntime.toExecutedPhysicalRuntime
#print axioms GenesisExecutedTraceRuntime.sound
#print axioms GenesisExecutedTraceRuntime.chronoFailure_mass_le
#print axioms GenesisExecutedVisibleRuntime.toGenesisExecutedTraceRuntime
#print axioms GenesisExecutedVisibleRuntime.toExecutedVisibleRuntime

end V2.Funds12
