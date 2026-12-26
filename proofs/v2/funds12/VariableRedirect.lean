import funds12.CpiContext
import couple12.World12

/-!
# Variable-Payment Owner-Extraction Reduction via `E.Coupling` (`V2-PIN-5`)

Discharges `E.SerialReduction` and `E.Reduction` for arbitrary adaptive variable-payment
adversaries (`E.build : Public h m → Live.Plan I V Npriv Qpriv k`), where payment kind
(withdrawal or private transfer), withdrawn amount, fee amount, recipient address/commitment,
change commitment, anchor root, envelope, and proof are all chosen adaptively from the
public challenge `publish E.schedule x` and the interactive campaign view `projectView (E.out s)`:

1. **`tr_ask_consistent`**: proves `TraceConsistent res.tr_ask` for every simulated execution
   `res = Live.sim b.family b.client sw` from `SimTraceInv` and `byteRun_consistent`.
2. **`recorded_tr_ask_to_tr_pure_final`**: proves unconditionally from `IffParam.V2.Refine`
   (`accepted_log`, `prep_phases`, `initial_match`, `outside_run`, `reseed_run`, `affine_run`,
   `scalar_log`, `pair_run`, `query_schedule`, `FinalEvidence`, `tracked_openings`,
   `opening_window`, `sweep_width`, `traversal_width`), `SimTraceInv`, and `TxOnly` that
   whenever `¬ TxDigestHit`, `¬ Live.missing`, and `Live.fresh`, any verifier acceptance
   `c.recorded res.tr_ask` transfers directly to `c.recorded res.tr_pure_final`.
3. **`wireAlgorithm` and `wireBatchSteps_le`**: defines the public-data wire-level opening
   extractor depending ONLY on `p : Public h m` and `sw : Live.Tape Npriv Qpriv` (zero secret
   keys, zero fixed payment vector), with `CostM` batch extraction cost bounded by
   `5912 * (Qpriv + 1124 * Npriv) + 99014419355 * k` (`Pin3.runCost`).
4. **`variable_redirectOn_le`** and **`variable_redirectOn_level_le`**: using `C : E.Coupling`
   (the single named honest-user distribution premise), `VisibleRuntimeOn`, `verifier_checked`,
   `wireAccounted`, and named standard Poseidon2-24 assumptions (`OwnerNfPre` + `NullifierCR`,
   or their 128-bit work-curve level forms), proves redirect resistance for arbitrary adaptive
   variable payments **without `E.SerialReduction`, without `E.Reduction`, and without
   `TwoSliceAgreement`**.

Zero `sorry`, zero `native_decide`, zero custom axioms, and zero witness-only liveness rows.
-/

open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

namespace V2.Funds12

open Aeneas Aeneas.Std
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P V2.Funds10
open V2.Compose V2.Funds11 V2.Campaign V2Model V2.SimSound3 V2.ZK3
open V2.ZK3.Campaign.Deferred
open V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.Redirect V2.Redirect2 V2.Cost2

/-! ## 1. Consistency and `P_tx` Disjointness on Simulated Tapes -/

private theorem traceEmbed_tx_eq {P_tx : Store} {tr_a tr_p : Trace}
    (hemb : TraceEmbed P_tx tr_a tr_p) {k : Exchange.Bytes} {d d₀ : RO.Digest}
    (hp : P_tx k = some d₀) (hmem : (k, d) ∈ tr_a) : d = d₀ := by
  induction hemb with
  | nil => cases hmem
  | @cons_tx k' d' _ _ hp' _ ih =>
    rcases List.mem_cons.mp hmem with h0 | htl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
      exact Option.some.inj (hp'.symm.trans hp)
    · exact ih htl
  | @cons_both k' d' _ _ hp' _ _ ih =>
    rcases List.mem_cons.mp hmem with h0 | htl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
      rw [hp] at hp'; cases hp'
    · exact ih htl
  | cons_merkle _ _ _ ih => exact ih hmem

theorem tr_ask_consistent {I V : Type} {n Q : ℕ}
    (family : I → PublicPayment) (client : Client I V n Q) (sw : Live.Tape n Q) :
    V2.Refine.Fwd8.TraceConsistent (Live.sim family client sw).tr_ask := by
  have inv := execSim_invariants v2EquivF_comp family client sw.1 sw.2
  have hcons_final : ∀ k d₁ d₂,
      (k, d₁) ∈ (Live.sim family client sw).tr_pure_final →
      (k, d₂) ∈ (Live.sim family client sw).tr_pure_final → d₁ = d₂ := by
    unfold Live.sim
    rw [execSim_tr_pure_eq_byteRun v2EquivF_comp family client sw.1 sw.2]
    exact byteRun_consistent _ _ _
  have hmid_sub : ∀ kv, kv ∈ (Live.sim family client sw).tr_pure_mid →
      kv ∈ (Live.sim family client sw).tr_pure_final := fun kv hkv => by
    unfold Live.sim at hkv ⊢
    rw [← inv.final_drop] at hkv
    exact List.mem_of_mem_drop hkv
  intro k d₁ d₂ h1 h2
  cases hp : (Live.sim family client sw).P_tx k with
  | some d₀ =>
    exact (traceEmbed_tx_eq inv.embed hp h1).trans (traceEmbed_tx_eq inv.embed hp h2).symm
  | none =>
    have hm1 := traceEmbed_merkle_mem inv.embed hp h1
    have hm2 := traceEmbed_merkle_mem inv.embed hp h2
    exact hcons_final k d₁ d₂ (hmid_sub _ hm1) (hmid_sub _ hm2)

private theorem fresh_initial_not_in_P_tx {I : Type} {family : I → PublicPayment}
    {n r : ℕ} {res : SimExec I} (inv : SimTraceInv family n r res)
    {p' : Payment.Public} {env' : Envelope} {tail : Exchange.Bytes}
    (hfresh : ∀ i ∈ res.qs, publicBytes p' env' ≠ publicBytes (family i).data (family i).envelope)
    (htail : tail.length = 32) :
    res.P_tx (Exchange.header ++ publicBytes p' env' ++ tail) = none := by
  by_contra hne
  obtain ⟨_, _, _, hcase, _⟩ := inv.txOnly _ (Option.isSome_iff_ne_none.mpr hne)
  have hlen : (Exchange.header ++ publicBytes p' env' ++ tail).length =
      Exchange.header.length + 2037 + 32 := by
    rw [List.length_append, List.length_append, (sizes p' env').2, htail]
  rcases hcase with ⟨i, hi, _, hsl⟩ | ⟨h66, _⟩ | ⟨_, hne21, _⟩
  · rw [V2.SimSound.slice_header_publicBytes] at hsl
    exact hfresh i hi hsl
  · rw [hlen, header_length] at h66; omega
  · exact hne21 hlen

private theorem fresh_child_66_not_in_P_tx {I : Type} {family : I → PublicPayment}
    {n r : ℕ} {res : SimExec I} (inv : SimTraceInv family n r res)
    (hnoTx : ¬ TxDigestHit res.toSimState)
    {k : Exchange.Bytes} (h66 : k.length = 66)
    (hd : Exchange.digest k 34 ∈ res.tr_pure_mid.map Prod.snd) :
    res.P_tx k = none := by
  by_contra hne
  obtain ⟨_, _, _, hcase, _⟩ := inv.txOnly k (Option.isSome_iff_ne_none.mpr hne)
  rcases hcase with ⟨_, _, h21, _⟩ | ⟨_, htx⟩ | ⟨hne66, _, _⟩
  · rw [h66, header_length] at h21; omega
  · obtain ⟨kv, hkv, heq⟩ := List.mem_map.mp hd
    exact hnoTx ⟨kv, hkv, heq.symm ▸ htx⟩
  · exact hne66 h66

private theorem fresh_child_0_not_in_P_tx {I : Type} {family : I → PublicPayment}
    {n r : ℕ} {res : SimExec I} (inv : SimTraceInv family n r res)
    (hnoTx : ¬ TxDigestHit res.toSimState)
    {k : Exchange.Bytes} (hne66 : k.length ≠ 66)
    (hne21 : k.length ≠ Exchange.header.length + 2037 + 32)
    (hd : Exchange.digest k 0 ∈ res.tr_pure_mid.map Prod.snd) :
    res.P_tx k = none := by
  by_contra hne
  obtain ⟨_, _, _, hcase, _⟩ := inv.txOnly k (Option.isSome_iff_ne_none.mpr hne)
  rcases hcase with ⟨_, _, h21, _⟩ | ⟨h66, _⟩ | ⟨_, _, htx⟩
  · exact hne21 h21
  · exact hne66 h66
  · obtain ⟨kv, hkv, heq⟩ := List.mem_map.mp hd
    exact hnoTx ⟨kv, hkv, heq.symm ▸ htx⟩

private theorem leaf_or_branch_not_in_P_tx {I : Type} {family : I → PublicPayment}
    {n r : ℕ} {res : SimExec I} (inv : SimTraceInv family n r res)
    {k : Exchange.Bytes} (h : Exchange.leaf k ∨ ∃ l r', k = Exchange.branch l r') :
    res.P_tx k = none := by
  by_contra hne
  obtain ⟨hnl, hnb, _, _, _⟩ := inv.txOnly k (Option.isSome_iff_ne_none.mpr hne)
  rcases h with hl | ⟨l, r', rfl⟩
  · exact hnl hl
  · exact hnb l r' rfl

private theorem digest_octets_append (d : RO.Digest) (suf : Exchange.Bytes) :
    Exchange.digest (octets d ++ suf) 0 = d := by
  have h := V2.ZK3.Hybrid.Lazy.Forest.recover [] suf d
  simpa only [List.nil_append, List.length_nil] using h

private theorem digest_reseed_octets (d : RO.Digest) :
    Exchange.digest (Exchange.reseed ++ octets d) 34 = d := by
  have h := V2.ZK3.Hybrid.Lazy.Forest.recover Exchange.reseed [] d
  simpa only [List.append_nil, reseed_length] using h

/-! ## 2. Key-by-Key Transfer of Verifier Acceptance from `res.tr_ask` to `res.tr_pure_final` -/

section TransferRecorded

variable {I V : Type} {n Q : ℕ}
  (family : I → PublicPayment) (client : Client I V n Q) (sw : Live.Tape n Q)

private theorem sweep_keys_branch {H : Exchange.Bytes → V2.Refine.Block}
    {d nodes xs m ks ans}
    (run : V2.Refine.Sweep H d nodes xs m ks ans) :
    ∀ k ∈ ks, ∃ a b, k = Exchange.branch a b := by
  have hside : ∀ i a b, ∃ x y, V2.Refine.sideKey i a b = Exchange.branch x y := by
    intro i a b
    unfold V2.Refine.sideKey
    split
    · exact ⟨a, b, rfl⟩
    · exact ⟨b, a, rfl⟩
  induction run with
  | finish | short => simp
  | step h _ ih =>
    intro k hk
    rcases List.mem_append.mp hk with hm | hm
    · cases h <;> cases d <;> simp [V2.Refine.calls] at hm <;>
        rcases hm with rfl | rfl <;> first | exact hside _ _ _ | exact ⟨_, _, rfl⟩
    · exact ih k hm

private theorem traverse_keys_branch {H : Exchange.Bytes → V2.Refine.Block}
    {d nodes m xs j ks ans}
    (run : V2.Refine.Traverse H d nodes m xs j ks ans) :
    ∀ k ∈ ks, ∃ a b, k = Exchange.branch a b := by
  induction run with
  | endTree => simp
  | short h => exact sweep_keys_branch h
  | next h _ ih =>
    intro k hk
    rcases List.mem_append.mp hk with hm | hm
    · exact sweep_keys_branch h k hm
    · exact ih k hm

private theorem report_keys_branch {H : Exchange.Bytes → V2.Refine.Block}
    {d nodes xs r q ks result}
    (rep : V2.Refine.Report H d nodes xs r q ks result) :
    ∀ k ∈ ks, ∃ a b, k = Exchange.branch a b := by
  rcases rep with ⟨h, _⟩ | ⟨_, _, h, _⟩ <;> exact traverse_keys_branch h

private theorem child0_step {res : SimExec I} (inv : SimTraceInv family n Q res)
    (hnoTx : ¬ TxDigestHit res.toSimState)
    {H : Exchange.Bytes → V2.Refine.Block}
    {k : Exchange.Bytes} {st : V2.Refine.Block} {suf : Exchange.Bytes}
    (hmem : (k, V2.Refine.value (H k)) ∈ res.tr_ask)
    (heq : k = octets (V2.Refine.value st) ++ suf)
    (hst : V2.Refine.value st ∈ res.tr_pure_mid.map Prod.snd)
    (hne66 : suf.length ≠ 34) (hne21 : suf.length ≠ 2111) :
    res.P_tx k = none ∧ V2.Refine.value (H k) ∈ res.tr_pure_mid.map Prod.snd := by
  have hlen : k.length = 32 + suf.length := by
    rw [heq, List.length_append, octets_length]
  have hdig : Exchange.digest k 0 = V2.Refine.value st := by
    rw [heq]; exact digest_octets_append _ _
  have hp : res.P_tx k = none :=
    fresh_child_0_not_in_P_tx inv hnoTx (by omega)
      (by rw [header_length]; omega) (by rw [hdig]; exact hst)
  have hm : (k, V2.Refine.value (H k)) ∈ res.tr_pure_mid :=
    traceEmbed_merkle_mem inv.embed hp hmem
  exact ⟨hp, List.mem_map.mpr ⟨_, hm, rfl⟩⟩

private theorem suffix_step {res : SimExec I} (inv : SimTraceInv family n Q res)
    (hnoTx : ¬ TxDigestHit res.toSimState)
    {H : Exchange.Bytes → V2.Refine.Block}
    {d : V2.Refine.Block} {tag : UInt8}
    (hmem : (V2.Refine.suffix d tag, V2.Refine.value (H (V2.Refine.suffix d tag))) ∈ res.tr_ask)
    (hd : V2.Refine.value d ∈ res.tr_pure_mid.map Prod.snd) :
    res.P_tx (V2.Refine.suffix d tag) = none ∧
    V2.Refine.value (H (V2.Refine.suffix d tag)) ∈ res.tr_pure_mid.map Prod.snd := by
  have heq : V2.Refine.suffix d tag = octets (V2.Refine.value d) ++ [tag] := by
    unfold V2.Refine.suffix
    rw [V2.Refine.octets_value]
  exact child0_step family inv hnoTx hmem heq hd (by simp) (by simp)

private theorem absorbKey_eq_octets (st : V2.Refine.State) (row : U8) (data : Slice U8) :
    V2.Refine.absorbKey st row data =
      octets (V2.Refine.value st.state) ++
        ([0, (160 + row.val).toUInt8] ++ le32 data.val.length ++ V2.Refine.bytes data.val) := by
  unfold V2.Refine.absorbKey V2.Refine.frame
  rw [V2.Refine.octets_value]

private theorem tagged_len_ne : ∀ j : Fin 27,
    (V2.Refine.tagged (UScalar.ofNatCore j.val (by change j.val < 256; omega))).2.val ≠ 27 ∧
    (V2.Refine.tagged (UScalar.ofNatCore j.val (by change j.val < 256; omega))).2.val ≠ 2104 := by
  decide

private theorem taggedChain_not_in_P_tx {res : SimExec I} (inv : SimTraceInv family n Q res)
    (hnoTx : ¬ TxDigestHit res.toSimState)
    {H : Exchange.Bytes → V2.Refine.Block} {x : Exchange.Bytes}
    {i m : ℕ} {st last : V2.Refine.Block} {ks : List Exchange.Bytes}
    (hchain : V2.Refine.TaggedChain H x i m st last ks)
    (hst : V2.Refine.value st ∈ res.tr_pure_mid.map Prod.snd)
    (hsub : ∀ k ∈ ks, (k, V2.Refine.value (H k)) ∈ res.tr_ask) :
    (∀ k ∈ ks, res.P_tx k = none) ∧
    V2.Refine.value last ∈ res.tr_pure_mid.map Prod.snd := by
  induction hchain with
  | empty st =>
    refine ⟨?_, hst⟩
    intro _ hk
    cases hk
  | @more i n' st last rest lt valid _ tail ih =>
    have hmem0 : ∀ k ∈ V2.Refine.rowLog H st x i,
        (k, V2.Refine.value (H k)) ∈ res.tr_ask :=
      fun k hk => hsub k (List.mem_append_left _ hk)
    have hmemRest : ∀ k ∈ rest, (k, V2.Refine.value (H k)) ∈ res.tr_ask :=
      fun k hk => hsub k (List.mem_append_right _ hk)
    let k0 := V2.Refine.rowKey st x i
    let d0 := H k0
    have hlogEq : V2.Refine.rowLog H st x i =
        [k0, V2.Refine.suffix d0 1, V2.Refine.suffix d0 2] := rfl
    have hk0Eq : k0 = octets (V2.Refine.value st) ++
        V2.Refine.rowFrame i (V2.Refine.rowRecord x i) := by
      unfold k0 V2.Refine.rowKey
      rw [V2.Refine.octets_value]
    have hrecLen : (V2.Refine.rowRecord x i).length = 5 + (V2.Refine.tagged i).2.val :=
      valid.1
    have htagLen : (V2.Refine.tagged i).2.val ≠ 27 ∧
        (V2.Refine.tagged i).2.val ≠ 2104 := by
      have hi : i.val < 27 := lt
      have heqi : i = UScalar.ofNatCore i.val (by change i.val < 256; omega) := by
        apply UScalar.val_eq_imp
        rfl
      rw [heqi]
      exact tagged_len_ne ⟨i.val, hi⟩
    have hsufLen : (V2.Refine.rowFrame i (V2.Refine.rowRecord x i)).length =
        7 + (V2.Refine.tagged i).2.val := by
      unfold V2.Refine.rowFrame
      simp only [List.length_append, List.length_cons, List.length_nil, hrecLen]
      omega
    obtain ⟨hp0, hd0⟩ := child0_step family inv hnoTx
      (hmem0 k0 (by rw [hlogEq]; exact List.mem_cons_self))
      hk0Eq hst (by omega) (by omega)
    obtain ⟨hp1, _⟩ := suffix_step family inv hnoTx
      (hmem0 _ (by rw [hlogEq]; exact List.mem_cons_of_mem _ List.mem_cons_self)) hd0
    obtain ⟨hp2, hd2⟩ := suffix_step family inv hnoTx
      (hmem0 _ (by rw [hlogEq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      hd0
    obtain ⟨hpRest, hlast⟩ := ih hd2 hmemRest
    refine ⟨fun k hk => ?_, hlast⟩
    rcases List.mem_append.mp hk with hhead | htl
    · rw [hlogEq] at hhead
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hhead
      rcases hhead with rfl | rfl | rfl
      · exact hp0
      · exact hp1
      · exact hp2
    · exact hpRest k htl

private theorem queryCalls_not_in_P_tx {res : SimExec I} (inv : SimTraceInv family n Q res)
    (hnoTx : ¬ TxDigestHit res.toSimState)
    {H : Exchange.Bytes → V2.Refine.Block}
    (p : ℕ) (d : V2.Refine.Block)
    (hd : V2.Refine.value d ∈ res.tr_pure_mid.map Prod.snd)
    (hsub : ∀ k ∈ V2.Refine.queryCalls H p d, (k, V2.Refine.value (H k)) ∈ res.tr_ask) :
    (∀ k ∈ V2.Refine.queryCalls H p d, res.P_tx k = none) ∧
    V2.Refine.value (V2.Refine.afterBlocks H p d) ∈ res.tr_pure_mid.map Prod.snd := by
  induction p generalizing d with
  | zero =>
    refine ⟨?_, hd⟩
    intro _ hk
    cases hk
  | succ p ih =>
    simp only [V2.Refine.queryCalls, V2.Refine.afterBlocks] at hsub ⊢
    obtain ⟨hp1, _⟩ := suffix_step family inv hnoTx
      (hsub _ List.mem_cons_self) hd
    obtain ⟨hp2, hd2⟩ := suffix_step family inv hnoTx
      (hsub _ (List.mem_cons_of_mem _ List.mem_cons_self)) hd
    obtain ⟨hpRest, hlast⟩ := ih _ hd2
      (fun k hk => hsub k (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk)))
    refine ⟨fun k hk => ?_, hlast⟩
    rcases List.mem_cons.mp hk with rfl | hk1
    · exact hp1
    · rcases List.mem_cons.mp hk1 with rfl | hk2
      · exact hp2
      · exact hpRest k hk2

private theorem readFinal_not_in_P_tx {res : SimExec I} (inv : SimTraceInv family n Q res)
    (hnoTx : ¬ TxDigestHit res.toSimState)
    {H : Exchange.Bytes → V2.Refine.Block} {cert : Exchange.Bytes}
    (cnt idx : ℕ) (t : V2.Refine.State) (v : G)
    (ht : V2.Refine.value t.state ∈ res.tr_pure_mid.map Prod.snd)
    (hsub : ∀ k ∈ (V2.Refine.readFinal H cert cnt idx t v).calls,
      (k, V2.Refine.value (H k)) ∈ res.tr_ask) :
    ∀ k ∈ (V2.Refine.readFinal H cert cnt idx t v).calls, res.P_tx k = none := by
  induction cnt generalizing idx t v with
  | zero =>
    intro k hk
    simp [V2.Refine.readFinal] at hk
  | succ cnt ih =>
    unfold V2.Refine.readFinal at hsub ⊢
    dsimp only at hsub ⊢
    split at hsub
    · rename_i hwf
      simp only [hwf, ↓reduceIte]
      have hlenX : (slice cert (80 * idx) 80).length = 80 := by
        have hdrop : ((slice cert (80 * idx) 80).drop 40).length = 40 := hwf.2.1
        rw [List.length_drop] at hdrop
        omega
      let k0 := V2.Refine.roundKey t idx (slice cert (80 * idx) 80)
      let d0 := H k0
      have hk0Eq : k0 = octets (V2.Refine.value t.state) ++
          ([0, (210 + idx).toUInt8] ++ le32 80 ++ slice cert (80 * idx) 80) := rfl
      have hsufLen : ([0, (210 + idx).toUInt8] ++ le32 80 ++ slice cert (80 * idx) 80).length = 86 := by
        simp only [List.length_append, List.length_cons, List.length_nil, le32_length, hlenX]
      obtain ⟨hp0, hd0⟩ := child0_step family inv hnoTx
        (hsub _ List.mem_cons_self) hk0Eq ht (by omega) (by omega)
      obtain ⟨hp1, _⟩ := suffix_step family inv hnoTx
        (hsub _ (List.mem_cons_of_mem _ List.mem_cons_self)) hd0
      obtain ⟨hp2, hd2⟩ := suffix_step family inv hnoTx
        (hsub _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hd0
      have hpTail := ih (idx + 1) { t with state := H (V2.Refine.suffix d0 2) }
        (V2.Refine.evaluate (slice cert (80 * idx) 80) v
          (V2.Refine.ordinaryCoin H d0)) hd2
        (fun k hk => hsub k (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk))))
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk1
      · exact hp0
      · rcases List.mem_cons.mp hk1 with rfl | hk2
        · exact hp1
        · rcases List.mem_cons.mp hk2 with rfl | hk3
          · exact hp2
          · exact hpTail k hk3
    · rename_i hwf
      simp only [hwf, ↓reduceIte]
      intro k hk
      cases hk

private theorem sectionAt_length {b data : Slice U8} {i j : Usize}
    (len : b.val.length = 65372) (le : i.val ≤ j.val) (bound : j.val ≤ 65372)
    (read : V2.Refine.sectionAt b i j = Result.ok data) :
    data.val.length = j.val - i.val := by
  obtain ⟨s, e, l, _⟩ := V2.Refine.region b i j (j.val - i.val) (by omega) (by omega)
  have eq : s = data := by rw [← Result.ok.injEq, ← e]; exact read
  exact eq ▸ l

/-- Helper for Step A (`pre` keys) parameterized over an abstract `res : SimExec I`
so the kernel never unfolds `Live.sim` / `execSim` / `v2EquivF_comp`. -/
private theorem pre_not_in_P_tx {res : SimExec I} (inv : SimTraceInv family n Q res)
    (hnoTx : ¬ TxDigestHit res.toSimState)
    {a : Offer} {c : Call}
    (hfresh : ∀ i ∈ res.qs, publicBytes a.pay a.env ≠ publicBytes (family i).data (family i).envelope)
    {H : Exchange.Bytes → V2.Refine.Block} (hshaH : IffParam.V2.Refine.SHA H H)
    {p : AspisV2.aspis_r1_cost_probe.f5w24_verify.PreparedF5W24}
    {g : Std.Array AspisV2.aspis_core.field.decic.Decic 30#usize}
    {pre : List Exchange.Bytes}
    (hlen : c.proof.val.length = 65372)
    (hpubMatch : V2.Refine.OnlineProof.PublicMatch c.pub (some c.slices) (publicBytes a.pay a.env))
    (hprep : IffParam.V2.Refine.Returns H H
      (IffParam.V2.Refine.Observed.PreparedF5W24_from_proof_with_slices H c.pub (some c.slices) c.proof ()
        (Array.repeat 30#usize AspisV2.aspis_core.field.decic.Decic.ZERO))
      (core.result.Result.Ok p, g) pre)
    (hsubPre : ∀ k ∈ pre, (k, V2.Refine.value (H k)) ∈ res.tr_ask) :
    (∀ k ∈ pre, res.P_tx k = none) ∧
    V2.Refine.value p.state ∈ res.tr_pure_mid.map Prod.snd := by
  have hphases := IffParam.V2.Refine.prep_phases H H hshaH c.pub (some c.slices) c.proof () _ _ p _
    hlen hprep
  obtain ⟨_, hheadPre⟩ := IffParam.V2.Refine.OnlineProof.initial_match H hshaH hpubMatch hlen hprep
  obtain ⟨initial, vals, tail, last, seed, ood, inactive, first, second, final,
    st, t₁, t₂, t₃, t₄, t₅, t₆, u, v, win, eo, ed, ef, ec, el, _, hpst,
    l27, seedCalls, l30, l31, l32, l33, l34, l35,
    r27, rseed, r30, r31, r32, r33, r34, r35, hpreEq⟩ := hphases
  obtain ⟨init, tagged, _, rfl, _, hchain, htailRec, _, _⟩ := win
  -- 1. Initial key `init`:
  have hinitEq : init = Exchange.header ++ publicBytes a.pay a.env ++
      slice (V2.Refine.bytes c.proof.val) 16 32 := by
    rw [hpreEq, List.cons_append, List.head?_cons, Option.some.injEq] at hheadPre
    exact hheadPre
  have hsliceLen : (slice (V2.Refine.bytes c.proof.val) 16 32).length = 32 := by
    simp only [slice, List.length_take, List.length_drop, V2.Refine.bytes_length, hlen]
    omega
  have hinitNone : res.P_tx init = none := by
    rw [hinitEq]
    exact fresh_initial_not_in_P_tx inv hfresh hsliceLen
  have hinitMem : (init, V2.Refine.value (H init)) ∈ res.tr_ask :=
    hsubPre init (by rw [hpreEq]; exact List.mem_append_left _ List.mem_cons_self)
  have hinitMid : V2.Refine.value (H init) ∈ res.tr_pure_mid.map Prod.snd :=
    List.mem_map.mpr ⟨_, traceEmbed_merkle_mem inv.embed hinitNone hinitMem, rfl⟩
  -- 2. `tagged` (27 rows via `TaggedChain`):
  obtain ⟨htaggedNone, hlastMid⟩ := taggedChain_not_in_P_tx family inv hnoTx hchain hinitMid
    (fun k hk => hsubPre k (by rw [hpreEq]; exact List.mem_append_left _ (List.mem_cons_of_mem _ hk)))
  -- 3. `l27` (`sample_ood_f_simul`) and `seedCalls` (`TranscriptF5_new .S2`):
  have hsub27 : ∀ k ∈ l27, (k, V2.Refine.value (H k)) ∈ res.tr_ask := fun k hk =>
    hsubPre k (by rw [hpreEq]; exact List.mem_append_right _ (List.mem_append_left _ hk))
  have hsubSeed : ∀ k ∈ seedCalls, (k, V2.Refine.value (H k)) ∈ res.tr_ask := fun k hk =>
    hsubPre k (by rw [hpreEq]; exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hk)))
  obtain ⟨_, _, _, a27, b27, c27, _, _, _, _, _, rfl, hl27Eq⟩ :=
    IffParam.V2.Refine.outside_run H hshaH () _ _ r27
  obtain ⟨rfl, hseedEq⟩ := IffParam.V2.Refine.Returns.same H rseed (IffParam.V2.Refine.reseed_run H H hshaH () _)
  have hr27Eq : V2.Refine.row27 last tail =
      octets (V2.Refine.value last) ++ ([0, 187] ++ V2.Refine.bytes tail.val) := by
    unfold V2.Refine.row27
    rw [V2.Refine.octets_value]
    simp only [List.append_assoc]
  have htailBytesLen : ([0, 187] ++ V2.Refine.bytes tail.val).length = 2407 := by
    rw [htailRec]
    unfold V2.Refine.rowRecord
    simp only [List.length_append, List.length_cons, List.length_nil, slice,
      List.length_take, List.length_drop, V2.Refine.bytes_length, hlen,
      V2.Refine.tagged]
    change 2 + min (5 + 2400) (65372 - recordOffset 27) = 2407
    have hro : recordOffset 27 = 5635 := by decide
    omega
  obtain ⟨hp27_0, hd27⟩ := child0_step family inv hnoTx
    (hsub27 _ (by rw [hl27Eq]; exact List.mem_cons_self))
    hr27Eq hlastMid (by omega) (by omega)
  have hretNone : ∀ k ∈ V2.Refine.retries (H (V2.Refine.row27 last tail)) a27 b27 c27,
      res.P_tx k = none := by
    intro k hk
    have hkm := hsub27 k (by rw [hl27Eq]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hk))
    unfold V2.Refine.retries V2.Refine.attempts at hk
    simp only [List.mem_append, List.mem_map] at hk
    rcases hk with (⟨j, _, rfl⟩ | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩ <;>
      exact (child0_step family inv hnoTx hkm
        (by unfold V2.Refine.attemptKey; rw [V2.Refine.octets_value])
        hd27 (by simp) (by simp)).1
  have hstKeyEq : V2.Refine.stateKey (H (V2.Refine.row27 last tail)) a27 b27 c27 =
      octets (V2.Refine.value (H (V2.Refine.row27 last tail))) ++
        [2, V2.Refine.byte a27, V2.Refine.byte b27, V2.Refine.byte c27] := by
    unfold V2.Refine.stateKey
    rw [V2.Refine.octets_value]
  obtain ⟨hp27_st, hseedMid⟩ := child0_step family inv hnoTx
    (hsub27 _ (by rw [hl27Eq]; exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)))
    hstKeyEq hd27 (by simp) (by simp)
  have hseedKeyEq : V2.Refine.seedKey
      (H (V2.Refine.stateKey (H (V2.Refine.row27 last tail)) a27 b27 c27)) =
      Exchange.reseed ++ octets (V2.Refine.value
        (H (V2.Refine.stateKey (H (V2.Refine.row27 last tail)) a27 b27 c27))) := by
    unfold V2.Refine.seedKey
    rw [V2.Refine.octets_value]
  have hseedNone : res.P_tx (V2.Refine.seedKey
      (H (V2.Refine.stateKey (H (V2.Refine.row27 last tail)) a27 b27 c27))) = none := by
    rw [hseedKeyEq]
    apply fresh_child_66_not_in_P_tx inv hnoTx
    · rw [List.length_append, reseed_length, octets_length]
    · rw [digest_reseed_octets]; exact hseedMid
  have hstMid : V2.Refine.value
      (H (V2.Refine.seedKey
        (H (V2.Refine.stateKey (H (V2.Refine.row27 last tail)) a27 b27 c27)))) ∈
      res.tr_pure_mid.map Prod.snd :=
    List.mem_map.mpr ⟨_, traceEmbed_merkle_mem inv.embed hseedNone
      (hsubSeed _ (by rw [hseedEq]; exact List.mem_cons_self)), rfl⟩
  -- 4. `l30` (`TranscriptF5_sample_affine_g`, `ood` length 1800):
  have hsub30 : ∀ k ∈ l30, (k, V2.Refine.value (H k)) ∈ res.tr_ask := fun k hk =>
    hsubPre k (by rw [hpreEq]; simp only [List.mem_append, List.mem_cons, hk, true_or, or_true])
  have hoodLen : ood.val.length = 1800 :=
    sectionAt_length hlen (by change 8040 ≤ 9840; omega) (by change 9840 ≤ 65372; omega) eo
  let stSeed : V2.Refine.State :=
    ⟨H (V2.Refine.seedKey (H (V2.Refine.stateKey (H (V2.Refine.row27 last tail)) a27 b27 c27))), ()⟩
  obtain ⟨_, hr30', _⟩ := IffParam.V2.Refine.affine_run H H hshaH stSeed ood (by omega)
  obtain ⟨heq30, hl30Eq⟩ := IffParam.V2.Refine.Returns.same H r30 hr30'
  have ht1Eq := (Prod.mk.inj heq30).2
  have hk30Mem : (V2.Refine.absorbKey stSeed 30#u8 ood,
      V2.Refine.value (H (V2.Refine.absorbKey stSeed 30#u8 ood))) ∈ res.tr_ask :=
    hsub30 _ (by rw [hl30Eq]; exact List.mem_cons_self)
  have hk30Eq := absorbKey_eq_octets stSeed 30#u8 ood
  obtain ⟨hp30_0, hd30⟩ := child0_step family inv hnoTx hk30Mem hk30Eq hstMid
    (by simp only [List.length_append, List.length_cons, List.length_nil, le32_length, V2.Refine.bytes_length, hoodLen]; omega)
    (by simp only [List.length_append, List.length_cons, List.length_nil, le32_length, V2.Refine.bytes_length, hoodLen]; omega)
  have haffNone : ∀ k ∈ V2.Refine.affineCalls (H (V2.Refine.absorbKey stSeed 30#u8 ood)),
      res.P_tx k = none := by
    intro k hk
    have hkm := hsub30 k (by rw [hl30Eq]; simp only [List.mem_append, List.mem_cons, hk, true_or, or_true])
    unfold V2.Refine.affineCalls at hk
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hk
    obtain ⟨j, _, rfl | rfl⟩ := hk <;>
      exact (child0_step family inv hnoTx hkm
        (st := H (V2.Refine.absorbKey stSeed 30#u8 ood))
        (suf := [1, (j + 1).toUInt8, _]) rfl hd30 (by simp) (by simp)).1
  obtain ⟨hp30_end, ht1Mid⟩ := suffix_step family inv hnoTx
    (hsub30 (V2.Refine.suffix (H (V2.Refine.absorbKey stSeed 30#u8 ood)) 2)
      (by rw [hl30Eq]; simp only [List.mem_append, List.mem_cons, true_or, or_true])) hd30
  have ht1StateMid : V2.Refine.value t₁.state ∈ res.tr_pure_mid.map Prod.snd := by
    rw [ht1Eq]; exact ht1Mid
  -- 5. `l31` (`TranscriptF5_scalar_f`, `inactive` length 40):
  have hsub31 : ∀ k ∈ l31, (k, V2.Refine.value (H k)) ∈ res.tr_ask := fun k hk =>
    hsubPre k (by rw [hpreEq]; simp only [List.mem_append, List.mem_cons, hk, true_or, or_true])
  have hinLen : inactive.val.length = 40 :=
    sectionAt_length hlen (by change 9840 ≤ 9880; omega) (by change 9880 ≤ 65372; omega) ed
  obtain ⟨_, hr31', _, _⟩ := IffParam.V2.Refine.scalar_log H H hshaH t₁ 31#u8 inactive (by omega)
  obtain ⟨heq31, hl31Eq⟩ := IffParam.V2.Refine.Returns.same H r31 hr31'
  have ht2Eq : t₂ = { t₁ with state := H (V2.Refine.suffix (H (V2.Refine.absorbKey t₁ 31#u8 inactive)) 2) } :=
    (Prod.mk.inj heq31).2
  have hk31Mem : (V2.Refine.absorbKey t₁ 31#u8 inactive,
      V2.Refine.value (H (V2.Refine.absorbKey t₁ 31#u8 inactive))) ∈ res.tr_ask :=
    hsub31 _ (by rw [hl31Eq]; exact List.mem_cons_self)
  have hk31Eq := absorbKey_eq_octets t₁ 31#u8 inactive
  obtain ⟨hp31_0, hd31⟩ := child0_step family inv hnoTx hk31Mem hk31Eq ht1StateMid
    (by simp only [List.length_append, List.length_cons, List.length_nil, le32_length, V2.Refine.bytes_length, hinLen]; omega)
    (by simp only [List.length_append, List.length_cons, List.length_nil, le32_length, V2.Refine.bytes_length, hinLen]; omega)
  obtain ⟨hp31_1, _⟩ := suffix_step family inv hnoTx
    (hsub31 (V2.Refine.suffix (H (V2.Refine.absorbKey t₁ 31#u8 inactive)) 1)
      (by rw [hl31Eq]; exact List.mem_cons_of_mem _ List.mem_cons_self)) hd31
  obtain ⟨hp31_2, ht2Mid⟩ := suffix_step family inv hnoTx
    (hsub31 (V2.Refine.suffix (H (V2.Refine.absorbKey t₁ 31#u8 inactive)) 2)
      (by rw [hl31Eq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hd31
  have ht2StateMid : V2.Refine.value t₂.state ∈ res.tr_pure_mid.map Prod.snd := by
    rw [ht2Eq]; exact ht2Mid
  -- 6. `l32` (`TranscriptF5_scalar_g`, `first` length 240):
  have hsub32 : ∀ k ∈ l32, (k, V2.Refine.value (H k)) ∈ res.tr_ask := fun k hk =>
    hsubPre k (by rw [hpreEq]; simp only [List.mem_append, List.mem_cons, hk, true_or, or_true])
  have hfirstLen : first.val.length = 240 :=
    sectionAt_length hlen (by change 9880 ≤ 10120; omega) (by change 10120 ≤ 65372; omega) ef
  obtain ⟨_, hr32'⟩ := IffParam.V2.Refine.pair_run H H hshaH t₂ 32#u8 first (by omega)
  obtain ⟨heq32, hl32Eq⟩ := IffParam.V2.Refine.Returns.same H r32 hr32'
  have ht3Eq : t₃ = { t₂ with state := H (V2.Refine.suffix (H (V2.Refine.absorbKey t₂ 32#u8 first)) 2) } :=
    (Prod.mk.inj heq32).2
  have hk32Mem : (V2.Refine.absorbKey t₂ 32#u8 first,
      V2.Refine.value (H (V2.Refine.absorbKey t₂ 32#u8 first))) ∈ res.tr_ask :=
    hsub32 _ (by rw [hl32Eq]; exact List.mem_cons_self)
  have hk32Eq := absorbKey_eq_octets t₂ 32#u8 first
  obtain ⟨hp32_0, hd32⟩ := child0_step family inv hnoTx hk32Mem hk32Eq ht2StateMid
    (by simp only [List.length_append, List.length_cons, List.length_nil, le32_length, V2.Refine.bytes_length, hfirstLen]; omega)
    (by simp only [List.length_append, List.length_cons, List.length_nil, le32_length, V2.Refine.bytes_length, hfirstLen]; omega)
  have hdbl32None : ∀ k ∈ V2.Refine.doubleCalls (H (V2.Refine.absorbKey t₂ 32#u8 first)),
      res.P_tx k = none := by
    intro k hk
    have hkm := hsub32 k (by rw [hl32Eq]; simp only [List.mem_append, List.mem_cons, hk, true_or, or_true])
    unfold V2.Refine.doubleCalls at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;>
      exact (child0_step family inv hnoTx hkm
        (st := H (V2.Refine.absorbKey t₂ 32#u8 first))
        (suf := [1, _]) rfl hd32 (by simp) (by simp)).1
  obtain ⟨hp32_end, ht3Mid⟩ := suffix_step family inv hnoTx
    (hsub32 (V2.Refine.suffix (H (V2.Refine.absorbKey t₂ 32#u8 first)) 2)
      (by rw [hl32Eq]; simp only [List.mem_append, List.mem_cons, true_or, or_true])) hd32
  have ht3StateMid : V2.Refine.value t₃.state ∈ res.tr_pure_mid.map Prod.snd := by
    rw [ht3Eq]; exact ht3Mid
  -- 7. `l33` (`TranscriptF5_scalar_g`, `second` length 272):
  have hsub33 : ∀ k ∈ l33, (k, V2.Refine.value (H k)) ∈ res.tr_ask := fun k hk =>
    hsubPre k (by rw [hpreEq]; simp only [List.mem_append, List.mem_cons, hk, true_or, or_true])
  have hsecLen : second.val.length = 272 :=
    sectionAt_length hlen (by change 10120 ≤ 10392; omega) (by change 10392 ≤ 65372; omega) ec
  obtain ⟨_, hr33'⟩ := IffParam.V2.Refine.pair_run H H hshaH t₃ 33#u8 second (by omega)
  obtain ⟨heq33, hl33Eq⟩ := IffParam.V2.Refine.Returns.same H r33 hr33'
  have ht4Eq : t₄ = { t₃ with state := H (V2.Refine.suffix (H (V2.Refine.absorbKey t₃ 33#u8 second)) 2) } :=
    (Prod.mk.inj heq33).2
  have hk33Mem : (V2.Refine.absorbKey t₃ 33#u8 second,
      V2.Refine.value (H (V2.Refine.absorbKey t₃ 33#u8 second))) ∈ res.tr_ask :=
    hsub33 _ (by rw [hl33Eq]; exact List.mem_cons_self)
  have hk33Eq := absorbKey_eq_octets t₃ 33#u8 second
  obtain ⟨hp33_0, hd33⟩ := child0_step family inv hnoTx hk33Mem hk33Eq ht3StateMid
    (by simp only [List.length_append, List.length_cons, List.length_nil, le32_length, V2.Refine.bytes_length, hsecLen]; omega)
    (by simp only [List.length_append, List.length_cons, List.length_nil, le32_length, V2.Refine.bytes_length, hsecLen]; omega)
  have hdbl33None : ∀ k ∈ V2.Refine.doubleCalls (H (V2.Refine.absorbKey t₃ 33#u8 second)),
      res.P_tx k = none := by
    intro k hk
    have hkm := hsub33 k (by rw [hl33Eq]; simp only [List.mem_append, List.mem_cons, hk, true_or, or_true])
    unfold V2.Refine.doubleCalls at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;>
      exact (child0_step family inv hnoTx hkm
        (st := H (V2.Refine.absorbKey t₃ 33#u8 second))
        (suf := [1, _]) rfl hd33 (by simp) (by simp)).1
  obtain ⟨hp33_end, ht4Mid⟩ := suffix_step family inv hnoTx
    (hsub33 (V2.Refine.suffix (H (V2.Refine.absorbKey t₃ 33#u8 second)) 2)
      (by rw [hl33Eq]; simp only [List.mem_append, List.mem_cons, true_or, or_true])) hd33
  have ht4StateMid : V2.Refine.value t₄.state ∈ res.tr_pure_mid.map Prod.snd := by
    rw [ht4Eq]; exact ht4Mid
  -- 8. `l34` (`TranscriptF5_queries`, `final` length 2560):
  have hsub34 : ∀ k ∈ l34, (k, V2.Refine.value (H k)) ∈ res.tr_ask := fun k hk =>
    hsubPre k (by rw [hpreEq]; simp only [List.mem_append, List.mem_cons, hk, true_or, or_true])
  have hfinLen : final.val.length = 2560 :=
    sectionAt_length hlen (by change 10392 ≤ 12952; omega) (by change 12952 ≤ 65372; omega) el
  obtain ⟨_, _, lastScan, hr34', _⟩ := IffParam.V2.Refine.query_schedule H H hshaH t₄ final (by omega)
  obtain ⟨heq34, hl34Eq⟩ := IffParam.V2.Refine.Returns.same H r34 hr34'
  have ht5Eq : t₅ = { t₄ with state := (V2.Refine.afterBlocks H (lastScan.val + 1)
      (H (V2.Refine.absorbKey t₄ 34#u8 final))) } :=
    (Prod.mk.inj heq34).2
  have hk34Mem : (V2.Refine.absorbKey t₄ 34#u8 final,
      V2.Refine.value (H (V2.Refine.absorbKey t₄ 34#u8 final))) ∈ res.tr_ask :=
    hsub34 _ (by rw [hl34Eq]; exact List.mem_cons_self)
  have hk34Eq := absorbKey_eq_octets t₄ 34#u8 final
  obtain ⟨hp34_0, hd34⟩ := child0_step family inv hnoTx hk34Mem hk34Eq ht4StateMid
    (by simp only [List.length_append, List.length_cons, List.length_nil, le32_length, V2.Refine.bytes_length, hfinLen]; omega)
    (by simp only [List.length_append, List.length_cons, List.length_nil, le32_length, V2.Refine.bytes_length, hfinLen]; omega)
  obtain ⟨hqNone, ht5Mid⟩ := queryCalls_not_in_P_tx family inv hnoTx
    (lastScan.val + 1) _ hd34 (fun k hk => hsub34 k (by rw [hl34Eq]; exact List.mem_cons_of_mem _ hk))
  have ht5StateMid : V2.Refine.value t₅.state ∈ res.tr_pure_mid.map Prod.snd := by
    rw [ht5Eq]; exact ht5Mid
  -- 9. `l35` (`TranscriptF5_scalar_f`, empty slice length 0):
  have hsub35 : ∀ k ∈ l35, (k, V2.Refine.value (H k)) ∈ res.tr_ask := fun k hk =>
    hsubPre k (by rw [hpreEq]; simp only [List.mem_append, List.mem_cons, hk, or_true])
  obtain ⟨_, hr35', _, _⟩ := IffParam.V2.Refine.scalar_log H H hshaH t₅ 35#u8
    (Array.to_slice (Std.Array.empty U8)) (by simp)
  obtain ⟨heq35, hl35Eq⟩ := IffParam.V2.Refine.Returns.same H r35 hr35'
  have ht6Eq : t₆ = { t₅ with state := H (V2.Refine.suffix
      (H (V2.Refine.absorbKey t₅ 35#u8 (Array.to_slice (Std.Array.empty U8)))) 2) } :=
    (Prod.mk.inj heq35).2
  have hk35Mem : (V2.Refine.absorbKey t₅ 35#u8 (Array.to_slice (Std.Array.empty U8)),
      V2.Refine.value (H (V2.Refine.absorbKey t₅ 35#u8 (Array.to_slice (Std.Array.empty U8))))) ∈ res.tr_ask :=
    hsub35 _ (by rw [hl35Eq]; exact List.mem_cons_self)
  have hk35Eq := absorbKey_eq_octets t₅ 35#u8 (Array.to_slice (Std.Array.empty U8))
  obtain ⟨hp35_0, hd35⟩ := child0_step family inv hnoTx hk35Mem hk35Eq ht5StateMid
    (by simp only [List.length_append, List.length_cons, List.length_nil, le32_length, V2.Refine.bytes_length]; simp)
    (by simp only [List.length_append, List.length_cons, List.length_nil, le32_length, V2.Refine.bytes_length]; simp)
  obtain ⟨hp35_1, _⟩ := suffix_step family inv hnoTx
    (hsub35 (V2.Refine.suffix (H (V2.Refine.absorbKey t₅ 35#u8 (Array.to_slice (Std.Array.empty U8)))) 1)
      (by rw [hl35Eq]; exact List.mem_cons_of_mem _ List.mem_cons_self)) hd35
  obtain ⟨hp35_2, ht6Mid⟩ := suffix_step family inv hnoTx
    (hsub35 (V2.Refine.suffix (H (V2.Refine.absorbKey t₅ 35#u8 (Array.to_slice (Std.Array.empty U8)))) 2)
      (by rw [hl35Eq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hd35
  have hpMid : V2.Refine.value p.state ∈ res.tr_pure_mid.map Prod.snd := by
    rw [hpst, ht6Eq]; exact ht6Mid
  refine ⟨fun k hk => ?_, hpMid⟩
  rw [hpreEq] at hk
  simp only [List.mem_append, List.mem_cons] at hk
  rcases hk with (rfl | hk) | hk | hk | hk | hk | hk | hk | hk | hk
  · exact hinitNone
  · exact htaggedNone k hk
  · rw [hl27Eq] at hk
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | hk | rfl
    · exact hp27_0
    · exact hretNone k hk
    · exact hp27_st
  · rw [hseedEq, List.mem_singleton] at hk; subst hk; exact hseedNone
  · rw [hl30Eq] at hk
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | hk | rfl
    · exact hp30_0
    · exact haffNone k hk
    · exact hp30_end
  · rw [hl31Eq] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact hp31_0
    · exact hp31_1
    · exact hp31_2
  · rw [hl32Eq] at hk
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | hk | rfl
    · exact hp32_0
    · exact hdbl32None k hk
    · exact hp32_end
  · rw [hl33Eq] at hk
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | hk | rfl
    · exact hp33_0
    · exact hdbl33None k hk
    · exact hp33_end
  · rw [hl34Eq] at hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact hp34_0
    · exact hqNone k hk
  · rw [hl35Eq] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact hp35_0
    · exact hp35_1
    · exact hp35_2

/-- Abstract core of `recorded_tr_ask_to_tr_pure_final`, parameterized over `(res : SimExec I)`
so the kernel never unfolds `Live.sim` / `execSim` / `v2EquivF_comp`. -/
private theorem recorded_tr_ask_to_tr_pure_final_aux
    {res : SimExec I} (inv : SimTraceInv family n Q res)
    (hcons_ask : V2.Refine.Fwd8.TraceConsistent res.tr_ask)
    (hcons_final : V2.Refine.Fwd8.TraceConsistent res.tr_pure_final)
    (hmid_sub : ∀ kv, kv ∈ res.tr_pure_mid → kv ∈ res.tr_pure_final)
    {a : Offer} {c : Call}
    (hnoTx : ¬ TxDigestHit res.toSimState)
    (hfresh : ∀ i ∈ res.qs, publicBytes a.pay a.env ≠ publicBytes (family i).data (family i).envelope)
    (hcommon : V2.Refine.Iff.CommonCaller c.pub (some c.slices) a.pay a.env)
    (hrec : c.recorded res.tr_ask) :
    c.recorded res.tr_pure_final := by
  let H := V2.Refine.completion res.tr_ask
  have ht : V2.Refine.Rev.TraceSound H res.tr_ask :=
    V2.Refine.Iff.traceSound_completion hcons_ask
  have hshaH : IffParam.V2.Refine.SHA H H := V2.Refine.Iff.param_sha_iff H
  have hbridge := IffParam.V2.Refine.Iff.recordedHandler_iff_sha_contains H hshaH hcons_ask ht
    (pub := c.pub) (o := some c.slices) (b := c.proof) (s := ())
  have hdispAsk : IffParam.V2.Refine.dispatch H (V2.Refine.Fwd8.recordedHandler res.tr_ask) =
      V2.Refine.dispatch (V2.Refine.Fwd8.recordedHandler res.tr_ask) := rfl
  rw [hdispAsk] at hbridge
  obtain ⟨okH, hsubReq, ps, ev, hlog, hkeys⟩ := hbridge.mp hrec
  have hsubAll : ∀ k ∈ ps.map V2.Refine.keyBytes, (k, V2.Refine.value (H k)) ∈ res.tr_ask := by
    intro k hk
    rw [hkeys] at hk
    exact hsubReq k hk
  have hvalid := IffParam.V2.Refine.verifier_format H c.pub (some c.slices) c.proof () okH
  have hlen : c.proof.val.length = 65372 := by
    have h1 := hvalid.1.1
    rw [V2.Refine.bytes_length] at h1
    exact h1
  obtain ⟨p, g, msg, claim, rhs, geo, cert, w, root, lines, pre, mid, horder, hprep, hsampled,
    hrel, htrees, hce, hfin⟩ :=
    IffParam.V2.Refine.accepted_log H H hshaH c.pub (some c.slices) c.proof () ps ev
  have hphases := IffParam.V2.Refine.prep_phases H H hshaH c.pub (some c.slices) c.proof () _ _ p _
    hlen hprep
  have hcoins := IffParam.V2.Refine.prepared_coins H hshaH hphases hlen
  have hcp := IffParam.V2.Refine.prepared_canonical H H hshaH c.pub (some c.slices) c.proof () _ g p
    pre hvalid hcoins.1 hprep
  have hcr := V2.Refine.relation_canonical hcoins hrel
  obtain ⟨_, _, _, _, hfinal⟩ := hfin hcp hcoins.2.2.1 hcr
  have hpubMatch : V2.Refine.OnlineProof.PublicMatch c.pub (some c.slices)
      (publicBytes a.pay a.env) :=
    V2.Refine.Iff.inputBytesMatch_implies_publicMatch hcommon.1
  have hsubPre : ∀ k ∈ pre, (k, V2.Refine.value (H k)) ∈ res.tr_ask := fun k hk =>
    hsubAll k (by rw [horder]; exact List.mem_append_left _ (List.mem_append_left _ hk))
  have hsubMid : ∀ k ∈ mid, (k, V2.Refine.value (H k)) ∈ res.tr_ask := fun k hk =>
    hsubAll k (by rw [horder]; exact List.mem_append_left _ (List.mem_append_right _ hk))
  -- Step A: `pre`
  obtain ⟨hpreNone, hpStateMid⟩ := pre_not_in_P_tx family inv hnoTx hfresh hshaH hlen hpubMatch hprep hsubPre
  -- Step B: `mid` (`FinalEvidence`)
  have hmidNone : ∀ k ∈ mid, res.P_tx k = none := by
    obtain ⟨data, _, _, _, _, _, _, _, _, _, hmidEq, _, _, _, _, _, _⟩ := hfinal
    let st0 : V2.Refine.State := { state := p.state, hash := () }
    let rowC := AspisV2.aspis_r1_cost_probe.f5w24_one_tx.ROW_CLAIMS
    let k0 := V2.Refine.absorbKey st0 rowC (Array.to_slice data)
    let d0 := H k0
    obtain ⟨hp0, hd0⟩ := child0_step family inv hnoTx
      (hsubMid _ (by rw [hmidEq]; exact List.mem_cons_self))
      (absorbKey_eq_octets st0 rowC (Array.to_slice data)) hpStateMid
      (by simp [le32_length, V2.Refine.bytes_length])
      (by simp [le32_length, V2.Refine.bytes_length])
    obtain ⟨hp1, _⟩ := suffix_step family inv hnoTx
      (hsubMid _ (by rw [hmidEq]; exact List.mem_cons_of_mem _ List.mem_cons_self)) hd0
    obtain ⟨hp2, hd2⟩ := suffix_step family inv hnoTx
      (hsubMid _ (by rw [hmidEq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      hd0
    have hcallsNone := readFinal_not_in_P_tx family inv hnoTx 6 0
      { st0 with state := H (V2.Refine.suffix d0 2) } _ hd2
      (fun k hk => hsubMid k (by rw [hmidEq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk))))
    intro k hk
    rw [hmidEq] at hk
    rcases List.mem_cons.mp hk with rfl | hk1
    · exact hp0
    · rcases List.mem_cons.mp hk1 with rfl | hk2
      · exact hp1
      · rcases List.mem_cons.mp hk2 with rfl | hk3
        · exact hp2
        · exact hcallsNone k hk3
  -- Step C: `callsOf trees H` (Merkle leaves & branches)
  have htreesNone : ∀ k ∈ IffParam.V2.Refine.callsOf H
      (IffParam.V2.Refine.Observed.merged_merkle_f5 H c.proof p root ()) H,
      res.P_tx k = none := by
    rw [IffParam.V2.Refine.Observed.back_merged_merkle_f5] at htrees
    obtain ⟨perm, _, _, _, _, _, _, hpairRep, hsingleRep, hmerkleEq, _⟩ :=
      IffParam.V2.Refine.exact_openings H hshaH () c.proof (by omega) p root lines hsampled.1
        htrees (pre ++ mid)
    have hgood := V2.Refine.opening_valid (V2.Refine.bytes c.proof.val)
      (by simpa [V2.Refine.bytes_length] using (show 32440 ≤ c.proof.val.length by omega))
    intro k hk
    rw [hmerkleEq] at hk
    simp only [V2.Refine.merkleCalls, List.mem_append, V2.Refine.interleaved,
      List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, List.mem_ofFn] at hk
    apply leaf_or_branch_not_in_P_tx inv
    rcases hk with ((⟨j, _, rfl | rfl⟩ | hm) | ⟨j, rfl⟩) | hm
    · exact Or.inl (hgood (perm j)).1
    · exact Or.inl (hgood (perm j)).2.1
    · exact Or.inr (report_keys_branch hpairRep k hm)
    · exact Or.inl (hgood (perm j)).2.2
    · exact Or.inr (report_keys_branch hsingleRep k hm)
  -- Step D: replay `hvis` on `recordedHandler res.tr_pure_final`
  have hallFinal : ∀ k ∈ ps.map V2.Refine.keyBytes,
      (k, V2.Refine.value (H k)) ∈ res.tr_pure_final := by
    intro k hk
    have hnone : res.P_tx k = none := by
      rw [horder] at hk
      simp only [List.mem_append] at hk
      rcases hk with (hk | hk) | hk
      · exact hpreNone k hk
      · exact hmidNone k hk
      · exact htreesNone k hk
    exact hmid_sub _ (traceEmbed_merkle_mem inv.embed hnone (hsubAll k hk))
  have hvis := V2.Refine.Iff.logsWith_to_visits hlog
  have hrun : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
      (IffParam.V2.Refine.dispatch H (V2.Refine.Fwd8.recordedHandler res.tr_pure_final))
      c.pub (some c.slices) c.proof () = Result.ok (.Ok ()) := by
    rw [← IffParam.V2.Refine.dispatch_verify_unobserved_with_slices H,
      ← IffParam.V2.Refine.Explicit.exact_verify_unobserved_with_slices H]
    apply V2.Refine.Fwd8.replay_visits hvis (V2.Refine.Fwd8.recordedHandler res.tr_pure_final)
    intro p hp
    have hmemF := hallFinal (V2.Refine.keyBytes p) hp
    have hseen := V2.Refine.Fwd8.lookup_eq_some_of_mem_consistent hcons_final hmemF
    have hback : V2.Refine.fromDigest (V2.Refine.value (H (V2.Refine.keyBytes p))) =
        H (V2.Refine.keyBytes p) :=
      V2.Refine.value_inj (V2.Refine.fromDigest_value _)
    simp only [V2.Refine.Fwd8.recordedHandler, hseen, hback, V2.Refine.oracle]
  have hdispFin : IffParam.V2.Refine.dispatch H (V2.Refine.Fwd8.recordedHandler res.tr_pure_final) =
      V2.Refine.dispatch (V2.Refine.Fwd8.recordedHandler res.tr_pure_final) := rfl
  rw [hdispFin] at hrun
  exact hrun

/-- **Direct recorded-verifier transfer from `res.tr_ask` to `res.tr_pure_final`**:
on any simulated campaign tape `sw : Live.Tape n Q` avoiding `TxDigestHit` and `Live.missing`,
for EVERY fresh adaptive variable payment `a` (`Live.fresh`), acceptance of the translated
`V2-PIN-5` verifier on the visible trace `res.tr_ask` transfers unconditionally to acceptance
on the pure byte-run trace `res.tr_pure_final`. -/
theorem recorded_tr_ask_to_tr_pure_final
    {a : Offer} {c : Call}
    (hnoTx : ¬ TxDigestHit (Live.sim family client sw).toSimState)
    (hfresh : Live.fresh family (Live.seen family client sw) a)
    (hcommon : V2.Refine.Iff.CommonCaller c.pub (some c.slices) a.pay a.env)
    (_hbytes : V2.Refine.bytes c.proof.val = a.proof)
    (hrec : c.recorded (Live.seen family client sw).1) :
    c.recorded (Live.sim family client sw).tr_pure_final := by
  have inv := execSim_invariants v2EquivF_comp family client sw.1 sw.2
  have hcons_ask : V2.Refine.Fwd8.TraceConsistent (Live.sim family client sw).tr_ask :=
    tr_ask_consistent family client sw
  have hcons_final : V2.Refine.Fwd8.TraceConsistent (Live.sim family client sw).tr_pure_final := by
    change ∀ k d₁ d₂, (k, d₁) ∈ (Live.sim family client sw).tr_pure_final →
      (k, d₂) ∈ (Live.sim family client sw).tr_pure_final → d₁ = d₂
    unfold Live.sim
    rw [execSim_tr_pure_eq_byteRun v2EquivF_comp family client sw.1 sw.2]
    exact byteRun_consistent _ _ _
  have hmid_sub : ∀ kv, kv ∈ (Live.sim family client sw).tr_pure_mid →
      kv ∈ (Live.sim family client sw).tr_pure_final := fun kv hkv => by
    unfold Live.sim at hkv ⊢
    rw [← inv.final_drop] at hkv
    exact List.mem_of_mem_drop hkv
  exact recorded_tr_ask_to_tr_pure_final_aux family inv hcons_ask hcons_final hmid_sub
    hnoTx hfresh hcommon hrec

end TransferRecorded

/-! ## 3. Constructive, Metered Wire-Level Variable-Payment Opening Extractor (`wireAlgorithm`) -/

section VariableExtractor

open V2.Cost V2.Cost.CostM V2.Cost3

variable {R I V : Type} {h m Q k : ℕ}

/-- Metered base-field (`Record.excluded`) membership check on a sampled quintic `F5` element:
an element `y.toF` lies in `Record.excluded = image (algebraMap M F)` iff its four non-constant
limbs vanish (`y.c1 = y.c2 = y.c3 = y.c4 = 0`). Costs `4` comparisons inside `CostM`. -/
def f5IsExcludedM (y : F5) : CostM Bool := do
  tickCmp 4
  CostM.pure (decide (y.c1 = 0 ∧ y.c2 = 0 ∧ y.c3 = 0 ∧ y.c4 = 0))

theorem f5IsExcludedM_cost (y : F5) : (f5IsExcludedM y).cost = OpCost.ofCmp 4 := by
  simp only [f5IsExcludedM, bind_cost, mk_pure_cost, tickCmp, OpCost.add_zero]

theorem f5IsExcludedM_val_iff (y : F5) :
    (f5IsExcludedM y).val = true ↔ y.toF ∈ Record.excluded := by
  simp only [f5IsExcludedM, bind_val, mk_pure_val, tickCmp, decide_eq_true_eq,
    Record.excluded, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨y.c0, ?_⟩
    simp [F5.toF, h1, h2, h3, h4]
  · rintro ⟨c, hc⟩
    let y0 : F5 := ⟨c, 0, 0, 0, 0⟩
    have hy0 : y0.toF = y.toF := by
      simpa [y0, F5.toF] using hc
    have heq : y0 = y := by
      have := congrArg F5.fromF hy0
      rwa [F5.fromF_toF, F5.fromF_toF] at this
    rw [← heq]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- Constructive metered scan for the unique OOD retry counter `stops.outside i : Fin 16` at
row 27: scans `n = 0, 1, ..., 15` against `fwd : ByteTrie Digest`, samples each digest via
`sampleF5M`, and stops at the first `n` whose quintic draw falls outside `Record.excluded`.
Uses zero `Classical.choose` and meters every trie lookup, `sampleF5M`, and comparison. -/
noncomputable def findOutsideLoopM (fwd : ByteTrie RO.Digest) (st : Exchange.Bytes) (i : Fin 3) :
    (rem n : ℕ) → n + rem = 16 → CostM (Option (Fin 16))
  | 0, _, _ => CostM.pure none
  | rem + 1, n, h => do
    match ← ByteTrie.lookupM (st ++ [1, i.val.toUInt8, n.toUInt8]) fwd with
    | none => CostM.pure none
    | some dig => do
      let y ← sampleF5M dig
      let excl ← f5IsExcludedM y
      if excl then findOutsideLoopM fwd st i rem (n + 1) (by omega)
      else CostM.pure (some ⟨n, by omega⟩)

def findOutsideStepCost : OpCost :=
  35 • ByteTrie.stepCost + OpCost.ofRead 1 + sampleF5Cost + OpCost.ofCmp 4

theorem findOutsideLoopM_cost_le (fwd : ByteTrie RO.Digest) (st : Exchange.Bytes)
    (hst : st.length = 32) (i : Fin 3) :
    ∀ (rem n : ℕ) (h : n + rem = 16),
      (findOutsideLoopM fwd st i rem n h).cost ≤ rem • findOutsideStepCost
  | 0, _, _ => by
    simp only [findOutsideLoopM, mk_pure_cost, OpCost.zero_smul]
    exact OpCost.le_refl _
  | rem + 1, n, h => by
    simp only [findOutsideLoopM, bind_cost, OpCost.succ_smul]
    have hlen : (st ++ [1, i.val.toUInt8, n.toUInt8]).length = 35 := by
      simp [hst]
    have hlk : (ByteTrie.lookupM (st ++ [1, i.val.toUInt8, n.toUInt8]) fwd).cost ≤
        35 • ByteTrie.stepCost + OpCost.ofRead 1 := by
      have hl := ByteTrie.lookupM_cost_le (st ++ [1, i.val.toUInt8, n.toUInt8]) fwd
      rwa [hlen] at hl
    have htail :
        (match (ByteTrie.lookupM (st ++ [1, i.val.toUInt8, n.toUInt8]) fwd).val with
         | none => CostM.pure none
         | some dig => do
           let y ← sampleF5M dig
           let excl ← f5IsExcludedM y
           if excl then findOutsideLoopM fwd st i rem (n + 1) (by omega)
           else CostM.pure (some ⟨n, by omega⟩)).cost ≤
        sampleF5Cost + OpCost.ofCmp 4 + rem • findOutsideStepCost := by
      cases (ByteTrie.lookupM (st ++ [1, i.val.toUInt8, n.toUInt8]) fwd).val with
      | none => exact OpCost.zero_le _
      | some dig =>
        rw [bind_cost, sampleF5M_cost, bind_cost, f5IsExcludedM_cost]
        have hbr :
            (if (f5IsExcludedM (sampleF5M dig).val).val = true then
              findOutsideLoopM fwd st i rem (n + 1) (by omega)
             else CostM.pure (some ⟨n, by omega⟩)).cost ≤ rem • findOutsideStepCost := by
          split_ifs
          · exact findOutsideLoopM_cost_le fwd st hst i rem (n + 1) (by omega)
          · exact OpCost.zero_le _
        have h1 := OpCost.add_le_add (OpCost.le_refl sampleF5Cost)
          (OpCost.add_le_add (OpCost.le_refl (OpCost.ofCmp 4)) hbr)
        exact OpCost.le_trans h1 (OpCost.le_refl _ |>.trans_eq (by
          ext <;> simp [OpCost.add_assoc]))
    have hsum := OpCost.add_le_add hlk htail
    exact OpCost.le_trans hsum (OpCost.le_refl _ |>.trans_eq (by
      ext <;> simp [findOutsideStepCost, ByteTrie.stepCost, sampleF5Cost,
        OpCost.ofRead, OpCost.ofCmp] <;> omega))

theorem findOutsideLoopM_val_eq (z : Exchange.Trace) (d : RO.Digest) (i : Fin 3)
    (target : Fin 16)
    (hretry : ∀ j : Fin 16, j ≤ target →
      ∃ v, z.lookup (Exchange.octets d ++ [1, i.val.toUInt8, j.val.toUInt8]) = some v ∧
        (RO.reduce v2EquivF_comp v ∈ Record.excluded ↔ j < target)) :
    ∀ (rem n : ℕ) (h : n + rem = 16), n ≤ target.val →
      (findOutsideLoopM (indexByteTraceM z).val.fwd (Exchange.octets d) i rem n h).val =
        some target
  | 0, n, h, hle => by
    have : target.val < 16 := target.isLt
    omega
  | rem + 1, n, h, hle => by
    let j : Fin 16 := ⟨n, by omega⟩
    have hjle : j ≤ target := hle
    obtain ⟨v, hv, hexcl⟩ := hretry j hjle
    have hlk : (ByteTrie.lookupM (Exchange.octets d ++ [1, i.val.toUInt8, n.toUInt8])
        (indexByteTraceM z).val.fwd).val = some v := by
      rw [indexByteTraceM_fwd_eq_lookup z _ (by simp [Exchange.octets, maxTranscriptQueryBytes])]
      exact hv
    unfold findOutsideLoopM
    rw [bind_val, hlk]
    simp only [bind_val]
    have htest : (f5IsExcludedM (sampleF5M v).val).val = true ↔ n < target.val := by
      rw [f5IsExcludedM_val_iff, sampleF5M_toF, hexcl]
      rfl
    by_cases hlt : n < target.val
    · rw [ite_eq_left (htest.mpr hlt)]
      exact findOutsideLoopM_val_eq z d i target hretry rem (n + 1) (by omega) (by omega)
    · have hfalse : (f5IsExcludedM (sampleF5M v).val).val ≠ true := fun ht => hlt (htest.mp ht)
      rw [ite_eq_right hfalse, mk_pure_val]
      congr 1
      apply Fin.ext
      dsimp only
      omega

/-- Constructive metered row-27 squeeze that recovers `stops.outside` directly from `fwd`
and `d` via `findOutsideLoopM` (zero `stops` parameter, zero `Classical.choose`). -/
noncomputable def squeezeRow27WireM (fwd : ByteTrie RO.Digest) (d : RO.Digest) :
    CostM (Option SqueezeOut) := do
  let st ← octetsM d
  let o0 ← findOutsideLoopM fwd st 0 16 0 rfl
  let o1 ← findOutsideLoopM fwd st 1 16 0 rfl
  let o2 ← findOutsideLoopM fwd st 2 16 0 rfl
  match o0, o1, o2 with
  | some s0, some s1, some s2 => do
    let outside : Fin 3 → Fin 16 := fun i =>
      match i.val with
      | 0 => s0
      | 1 => s1
      | _ => s2
    let adv ← ByteTrie.lookupM
      (st ++ (2 :: List.ofFn fun i : Fin 3 => (outside i).val.toUInt8)) fwd
    match adv with
    | none => CostM.pure none
    | some nxt => do
      let nst ← octetsM nxt
      let res ← ByteTrie.lookupM (Exchange.reseed ++ nst) fwd
      CostM.pure (res.map fun nd => SqueezeOut.mk nd none none)
  | _, _, _ => CostM.pure none

def squeezeRow27WireMaxCost : OpCost :=
  octetsCost + 48 • findOutsideStepCost +
  (36 • ByteTrie.stepCost + OpCost.ofRead 1) + octetsCost +
  (66 • ByteTrie.stepCost + OpCost.ofRead 1)

theorem squeezeRow27WireM_cost_le (fwd : ByteTrie RO.Digest) (d : RO.Digest) :
    (squeezeRow27WireM fwd d).cost ≤ squeezeRow27WireMaxCost := by
  unfold squeezeRow27WireM
  rw [bind_cost, octetsM_cost, bind_cost, bind_cost, bind_cost]
  have hst : (octetsM d).val.length = 32 := by rw [octetsM_val]; simp [Exchange.octets]
  have h0 := findOutsideLoopM_cost_le fwd (octetsM d).val hst 0 16 0 rfl
  have h1 := findOutsideLoopM_cost_le fwd (octetsM d).val hst 1 16 0 rfl
  have h2 := findOutsideLoopM_cost_le fwd (octetsM d).val hst 2 16 0 rfl
  have htail :
      (match (findOutsideLoopM fwd (octetsM d).val 0 16 0 rfl).val,
             (findOutsideLoopM fwd (octetsM d).val 1 16 0 rfl).val,
             (findOutsideLoopM fwd (octetsM d).val 2 16 0 rfl).val with
       | some s0, some s1, some s2 => do
         let outside : Fin 3 → Fin 16 := fun i =>
           match i.val with | 0 => s0 | 1 => s1 | _ => s2
         let adv ← ByteTrie.lookupM
           ((octetsM d).val ++ (2 :: List.ofFn fun i : Fin 3 => (outside i).val.toUInt8)) fwd
         match adv with
         | none => CostM.pure none
         | some nxt => do
           let nst ← octetsM nxt
           let res ← ByteTrie.lookupM (Exchange.reseed ++ nst) fwd
           CostM.pure (res.map fun nd => SqueezeOut.mk nd none none)
       | _, _, _ => CostM.pure none).cost ≤
      (36 • ByteTrie.stepCost + OpCost.ofRead 1) + octetsCost +
        (66 • ByteTrie.stepCost + OpCost.ofRead 1) := by
    cases (findOutsideLoopM fwd (octetsM d).val 0 16 0 rfl).val with
    | none => exact OpCost.zero_le _
    | some s0 =>
      cases (findOutsideLoopM fwd (octetsM d).val 1 16 0 rfl).val with
      | none => exact OpCost.zero_le _
      | some s1 =>
        cases (findOutsideLoopM fwd (octetsM d).val 2 16 0 rfl).val with
        | none => exact OpCost.zero_le _
        | some s2 =>
          rw [bind_cost]
          let outside : Fin 3 → Fin 16 := fun i =>
            match i.val with | 0 => s0 | 1 => s1 | _ => s2
          have hlen1 : ((octetsM d).val ++ (2 :: List.ofFn fun i : Fin 3 =>
              (outside i).val.toUInt8)).length = 36 := by
            rw [octetsM_val]; simp [Exchange.octets]
          have ha1 := ByteTrie.lookupM_cost_le ((octetsM d).val ++ (2 :: List.ofFn fun i : Fin 3 =>
              (outside i).val.toUInt8)) fwd
          rw [hlen1] at ha1
          have ha2 :
              (match (ByteTrie.lookupM ((octetsM d).val ++ (2 :: List.ofFn fun i : Fin 3 =>
                  (outside i).val.toUInt8)) fwd).val with
               | none => CostM.pure none
               | some nxt => do
                 let nst ← octetsM nxt
                 let res ← ByteTrie.lookupM (Exchange.reseed ++ nst) fwd
                 CostM.pure (res.map fun nd => SqueezeOut.mk nd none none)).cost ≤
              octetsCost + (66 • ByteTrie.stepCost + OpCost.ofRead 1) := by
            cases (ByteTrie.lookupM ((octetsM d).val ++ (2 :: List.ofFn fun i : Fin 3 =>
                (outside i).val.toUInt8)) fwd).val with
            | none => exact OpCost.zero_le _
            | some nxt =>
              simp only [bind_cost, mk_pure_cost, octetsM_cost, OpCost.add_zero]
              have hlen2 : (Exchange.reseed ++ (octetsM nxt).val).length = 66 := by
                rw [octetsM_val]; simp [Exchange.reseed, Exchange.octets]; decide
              have hr := ByteTrie.lookupM_cost_le (Exchange.reseed ++ (octetsM nxt).val) fwd
              rw [hlen2] at hr
              exact OpCost.add_le_add (OpCost.le_refl _) hr
          exact OpCost.le_trans (OpCost.add_le_add ha1 ha2) (OpCost.le_refl _ |>.trans_eq (by
            ext <;> simp [OpCost.add_assoc]))
  have hsum := OpCost.add_le_add (OpCost.le_refl octetsCost)
    (OpCost.add_le_add h0 (OpCost.add_le_add h1 (OpCost.add_le_add h2 htail)))
  exact OpCost.le_trans hsum (OpCost.le_refl _ |>.trans_eq (by
    ext <;> simp [squeezeRow27WireMaxCost, findOutsideStepCost, ByteTrie.stepCost,
      octetsCost, sampleF5Cost, OpCost.ofRead, OpCost.ofCmp]))

/-- Constructive metered row-27 replay using `squeezeRow27WireM`. -/
noncomputable def replayRow27WireM (fwd : ByteTrie RO.Digest) (x : Exchange.Bytes)
    (acc : ReplayAcc) : CostM (Option ReplayAcc) := do
  match ← frameBytesM x [] 27 with
  | none => CostM.pure none
  | some f => do
    let st ← octetsM acc.state
    match ← ByteTrie.lookupM (st ++ f) fwd with
    | none => CostM.pure none
    | some absorbed => do
      let sq ← squeezeRow27WireM fwd absorbed
      CostM.pure (sq.map fun out => updateReplayAcc acc 27 absorbed out)

def replayRow27WireMaxCost : OpCost :=
  frameRowMaxCost + octetsCost + (maxTranscriptQueryBytes • ByteTrie.stepCost + OpCost.ofRead 1) +
  squeezeRow27WireMaxCost

theorem replayRow27WireM_cost_le (fwd : ByteTrie RO.Digest) (x : Exchange.Bytes) (acc : ReplayAcc) :
    (replayRow27WireM fwd x acc).cost ≤ replayRow27WireMaxCost := by
  unfold replayRow27WireM
  rw [bind_cost]
  have hf := frameBytesM_cost_le x [] 27
  have htail :
      (match (frameBytesM x [] 27).val with
       | none => CostM.pure none
       | some f => do
         let st ← octetsM acc.state
         match ← ByteTrie.lookupM (st ++ f) fwd with
         | none => CostM.pure none
         | some absorbed => do
           let sq ← squeezeRow27WireM fwd absorbed
           CostM.pure (sq.map fun out => updateReplayAcc acc 27 absorbed out)).cost ≤
      octetsCost + (maxTranscriptQueryBytes • ByteTrie.stepCost + OpCost.ofRead 1) +
        squeezeRow27WireMaxCost := by
    cases hfv : (frameBytesM x [] 27).val with
    | none => exact OpCost.zero_le _
    | some f =>
      have hflen : f.length ≤ 2566 :=
        frameBytes_len_le x [] 27 f ((frameBytesM_val x [] 27).symm.trans hfv)
      rw [bind_cost, octetsM_cost, bind_cost]
      have hklen : ((octetsM acc.state).val ++ f).length ≤ maxTranscriptQueryBytes := by
        rw [octetsM_val]; simp only [List.length_append, Exchange.octets, List.length_ofFn,
          maxTranscriptQueryBytes]; omega
      have hlk := OpCost.le_trans (ByteTrie.lookupM_cost_le ((octetsM acc.state).val ++ f) fwd)
        (OpCost.add_le_add (OpCost.smul_le_smul_right hklen _) (OpCost.le_refl _))
      have hsq :
          (match (ByteTrie.lookupM ((octetsM acc.state).val ++ f) fwd).val with
           | none => CostM.pure none
           | some absorbed => do
             let sq ← squeezeRow27WireM fwd absorbed
             CostM.pure (sq.map fun out => updateReplayAcc acc 27 absorbed out)).cost ≤
          squeezeRow27WireMaxCost := by
        cases (ByteTrie.lookupM ((octetsM acc.state).val ++ f) fwd).val with
        | none => exact OpCost.zero_le _
        | some absorbed =>
          simp only [bind_cost, mk_pure_cost, OpCost.add_zero]
          exact squeezeRow27WireM_cost_le fwd absorbed
      exact OpCost.le_trans (OpCost.add_le_add (OpCost.le_refl _) (OpCost.add_le_add hlk hsq))
        (OpCost.le_refl _ |>.trans_eq (by ext <;> simp [OpCost.add_assoc]))
  exact OpCost.le_trans (OpCost.add_le_add hf htail)
    (OpCost.le_refl _ |>.trans_eq (by ext <;> simp [replayRow27WireMaxCost, OpCost.add_assoc]))

private def dummyStops : Stops := ⟨fun _ => 0, 0⟩

/-- **Constructive, metered wire-only transcript replay inside `CostM`**:
takes ONLY `(fwd, pubBytes, x)` — NO `claims`, NO `stops`, NO `order`, and ZERO
`Classical.choose`. Replays rows `0..26`, discovers `stops.outside` at row 27 via
`replayRow27WireM`, replays rows `30..33`, and calls `finalizeExtractedM`. Because it skips
the 9 trailing rows `34, 35, 49..55` (none of which affect `finalizeExtractedM`), its cost is
strictly below `replayByteTranscriptCost` in every `OpCost` component. -/
noncomputable def replayWireTranscriptM (fwd : ByteTrie RO.Digest)
    (pubBytes x : Exchange.Bytes) : CostM (Option ExtractedTranscript) := do
  let fmt ← checkFormatM pubBytes x
  if !fmt then CostM.pure none
  else do
    let firstDigest ← digestM x 16
    tickRead 2037
    let key0 := Exchange.header ++ pubBytes ++ Exchange.Strict.Sequential.slice x 16 32
    match ← ByteTrie.lookupM key0 fwd with
    | none => CostM.pure none
    | some init => do
      let initAcc : ReplayAcc := ⟨init, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0⟩
      match ← replayRowsM fwd x [] dummyStops (List.range 27) initAcc with
      | none => CostM.pure none
      | some acc26 => do
        match ← replayRow27WireM fwd x acc26 with
        | none => CostM.pure none
        | some acc27 => do
          match ← replayRowsM fwd x [] dummyStops [30, 31, 32, 33] acc27 with
          | none => CostM.pure none
          | some acc33 => do
            let res ← finalizeExtractedM x firstDigest init acc33
            CostM.pure (some res)

private theorem wire_row27_le_9 : replayRow27WireMaxCost ≤ 9 • replayRowMaxCost := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [replayRow27WireMaxCost, squeezeRow27WireMaxCost, findOutsideStepCost,
      frameRowMaxCost_exact.1, replayRowMaxCost_exact.1, octetsCost, ByteTrie.stepCost,
      sampleF5Cost, maxTranscriptQueryBytes, OpCost.ofRead, OpCost.ofCmp]

private theorem wire_total_replay_cost_le :
    checkFormatCost +
      (digestCost +
        (OpCost.ofRead 2037 +
          ((2143 • ByteTrie.stepCost + OpCost.ofRead 1) +
            (27 • replayRowMaxCost +
              ((replayRow27WireMaxCost + 4 • replayRowMaxCost) + finalizeExtractedCost))))) ≤
      replayByteTranscriptCost := by
  have h40 : 27 • replayRowMaxCost + (replayRow27WireMaxCost + 4 • replayRowMaxCost) ≤
      40 • replayRowMaxCost := by
    have h1 := OpCost.add_le_add (OpCost.le_refl (27 • replayRowMaxCost))
      (OpCost.add_le_add wire_row27_le_9 (OpCost.le_refl (4 • replayRowMaxCost)))
    refine OpCost.le_trans h1 (OpCost.le_refl _ |>.trans_eq ?_)
    ext <;> simp <;> omega
  have h41 : 27 • replayRowMaxCost + (replayRow27WireMaxCost + 4 • replayRowMaxCost) ≤
      rowBudget 2594 + 40 • replayRowMaxCost := by
    have h0 := OpCost.add_le_add (OpCost.zero_le (rowBudget 2594)) h40
    rwa [OpCost.zero_add] at h0
  have htail := OpCost.add_le_add h41 (OpCost.le_refl finalizeExtractedCost)
  have hsum := OpCost.add_le_add (OpCost.le_refl checkFormatCost)
    (OpCost.add_le_add (OpCost.le_refl digestCost)
      (OpCost.add_le_add (OpCost.le_refl (OpCost.ofRead 2037))
        (OpCost.add_le_add (OpCost.le_refl (2143 • ByteTrie.stepCost + OpCost.ofRead 1)) htail)))
  refine OpCost.le_trans (OpCost.le_refl _ |>.trans_eq ?_)
    (OpCost.le_trans hsum (OpCost.le_refl _ |>.trans_eq ?_))
  · ext <;> simp [Nat.add_assoc]
  · unfold replayByteTranscriptCost
    ext <;> simp [Nat.add_assoc]

theorem replayWireTranscriptM_cost_le (fwd : ByteTrie RO.Digest)
    (pubBytes x : Exchange.Bytes) :
    (replayWireTranscriptM fwd pubBytes x).cost ≤ replayByteTranscriptCost := by
  unfold replayWireTranscriptM
  rw [bind_cost, checkFormatM_cost]
  by_cases hf : (checkFormatM pubBytes x).val = true
  · have hnf : (!(checkFormatM pubBytes x).val) = false := by simp [hf]
    rw [hnf]
    simp only [Bool.false_eq_true, ↓reduceIte, bind_cost, digestM_cost, tickRead]
    have ⟨hpub, hform⟩ := (checkFormatM_val_eq_true pubBytes x).mp hf
    have hkey0_len : (Exchange.header ++ pubBytes ++ Exchange.Strict.Sequential.slice x 16 32).length = 2143 := by
      have hhd : Exchange.header.length = 74 := by decide
      have hsl : (Exchange.Strict.Sequential.slice x 16 32).length = 32 := by
        simp [Exchange.Strict.Sequential.slice, hform.1]
      simp only [List.length_append, hhd, hpub, hsl]
    have hlk := ByteTrie.lookupM_cost_le
      (Exchange.header ++ pubBytes ++ Exchange.Strict.Sequential.slice x 16 32) fwd
    rw [hkey0_len] at hlk
    have hafter :
        (match (ByteTrie.lookupM (Exchange.header ++ pubBytes ++ Exchange.Strict.Sequential.slice x 16 32) fwd).val with
         | none => CostM.pure none
         | some init => do
           let initAcc : ReplayAcc := ⟨init, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0⟩
           match ← replayRowsM fwd x [] dummyStops (List.range 27) initAcc with
           | none => CostM.pure none
           | some acc26 => do
             match ← replayRow27WireM fwd x acc26 with
             | none => CostM.pure none
             | some acc27 => do
               match ← replayRowsM fwd x [] dummyStops [30, 31, 32, 33] acc27 with
               | none => CostM.pure none
               | some acc33 => do
                 let res ← finalizeExtractedM x (digestM x 16).val init acc33
                 CostM.pure (some res)).cost ≤
        27 • replayRowMaxCost + ((replayRow27WireMaxCost + 4 • replayRowMaxCost) + finalizeExtractedCost) := by
      cases (ByteTrie.lookupM _ fwd).val with
      | none => exact OpCost.zero_le _
      | some init =>
        rw [bind_cost]
        have hpre := replayRowsM_cost_le fwd x [] dummyStops (List.range 27)
          ⟨init, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0⟩
        rw [List.length_range] at hpre
        have hmid :
            (match (replayRowsM fwd x [] dummyStops (List.range 27)
                ⟨init, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0⟩).val with
             | none => CostM.pure none
             | some acc26 => do
               match ← replayRow27WireM fwd x acc26 with
               | none => CostM.pure none
               | some acc27 => do
                 match ← replayRowsM fwd x [] dummyStops [30, 31, 32, 33] acc27 with
                 | none => CostM.pure none
                 | some acc33 => do
                   let res ← finalizeExtractedM x (digestM x 16).val init acc33
                   CostM.pure (some res)).cost ≤
            (replayRow27WireMaxCost + 4 • replayRowMaxCost) + finalizeExtractedCost := by
          cases (replayRowsM fwd x [] dummyStops (List.range 27) _).val with
          | none => exact OpCost.zero_le _
          | some acc26 =>
            rw [bind_cost]
            have h27 := replayRow27WireM_cost_le fwd x acc26
            have hpost :
                (match (replayRow27WireM fwd x acc26).val with
                 | none => CostM.pure none
                 | some acc27 => do
                   match ← replayRowsM fwd x [] dummyStops [30, 31, 32, 33] acc27 with
                   | none => CostM.pure none
                   | some acc33 => do
                     let res ← finalizeExtractedM x (digestM x 16).val init acc33
                     CostM.pure (some res)).cost ≤
                4 • replayRowMaxCost + finalizeExtractedCost := by
              cases (replayRow27WireM fwd x acc26).val with
              | none => exact OpCost.zero_le _
              | some acc27 =>
                rw [bind_cost]
                have h4 := replayRowsM_cost_le fwd x [] dummyStops [30, 31, 32, 33] acc27
                have hfin :
                    (match (replayRowsM fwd x [] dummyStops [30, 31, 32, 33] acc27).val with
                     | none => CostM.pure none
                     | some acc33 => do
                       let res ← finalizeExtractedM x (digestM x 16).val init acc33
                       CostM.pure (some res)).cost ≤ finalizeExtractedCost := by
                  cases (replayRowsM fwd x [] dummyStops [30, 31, 32, 33] acc27).val with
                  | none => exact OpCost.zero_le _
                  | some acc33 =>
                    simp only [bind_cost, mk_pure_cost, finalizeExtractedM_cost, OpCost.add_zero]
                    exact OpCost.le_refl _
                exact OpCost.add_le_add h4 hfin
            exact OpCost.le_trans (OpCost.add_le_add h27 hpost) (OpCost.le_refl _ |>.trans_eq (by
              ext <;> simp [OpCost.add_assoc]))
        exact OpCost.add_le_add hpre hmid
    have htot := OpCost.add_le_add (OpCost.le_refl checkFormatCost)
      (OpCost.add_le_add (OpCost.le_refl digestCost)
        (OpCost.add_le_add (OpCost.le_refl (OpCost.ofRead 2037))
          (OpCost.add_le_add hlk hafter)))
    exact OpCost.le_trans htot wire_total_replay_cost_le
  · have hnf : (!(checkFormatM pubBytes x).val) = true := by
      cases h : (checkFormatM pubBytes x).val <;> simp_all
    rw [hnf]
    simp only [↓reduceIte, mk_pure_cost, OpCost.add_zero]
    rw [checkFormatCost_exact.1, replayByteTranscriptCost_exact.1]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem pieces_eq_of_ne49 (x claims : Exchange.Bytes) (r n : ℕ) (h49 : r ≠ 49) :
    Exchange.Strict.Sequential.pieces x [] r n = Exchange.Strict.Sequential.pieces x claims r n := by
  unfold Exchange.Strict.Sequential.pieces
  by_cases hle : r ≤ 27
  · simp [hle]
  · simp only [hle, ↓reduceIte]
    split <;> first | rfl | exact False.elim (h49 rfl)

private theorem frameBytesM_eq_of_ne49 (x claims : Exchange.Bytes) (r : ℕ) (h49 : r ≠ 49) :
    (frameBytesM x [] r).val = (frameBytesM x claims r).val := by
  rw [frameBytesM_val, frameBytesM_val]
  unfold Exchange.Strict.Sequential.frameBytes
  cases Exchange.shape r with
  | none => rfl
  | some p =>
    rcases p with ⟨tag, n⟩
    simp only [Option.bind_eq_bind, Option.bind_some, pieces_eq_of_ne49 x claims r n h49]

private theorem squeezeRowExtractM_eq_of_ne27_ne34 (fwd : ByteTrie RO.Digest)
    (s₁ s₂ : Stops) (r : ℕ) (d : RO.Digest) (h27 : r ≠ 27) (h34 : r ≠ 34) :
    (squeezeRowExtractM fwd s₁ r d).val = (squeezeRowExtractM fwd s₂ r d).val := by
  unfold squeezeRowExtractM
  simp only [h34, h27, ↓reduceIte]

private theorem replayRowsM_eq_of_no27_34_49 (fwd : ByteTrie RO.Digest)
    (x claims : Exchange.Bytes) (s₁ s₂ : Stops) (rs : List ℕ)
    (hno : ∀ r ∈ rs, r ≠ 27 ∧ r ≠ 34 ∧ r ≠ 49) (acc : ReplayAcc) :
    (replayRowsM fwd x [] s₁ rs acc).val = (replayRowsM fwd x claims s₂ rs acc).val := by
  induction rs generalizing acc with
  | nil => rfl
  | cons r rs ih =>
    have hr := hno r List.mem_cons_self
    have hrow : (replayRowM fwd x [] s₁ acc r).val = (replayRowM fwd x claims s₂ acc r).val := by
      unfold replayRowM
      rw [bind_val, bind_val, frameBytesM_eq_of_ne49 x claims r hr.2.2]
      cases (frameBytesM x claims r).val with
      | none => rfl
      | some f =>
        simp only [bind_val]
        cases (ByteTrie.lookupM ((octetsM acc.state).val ++ f) fwd).val with
        | none => rfl
        | some absorbed =>
          simp only [bind_val, mk_pure_val,
            squeezeRowExtractM_eq_of_ne27_ne34 fwd s₁ s₂ r absorbed hr.1 hr.2.1]
    simp only [replayRowsM, bind_val, hrow]
    cases (replayRowM fwd x claims s₂ acc r).val with
    | none => rfl
    | some acc' => exact ih (fun r' hr' => hno r' (List.mem_cons_of_mem r hr')) acc'

private theorem rows_split_wire :
    Exchange.Strict.Sequential.rows =
      List.range 27 ++ [27] ++ [30, 31, 32, 33] ++ [34, 35, 49, 50, 51, 52, 53, 54, 55] := by
  rw [Exchange.Strict.Sequential.rows, List.range_succ]
  rfl

private theorem list_lookup_of_mem_consistent {α β : Type} [BEq α] [LawfulBEq α]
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
    · rw [beq_eq_false_iff_ne.mpr hk]
      rcases List.mem_cons.mp hmem with h0 | htl
      · exact False.elim (hk (Prod.mk.inj h0).1)
      · exact ih (fun k₀ d₁ d₂ h1 h2 => hcons k₀ d₁ d₂ (List.mem_cons_of_mem _ h1)
          (List.mem_cons_of_mem _ h2)) htl

private theorem trace_lookup_entry_of_consistent {Q : ℕ} {z : Exchange.Trace}
    (hlen : z.length = Q)
    (hcons : ∀ k d₁ d₂, (k, d₁) ∈ z → (k, d₂) ∈ z → d₁ = d₂)
    (pos : Fin Q) :
    z.lookup (Exchange.Strict.input z pos) = some (Exchange.Strict.output z pos) := by
  have hlt : Q - (pos.val + 1) < z.length := by omega
  have hdrop : (z.drop (Q - (pos.val + 1))).head? = some (z[Q - (pos.val + 1)]'hlt) := by
    rw [List.head?_drop, List.getElem?_eq_getElem hlt]
  have hent : Exchange.entry z pos = some (z[Q - (pos.val + 1)]'hlt) := by
    unfold Exchange.entry
    exact hdrop
  have hmem : (Exchange.Strict.input z pos, Exchange.Strict.output z pos) ∈ z := by
    have h1 : Exchange.Strict.input z pos = (z[Q - (pos.val + 1)]'hlt).1 := by
      unfold Exchange.Strict.input; rw [hent]; rfl
    have h2 : Exchange.Strict.output z pos = (z[Q - (pos.val + 1)]'hlt).2 := by
      unfold Exchange.Strict.output; rw [hent]; rfl
    rw [h1, h2]
    exact List.getElem_mem hlt
  exact list_lookup_of_mem_consistent hcons hmem

private theorem squeezeRow27M_none (fwd : ByteTrie RO.Digest) (stops : Stops)
    (d : RO.Digest) (out : SqueezeOut)
    (h : (squeezeRow27M fwd stops d).val = some out) :
    out.affineDigs = none ∧ out.foldDigs = none := by
  unfold squeezeRow27M at h
  simp only [bind_val] at h
  split_ifs at h with hall
  · simp only [bind_val] at h
    cases h1 : (ByteTrie.lookupM _ fwd).val with
    | none => rw [h1] at h; simp [mk_pure_val] at h
    | some adv' =>
      rw [h1] at h
      simp only [bind_val, mk_pure_val] at h
      cases h2 : (ByteTrie.lookupM _ fwd).val with
      | none => rw [h2] at h; simp at h
      | some nd' =>
        rw [h2] at h
        cases Option.some.inj h
        exact ⟨rfl, rfl⟩
  · simp [mk_pure_val] at h

private theorem finalizeExtractedM_congr (x : Exchange.Bytes) (firstDigest init : RO.Digest)
    (a b : ReplayAcc)
    (h1 : a.secondAns = b.secondAns) (h2 : a.foldedAns = b.foldedAns)
    (h3 : a.affineDigs = b.affineDigs) (h4 : a.fold0Digs = b.fold0Digs)
    (h5 : a.fold1Digs = b.fold1Digs) :
    (finalizeExtractedM x firstDigest init a).val =
      (finalizeExtractedM x firstDigest init b).val := by
  unfold finalizeExtractedM
  simp only [bind_val, mk_pure_val, h1, h2, h3, h4, h5]

private theorem replayRowM_27_eq (fwd : ByteTrie RO.Digest) (x claims : Exchange.Bytes)
    (stops : Stops) (acc : ReplayAcc) (f : Exchange.Bytes) (v d27 : RO.Digest)
    (hf : Exchange.Strict.Sequential.frameBytes x claims 27 = some f)
    (hlk : (ByteTrie.lookupM (Exchange.octets acc.state ++ f) fwd).val = some v)
    (hsqB : (squeezeRowExtractM fwd stops 27 v).val = some ⟨d27, none, none⟩)
    (hsqW : (squeezeRow27WireM fwd v).val = some ⟨d27, none, none⟩) :
    (replayRow27WireM fwd x acc).val = (replayRowM fwd x claims stops acc 27).val := by
  unfold replayRow27WireM replayRowM
  rw [bind_val, bind_val, frameBytesM_eq_of_ne49 x claims 27 (by decide), frameBytesM_val, hf]
  simp only [bind_val, octetsM_val, hlk, hsqB, hsqW, mk_pure_val]

private theorem replayWire_eq_replayByte_of_pieces (fwd : ByteTrie RO.Digest)
    (pubBytes x claims : Exchange.Bytes) (stops : Stops)
    (init : RO.Digest) (acc26 acc27 acc33 accFin : ReplayAcc)
    (hfmtB : (checkFormatM pubBytes x).val = true)
    (hinit : (ByteTrie.lookupM
      (Exchange.header ++ pubBytes ++ Exchange.Strict.Sequential.slice x 16 32) fwd).val = some init)
    (hpre : (replayRowsM fwd x [] dummyStops (List.range 27)
      ⟨init, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0⟩).val = some acc26)
    (h27 : (replayRow27WireM fwd x acc26).val = some acc27)
    (hpost : (replayRowsM fwd x [] dummyStops [30, 31, 32, 33] acc27).val = some acc33)
    (hfull : (replayRowsM fwd x claims stops Exchange.Strict.Sequential.rows
      ⟨init, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0⟩).val = some accFin)
    (h1 : acc33.secondAns = accFin.secondAns) (h2 : acc33.foldedAns = accFin.foldedAns)
    (h3 : acc33.affineDigs = accFin.affineDigs) (h4 : acc33.fold0Digs = accFin.fold0Digs)
    (h5 : acc33.fold1Digs = accFin.fold1Digs) :
    (replayWireTranscriptM fwd pubBytes x).val =
      (replayByteTranscriptM fwd pubBytes x claims stops).val := by
  unfold replayWireTranscriptM replayByteTranscriptM
  rw [bind_val, bind_val, hfmtB]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_val, hinit]
  rw [hpre, hfull]
  simp only [bind_val, h27, hpost, mk_pure_val]
  exact congrArg some (finalizeExtractedM_congr x (digestM x 16).val init acc33 accFin h1 h2 h3 h4 h5)

/-- **Exact output equality between constructive `replayWireTranscriptM` and
`replayByteTranscriptM`** on every `ModelAccepted`-compatible consistent trace (`parseProof`
succeeds and `StopsValid.retry` holds at row 27). -/
theorem replayWireTranscriptM_eq_replayByteTranscriptM
    {Q : ℕ} (z : Exchange.Trace) (b : Exchange.Strict.Script Q)
    (pubBytes x claims : Exchange.Bytes) (stops : Stops) (d_end : RO.Digest)
    (hlen : z.length = Q)
    (hcons : ∀ k d₁ d₂, (k, d₁) ∈ z → (k, d₂) ∈ z → d₁ = d₂)
    (hparse : Exchange.Strict.Sequential.parseProof z b x claims stops pubBytes = some d_end)
    (hretry : ∀ i : Fin 3, ∀ j : Fin 16, j ≤ stops.outside i →
      ∃ v, V2.Refine.OnlineProof.retryWord z (V2.Refine.OnlineProof.absorbed z b 27) i j = some v ∧
        (RO.reduce v2EquivF_comp v ∈ Record.excluded ↔ j < stops.outside i)) :
    (replayWireTranscriptM (indexByteTraceM z).val.fwd pubBytes x).val =
      (replayByteTranscriptM (indexByteTraceM z).val.fwd pubBytes x claims stops).val := by
  unfold Exchange.Strict.Sequential.parseProof at hparse
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hparse
  obtain ⟨_, hguard1, _, _, init, hinit, hfold⟩ := hparse
  have hfmt : pubBytes.length = 2037 ∧ Exchange.Strict.Sequential.format x := by
    by_contra hc
    simp [_root_.guard, hc] at hguard1
  have hfmtB : (checkFormatM pubBytes x).val = true := (checkFormatM_val_eq_true pubBytes x).mpr hfmt
  have hkey0_len : (Exchange.header ++ pubBytes ++ Exchange.Strict.Sequential.slice x 16 32).length ≤
      maxTranscriptQueryBytes := by
    have hhd : Exchange.header.length = 74 := by decide
    have hsl : (Exchange.Strict.Sequential.slice x 16 32).length = 32 := by
      simp [Exchange.Strict.Sequential.slice, hfmt.2.1]
    simp only [List.length_append, hhd, hfmt.1, hsl, maxTranscriptQueryBytes]; omega
  have hinit_lk : (ByteTrie.lookupM
      (Exchange.header ++ pubBytes ++ Exchange.Strict.Sequential.slice x 16 32)
      (indexByteTraceM z).val.fwd).val = some init := by
    rw [indexByteTraceM_fwd_eq_lookup z _ hkey0_len]; exact hinit
  let initAcc : ReplayAcc := ⟨init, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0⟩
  rw [rows_split_wire] at hfold
  rw [List.foldlM_append, Option.bind_eq_bind, Option.bind_eq_some_iff] at hfold
  obtain ⟨d33, h33, htail⟩ := hfold
  rw [List.foldlM_append, Option.bind_eq_bind, Option.bind_eq_some_iff] at h33
  obtain ⟨d27, h27, hd33⟩ := h33
  rw [List.foldlM_append, Option.bind_eq_bind, Option.bind_eq_some_iff] at h27
  obtain ⟨d26, hd26, hd27⟩ := h27
  simp only [List.foldlM_cons, List.foldlM_nil, Option.bind_eq_bind,
    Option.pure_def, Option.bind_fun_some] at hd27
  obtain ⟨acc26, hacc26, hst26, _, _, _, _, _⟩ :=
    replayRowsM_of_foldlM z b x claims stops (List.range 27) initAcc d26 hd26
  have hpreEq : (replayRowsM (indexByteTraceM z).val.fwd x [] dummyStops (List.range 27) initAcc).val = some acc26 := by
    rw [replayRowsM_eq_of_no27_34_49 (indexByteTraceM z).val.fwd x claims dummyStops stops (List.range 27)
      (fun r hr => by simp at hr; omega) initAcc]
    exact hacc26
  -- Row 27: `replayRow27WireM` matches `replayRowM` because `findOutsideLoopM` finds `stops.outside`.
  rw [← hst26] at hd27
  obtain ⟨f27, v27, out27, acc27, hf27, hv27, hrow27, hst27, _, _, _, _, _, _, _, _, _, _⟩ :=
    replayRowM_of_step z b x claims stops acc26 27 d27 hd27
  obtain ⟨f27', v27', hf27', hinp27, hv27', hsq27⟩ :=
    Exchange.Strict.Sequential.absorbedBefore z b x claims stops hd27
  have hfEq : f27' = f27 := Option.some.inj (hf27'.symm.trans hf27)
  subst f27'
  have hvEq : v27' = v27 := Option.some.inj (hv27'.symm.trans hv27)
  subst v27'
  have hv27_eq : v27 = V2.Refine.OnlineProof.absorbed z b 27 := by
    have hlkPos := trace_lookup_entry_of_consistent hlen hcons
      (b (Exchange.stageOf 27).1 (Exchange.stageOf 27).2).pos
    rw [hinp27] at hlkPos
    exact Option.some.inj (hv27.symm.trans hlkPos)
  have hsq27_wire : (squeezeRow27WireM (indexByteTraceM z).val.fwd v27).val = some ⟨d27, none, none⟩ := by
    unfold Exchange.Strict.Sequential.squeezeRow at hsq27
    simp only [show (27 : ℕ) ≠ 34 by decide, ↓reduceIte,
      Option.bind_eq_bind, Option.bind_eq_some_iff] at hsq27
    obtain ⟨_, _, adv, hadv, hres⟩ := hsq27
    unfold squeezeRow27WireM
    simp only [bind_val, octetsM_val]
    have hfo : ∀ i : Fin 3,
        (findOutsideLoopM (indexByteTraceM z).val.fwd (Exchange.octets v27) i 16 0 rfl).val =
          some (stops.outside i) := by
      intro i
      rw [hv27_eq]
      exact findOutsideLoopM_val_eq z (V2.Refine.OnlineProof.absorbed z b 27) i (stops.outside i)
        (hretry i) 16 0 rfl (Nat.zero_le _)
    rw [hfo 0, hfo 1, hfo 2]
    have houtEq : (fun i : Fin 3 =>
        ((match i.val with | 0 => stops.outside 0 | 1 => stops.outside 1 | _ => stops.outside 2 : Fin 16).val.toUInt8)) =
        (fun i : Fin 3 => (stops.outside i).val.toUInt8) := by
      funext i; fin_cases i <;> rfl
    simp only [houtEq, bind_val]
    have hadv_lk : (ByteTrie.lookupM
        (Exchange.octets v27 ++ (2 :: List.ofFn fun i : Fin 3 => (stops.outside i).val.toUInt8))
        (indexByteTraceM z).val.fwd).val = some adv := by
      rw [indexByteTraceM_fwd_eq_lookup z _ (by simp [Exchange.octets, maxTranscriptQueryBytes])]
      exact hadv
    rw [hadv_lk]
    simp only [bind_val, octetsM_val, mk_pure_val]
    have hreseedLen : Exchange.reseed.length = 34 := by decide
    have hres_lk : (ByteTrie.lookupM (Exchange.reseed ++ Exchange.octets adv)
        (indexByteTraceM z).val.fwd).val = some d27 := by
      rw [indexByteTraceM_fwd_eq_lookup z _
        (by simp [hreseedLen, Exchange.octets, maxTranscriptQueryBytes])]
      exact hres
    rw [hres_lk]
    rfl
  have hsq27_byte : (squeezeRowExtractM (indexByteTraceM z).val.fwd stops 27 v27).val =
      some ⟨d27, none, none⟩ := by
    obtain ⟨out', hout', hnext', _, _, _⟩ :=
      squeezeRowExtractM_of_squeezeRow z stops 27 v27 d27 hsq27
    have h27eq : (squeezeRowExtractM (indexByteTraceM z).val.fwd stops 27 v27).val =
        (squeezeRow27M (indexByteTraceM z).val.fwd stops v27).val := by
      unfold squeezeRowExtractM; simp
    obtain ⟨haff, hfd⟩ :=
      squeezeRow27M_none (indexByteTraceM z).val.fwd stops v27 out' (h27eq ▸ hout')
    rcases out' with ⟨nxt', aff', fd'⟩
    dsimp only at hnext' haff hfd
    subst hnext'; subst haff; subst hfd
    exact hout'
  have hlk27 : (ByteTrie.lookupM (Exchange.octets acc26.state ++ f27)
      (indexByteTraceM z).val.fwd).val = some v27 := by
    have hflen := frameBytes_len_le x claims 27 f27 hf27
    rw [indexByteTraceM_fwd_eq_lookup z _ (by
      simp only [List.length_append, Exchange.octets, List.length_ofFn, maxTranscriptQueryBytes]
      omega)]
    exact hv27
  have hrow27_wire : (replayRow27WireM (indexByteTraceM z).val.fwd x acc26).val = some acc27 :=
    (replayRowM_27_eq (indexByteTraceM z).val.fwd x claims stops acc26 f27 v27 d27
      hf27 hlk27 hsq27_byte hsq27_wire).trans hrow27
  -- Rows 30..33
  rw [← hst27] at hd33
  obtain ⟨acc33, hacc33, hst33, _, _, _, _, _⟩ :=
    replayRowsM_of_foldlM z b x claims stops [30, 31, 32, 33] acc27 d33 hd33
  have hpostEq : (replayRowsM (indexByteTraceM z).val.fwd x [] dummyStops [30, 31, 32, 33] acc27).val = some acc33 := by
    rw [replayRowsM_eq_of_no27_34_49 (indexByteTraceM z).val.fwd x claims dummyStops stops [30, 31, 32, 33]
      (fun r hr => by simp at hr; omega) acc27]
    exact hacc33
  -- Trailing rows 34, 35, 49..55 preserve all 5 fields read by `finalizeExtractedM`
  rw [← hst33] at htail
  obtain ⟨accFin, haccFin, _, hp4, hp33, hp30, hp32, hp33f⟩ :=
    replayRowsM_of_foldlM z b x claims stops [34, 35, 49, 50, 51, 52, 53, 54, 55] acc33 d_end htail
  have h27list : (replayRowsM (indexByteTraceM z).val.fwd x claims stops [27] acc26).val = some acc27 := by
    unfold replayRowsM
    rw [bind_val, hrow27]
    rfl
  have hfull : (replayRowsM (indexByteTraceM z).val.fwd x claims stops
      Exchange.Strict.Sequential.rows initAcc).val = some accFin := by
    rw [rows_split_wire, replayRowsM_append, replayRowsM_append, replayRowsM_append,
      hacc26, Option.bind_some, h27list, Option.bind_some, hacc33, Option.bind_some, haccFin]
  exact replayWire_eq_replayByte_of_pieces (indexByteTraceM z).val.fwd pubBytes x claims stops
    init acc26 acc27 acc33 accFin hfmtB hinit_lk hpreEq hrow27_wire hpostEq hfull
    (hp4 (by decide)).symm (hp33 (by decide)).symm (hp30 (by decide)).symm
    (hp32 (by decide)).symm (hp33f (by decide)).symm

/-- Constructive, metered single-submission D1 extractor taking ONLY wire inputs `(p, env, x)`
against a shared `ByteTraceIndex` (no `claims`, no `stops`, no `Classical.choose`). Matches
`V2.Cost3.readD1M` (with `recoverD1M`) after `replayWireTranscriptM`. -/
noncomputable def readWireD1M (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (idx : ByteTraceIndex) (p : Payment.Public) (env : Envelope)
    (x : Exchange.Bytes) (scan : Scan) : CostM (Option (Witness M)) := do
  match ← replayWireTranscriptM idx.fwd (publicBytes p env) x with
  | none => CostM.pure none
  | some rc => do
    let leaves ← recoverLeavesV2M idx.merkle rc.roots
    let dl ← decodeLeavesV3M tableA tableB leaves
    let inp : ConcreteInput := {
      baseWord   := dl.baseWord
      maskWord   := dl.maskWord
      helperWord := dl.helperWord
      Vword      := dl.Vword
      finalCoeff := rc.finalCoeff
      gCoeff     := rc.gCoeff
      alpha0     := rc.alpha0
      alpha1     := rc.alpha1
    }
    recoverD1M tableA tableB inp p.toStatement scan

theorem readWireD1M_cost_le (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (idx : ByteTraceIndex) (p : Payment.Public) (env : Envelope)
    (x : Exchange.Bytes) (scan : Scan) :
    (readWireD1M tableA tableB idx p env x scan).cost ≤ perAcceptanceCostByte := by
  unfold readWireD1M
  rw [bind_cost]
  have h1 := replayWireTranscriptM_cost_le idx.fwd (publicBytes p env) x
  cases (replayWireTranscriptM idx.fwd (publicBytes p env) x).val with
  | none =>
    rw [mk_pure_cost, OpCost.add_zero]
    refine OpCost.le_trans h1 ?_
    unfold perAcceptanceCostByte
    have h0 := OpCost.zero_le (recoverLeavesV2Cost + decodeLeavesV2ScaledCost + coreCost2)
    have hadd := OpCost.add_le_add (OpCost.le_refl replayByteTranscriptCost) h0
    rw [OpCost.add_zero] at hadd
    rw [OpCost.add_assoc, OpCost.add_assoc]
    exact OpCost.le_trans hadd (by rw [OpCost.add_assoc]; exact OpCost.le_refl _)
  | some rc =>
    rw [bind_cost, bind_cost]
    have h2 := recoverLeavesV2M_cost_le idx.merkle rc.roots
    have h3 : (decodeLeavesV3M tableA tableB (recoverLeavesV2M idx.merkle rc.roots).val).cost ≤
        decodeLeavesV2ScaledCost := by
      rw [decodeLeavesV3M_cost]; exact OpCost.le_refl _
    have h4 := recoverD1M_cost_le tableA tableB
      ⟨(decodeLeavesV3M tableA tableB (recoverLeavesV2M idx.merkle rc.roots).val).val.baseWord,
       (decodeLeavesV3M tableA tableB (recoverLeavesV2M idx.merkle rc.roots).val).val.maskWord,
       (decodeLeavesV3M tableA tableB (recoverLeavesV2M idx.merkle rc.roots).val).val.helperWord,
       (decodeLeavesV3M tableA tableB (recoverLeavesV2M idx.merkle rc.roots).val).val.Vword,
       rc.finalCoeff, rc.gCoeff, rc.alpha0, rc.alpha1⟩ p.toStatement scan
    have hsum := OpCost.add_le_add h1 (OpCost.add_le_add h2 (OpCost.add_le_add h3 h4))
    unfold perAcceptanceCostByte
    rw [OpCost.add_assoc, OpCost.add_assoc]
    exact hsum

/-- Constructive, metered batch extractor over `k` wire offers (reads ONLY `pay`, `env`, `proof`;
indexes `z` once via `indexByteTraceM z`; uses ZERO `Classical.choose`). -/
noncomputable def wireRunBatch {j : ℕ} (z : Exchange.Trace) (b : Fin j → Offer) :
    CostM (Fin j → Option (Witness M)) := do
  let idx ← indexByteTraceM z
  tabM fun i => readWireD1M v2TableA v2TableB idx (b i).pay (b i).env
    (b i).proof V2.Sound.Geom.v2Scan

theorem wireRunBatch_cost_le {j : ℕ} (z : Exchange.Trace) (b : Fin j → Offer) :
    (wireRunBatch z b).cost.total ≤ 5912 * z.length + 99014419355 * j := by
  have h : (wireRunBatch z b).cost ≤ z.length • byteTraceEntryCost + j • perAcceptanceCostByte := by
    rw [wireRunBatch, bind_cost, tabM_cost]
    exact OpCost.add_le_add (indexByteTraceM_cost_le z)
      (sumFin_le_const fun i => readWireD1M_cost_le v2TableA v2TableB _
        (b i).pay (b i).env (b i).proof V2.Sound.Geom.v2Scan)
  have ht := OpCost.total_le_of_le h
  rw [OpCost.total_add, OpCost.total_smul, OpCost.total_smul, byteTraceEntryCost_exact.2.2,
    perAcceptanceCostByte_exact.2.2, Nat.mul_comm z.length, Nat.mul_comm j] at ht
  exact ht

/-- Constructive public-data wire-level opening extractor for arbitrary adaptive variable
payments: depends ONLY on `p : Public h m` and `sw : Live.Tape Npriv Qpriv` (zero secret keys,
zero fixed payment vector, zero `Classical.choose` step), runs `wireRunBatch` directly on
`sim`'s pure byte-run trace and the wire fields `(pay, env, proof)` of `b.submit v`, and outputs
the extracted `(sk, salt)` opening (`Input20`) for every slot `i : Fin k`. -/
def wireAlgorithm (build : Public h m → Live.Plan I V Npriv Qpriv k)
    (p : Public h m) (sw : Live.Tape Npriv Qpriv) : Answers k :=
  let b := build p
  let v := Live.seen b.family b.client sw
  let z := (Live.sim b.family b.client sw).tr_pure_final
  fun i => ((wireRunBatch z (b.submit v)).val i).map V2.Redirect.opening

/-- Metered `CostM` batch extraction work of `wireAlgorithm` (charges ALL work of `wireRunBatch`,
including constructive row-27 retry discovery via `findOutsideLoopM`). -/
def wireBatchSteps (build : Public h m → Live.Plan I V Npriv Qpriv k)
    (p : Public h m) (sw : Live.Tape Npriv Qpriv) : ℕ :=
  let b := build p
  let v := Live.seen b.family b.client sw
  let z := (Live.sim b.family b.client sw).tr_pure_final
  (wireRunBatch z (b.submit v)).cost.total

/-- Exact proved upper bound on `wireBatchSteps` (identical to `V2.Redirect2.allSlots`). -/
theorem wireBatchSteps_le (build : Public h m → Live.Plan I V Npriv Qpriv k)
    (p : Public h m) (sw : Live.Tape Npriv Qpriv) :
    wireBatchSteps build p sw ≤ 5912 * (Qpriv + 1124 * Npriv) + 99014419355 * k := by
  let b := build p
  have hlen : (Live.sim b.family b.client sw).tr_pure_final.length = Qpriv + 1124 * Npriv :=
    (execSim_invariants v2EquivF_comp b.family b.client sw.1 sw.2).final_len
  exact (wireRunBatch_cost_le _ _).trans_eq (by rw [hlen])

/-- Work accounting for the constructive variable-payment wire extractor `wireAlgorithm` in `meter`. -/
def wireAccounted (d : Schedule h m) (build : Public h m → Live.Plan I V Npriv Qpriv k)
    (meter : Meter h m k (Live.Tape Npriv Qpriv)) (U : ℕ) : Prop :=
  meter d (simWorldLaw12 v2EquivF_comp Npriv Qpriv) (wireAlgorithm build)
    (fun p sw => U + wireBatchSteps build p sw)

theorem wireAccounted_within {d : Schedule h m}
    {build : Public h m → Live.Plan I V Npriv Qpriv k}
    {meter : Meter h m k (Live.Tape Npriv Qpriv)} {U : ℕ}
    (hpaid : wireAccounted d build meter U) :
    within meter d (simWorldLaw12 v2EquivF_comp Npriv Qpriv) (wireAlgorithm build)
      (V2.Campaign.work Npriv Qpriv k U) := by
  refine ⟨_, hpaid, fun p sw => ?_⟩
  unfold V2.Campaign.work
  rw [add_assoc]
  exact Nat.add_le_add_left (wireBatchSteps_le build p sw) U

/-- Pure view-level redirect event depending ONLY on `(x, projectView out)` (no dependence on
`r`, `E.trace s`, `E.execution`, or fixed payments). -/
def viewOfferRedirect (E : Experiment R I V h m Q k) (x : Keys h) (v : View I) : Prop :=
  let b := E.build (publish E.schedule x)
  ∃ i : Fin k,
    Live.fresh b.family v (b.submit v i) ∧
    (b.submit v i).pay.nullifier = (publish E.schedule x).serial E.target ∧
    ∃ c : Call,
      V2.Refine.Iff.CommonCaller c.pub (some c.slices) (b.submit v i).pay (b.submit v i).env ∧
      V2.Refine.bytes c.proof.val = (b.submit v i).proof ∧
      V2.Sound.IOP.Payment.validate (b.submit v i).pay = some (b.submit v i).pay.toStatement ∧
      c.recorded v.1

/-- On the real experiment, `redirectOn E cpi s` under `VisibleRuntimeOn` implies
`viewOfferRedirect E s.2.1 (projectView (E.out s))` deterministically for every sample `s`. -/
theorem viewOfferRedirect_of_redirectOn {E : Experiment R I V h m Q k}
    {spec : VaultCustodySpec E.pool.pid} {cpi : CpiMap R h Q}
    (rt : VisibleRuntimeOn E spec cpi) {s : Sample R h Q}
    (hred : redirectOn E cpi s) :
    viewOfferRedirect E s.2.1 (projectView (E.out s)) := by
  obtain ⟨q, i, hauth, hfresh, hser⟩ := hred
  obtain ⟨c, ⟨hcommon, hbytes, hvalid⟩, hrec⟩ := rt.visible_recorded_of_authorisedOn hauth
  exact ⟨i, hfresh, hser, c, hcommon, hbytes, hvalid, hrec⟩

/-- `ExecutedVisibleRuntime` version of `viewOfferRedirect_of_redirectOn` (ZERO `replayVisible`). -/
theorem viewOfferRedirect_of_redirectOn_executed {G : ExecutedExperiment R I V h m Q k}
    {spec : VaultCustodySpec G.pool.pid} {cpi : CpiMap R h Q}
    (rt : ExecutedVisibleRuntime G spec cpi) {s : Sample R h Q}
    (hred : redirectOn G.toExperiment cpi s) :
    viewOfferRedirect G.toExperiment s.2.1 (projectView (G.toExperiment.out s)) := by
  obtain ⟨q, i, hauth, hfresh, hser⟩ := hred
  obtain ⟨c, ⟨hcommon, hbytes, hvalid⟩, hrec⟩ := rt.visible_recorded_of_authorisedOn hauth
  exact ⟨i, hfresh, hser, c, hcommon, hbytes, hvalid, hrec⟩

private theorem wireAcceptance_to_accepts {pay : Payment.Public} {env : Envelope} {Q : ℕ}
    {z : Exchange.Trace} {x : Exchange.Bytes}
    (hvalid : Payment.validate pay = some pay.toStatement)
    (l : List (Fin Q)) (log : Run.Recorded z V2.Refine.OnlineProof.basisF l)
    (success : ∀ i, (Online.readCoins V2.Refine.OnlineProof.basisF V2.Sound.Geom.v2Geometry
      (V2.Refine.OnlineProof.v2Packing V2.Sound.Geom.v2Geometry) z log i).isSome)
    (leaves : Leaves Exchange.Bytes) (claims : Exchange.Bytes) (stops : Stops)
    (hwire : V2.Refine.Rev.WireAcceptance log success leaves pay env x claims stops) :
    ∃ order, Pin3.B3.accepts Q z ⟨pay, env, x, claims, order, stops⟩ := by
  let r := Online.attempt V2.Refine.OnlineProof.basisF V2.Sound.Geom.v2Geometry
    (V2.Refine.OnlineProof.v2Packing V2.Sound.Geom.v2Geometry) z log success leaves
  let ord := V2.Refine.Rev.OnlineV2.ordOf z log (r.w .queries)
  have ⟨⟨hparse, hnodes, hcl0, hcl1, haccOrd⟩, _, _⟩ := hwire
  have hq : Partial.scan 64
      (Partial.unpack (probe V2.Refine.OnlineProof.basisF z (script log .queries 0).pos
        .queries (0 : Fin 1))) ∅ = some (r.w .queries : Sample).val :=
    (Online.execution V2.Refine.OnlineProof.basisF V2.Sound.Geom.v2Geometry
      (V2.Refine.OnlineProof.v2Packing V2.Sound.Geom.v2Geometry) z log success leaves).groups
      .queries (by decide) (by decide)
  obtain ⟨L, hscanL, hndL, hsetL⟩ :=
    V2.Refine.Rev.partial_scan_implies_scanList 64 _ [] (r.w .queries : Sample).val
      List.nodup_nil hq
  have hlenL : L.length = 21 := by
    rw [← List.toFinset_card_of_nodup hndL, hsetL]
    exact V2.Refine.Rev.sample_card (r.w .queries)
  have hps : V2.Refine.Fwd8.partialScanOrdered 64
      (Partial.unpack (probe V2.Refine.OnlineProof.basisF z (script log .queries 0).pos
        .queries (0 : Fin 1))) [] = some L := by
    rw [← V2.Refine.Iff.scanList_eq_partialScanOrdered]; exact hscanL
  have htuple : V2.Refine.Fwd8.traceScanTuple V2.Refine.OnlineProof.basisF z
      (script log .queries 0).pos = some (fun i => (ord i).val) := by
    unfold V2.Refine.Fwd8.traceScanTuple
    rw [hps]
    simp only [hlenL, ↓reduceDIte]
    congr 1; funext i
    exact (V2.Refine.Rev.scanOrderOrDefault_eq_list _ (r.w .queries) L hscanL hsetL i).symm
  have hbase : V2.Refine.Fwd8.Pin3.orderedScaledOnlineAccepted V2.Sound.Geom.v2Geometry
      V2.Refine.OnlineProof.basisF (V2.Refine.OnlineProof.v2Packing V2.Sound.Geom.v2Geometry)
      V2.Sound.GeomDec.v2ScaledLayout
      z log success leaves pay env x claims stops (fun i => (ord i).val) :=
    ⟨hparse, htuple, hnodes, hcl0, hcl1,
      ⟨haccOrd.semantic, haccOrd.distinct, haccOrd.first, haccOrd.second, haccOrd.check,
        haccOrd.final⟩⟩
  refine ⟨fun i => (ord i).val, ?_⟩
  let test := fun ef : Sigma (fun e => Packing (v2 e) (Game V2.Sound.Geom.v2Geometry Record.excluded)) =>
    Pin3.acceptedAt ef.1 V2.Sound.Geom.v2Geometry ef.2 V2.Sound.GeomDec.v2ScaledLayout
      pay env x claims (fun i => (ord i).val) stops Q z
  change test ⟨v2EquivF_comp, v2Packing_comp⟩
  rw [pack_eq]
  exact ⟨hvalid, l, log, success, leaves, hbase⟩

private theorem readWireD1M_eq_readD1M_of_replayEq
    (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (idx : ByteTraceIndex) (p : Payment.Public) (env : Envelope)
    (x claims : Exchange.Bytes) (stops : Stops) (scan : Scan)
    (heq : (replayWireTranscriptM idx.fwd (publicBytes p env) x).val =
      (replayByteTranscriptM idx.fwd (publicBytes p env) x claims stops).val) :
    (readWireD1M tableA tableB idx p env x scan).val =
      (readD1M tableA tableB idx p env x claims stops scan).val := by
  unfold readWireD1M readD1M
  rw [bind_val, bind_val, heq]
  cases (replayByteTranscriptM idx.fwd (publicBytes p env) x claims stops).val <;> rfl

/-- **Constructive metered extraction correctness**: for ANY abstract oracle budget `Q : ℕ`
(avoiding concrete `2^96` reduction in `Fin Q`), any clean consistent trace `z` of length `Q`,
and any `ModelAccepted` wire proof `(pay, env, x)`, `readWireD1M` returns a valid D1 spend
witness `w` with ZERO `Classical.choose` and ZERO `claims`/`stops`/`order` inputs. -/
theorem readWireD1M_of_modelAccepted {Q : ℕ} {u : Exchange.User} {z : Exchange.Trace}
    {pay : Payment.Public} {env : Envelope} {x : Exchange.Bytes}
    (hclean : Pin3.covered u Q z)
    (hzlen : z.length = Q)
    (hzcons : ∀ k d₁ d₂, (k, d₁) ∈ z → (k, d₂) ∈ z → d₁ = d₂)
    (hvalid : Payment.validate pay = some pay.toStatement)
    (hmodel : V2.Refine.Iff.ModelAccepted pay env Q z x) :
    ∃ w, (readWireD1M v2TableA v2TableB (indexByteTraceM z).val pay env x V2.Sound.Geom.v2Scan).val = some w ∧
      V2Model.D1AirRelation pay.toStatement V2.Sound.Geom.v2Geometry w ∧ SpendHolds pay w := by
  obtain ⟨l, log, success, leaves, claims, stops, hwire⟩ := hmodel
  have hparse : parseProof z (script log) x claims stops (publicBytes pay env) ≠ none := hwire.1.1
  obtain ⟨d_end, hd_end⟩ := Option.ne_none_iff_exists'.mp hparse
  have hbasisEq : v2EquivF_comp = V2.Refine.OnlineProof.basisF := congrArg Sigma.fst pack_eq
  have hretry : ∀ j0 : Fin 3, ∀ j1 : Fin 16, j1 ≤ stops.outside j0 →
      ∃ dv, V2.Refine.OnlineProof.retryWord z (V2.Refine.OnlineProof.absorbed z (script log) 27) j0 j1 = some dv ∧
        (RO.reduce v2EquivF_comp dv ∈ Record.excluded ↔ j1 < stops.outside j0) := by
    rw [hbasisEq]
    exact hwire.2.1.valid.retry
  have hreplayEq :
      (replayWireTranscriptM (indexByteTraceM z).val.fwd (publicBytes pay env) x).val =
      (replayByteTranscriptM (indexByteTraceM z).val.fwd (publicBytes pay env) x claims stops).val :=
    replayWireTranscriptM_eq_replayByteTranscriptM z (script log) (publicBytes pay env) x claims
      stops d_end hzlen hzcons hd_end hretry
  obtain ⟨order, hacc⟩ :=
    wireAcceptance_to_accepts hvalid l log success leaves claims stops hwire
  let off : Offer := ⟨pay, env, x, claims, order, stops⟩
  have hrecBatch := Pin3.B3.recoverBatch hclean (fun _ : Fin 1 => off) (fun _ => hacc)
  obtain ⟨w, hgot1, hair, hspend⟩ := (hrecBatch.1 0).2
  refine ⟨w, ?_, hair, hspend⟩
  rw [Pin3.runBatch, bind_val, tabM_val] at hgot1
  exact (readWireD1M_eq_readD1M_of_replayEq v2TableA v2TableB (indexByteTraceM z).val pay env
    x claims stops V2.Sound.Geom.v2Scan hreplayEq).trans hgot1

/-- On any clean simulated tape `sw`, `viewOfferRedirect` deterministically forces the
constructive, metered `wireAlgorithm E.build` to output either an owner-key preimage
(`V2.Redirect2.guessed`) or a nullifier collision (`V2.Redirect2.clash`) — for arbitrary
adaptive variable payments, with ZERO uncharged `Classical.choose` step. -/
theorem sim_viewOfferRedirect_hits (E : Experiment R I V h m Q k)
    (vf : VerifierRefinesModel5) (alloc : V2.Refine.Rev.VerifierAllocations)
    (x : Keys h) (sw : Live.Tape Npriv Qpriv)
    (hnoTx : ¬ TxDigestHit (Live.sim (E.plan x).family (E.plan x).client sw).toSimState)
    (hnotMiss : ¬ Live.missing (E.plan x).family (E.plan x).client sw)
    (hview : viewOfferRedirect E x (Live.seen (E.plan x).family (E.plan x).client sw)) :
    V2.Redirect2.guessed x (wireAlgorithm E.build (publish E.schedule x) sw) ∨
    V2.Redirect2.clash E.schedule x (wireAlgorithm E.build (publish E.schedule x) sw) := by
  let b := E.plan x
  let v := Live.seen b.family b.client sw
  let z := (Live.sim b.family b.client sw).tr_pure_final
  obtain ⟨i, hfresh, hser, c, hcommon, hbytes, hvalid, hrecAsk⟩ := hview
  -- 1. Transfer `c.recorded res.tr_ask` to `c.recorded z_pure`.
  have hrecPure : c.recorded z :=
    recorded_tr_ask_to_tr_pure_final b.family b.client sw hnoTx hfresh hcommon hbytes hrecAsk
  -- 2. `z_pure` is `covered` (hence `CleanTrace`, length `Qpriv + 1124 * Npriv`, consistent).
  have hclean : Pin3.covered (simUser v2EquivF_comp b.family b.client sw.1) (Qpriv + 1124 * Npriv) z := by
    have heq : z = byteRun (simUser v2EquivF_comp b.family b.client sw.1) (Qpriv + 1124 * Npriv) [] sw.2 :=
      execSim_tr_pure_eq_byteRun v2EquivF_comp b.family b.client sw.1 sw.2
    rw [heq]
    exact Classical.byContradiction hnotMiss
  have hzlen : z.length = Qpriv + 1124 * Npriv :=
    (execSim_invariants v2EquivF_comp b.family b.client sw.1 sw.2).final_len
  have hzcons : ∀ k d₁ d₂, (k, d₁) ∈ z → (k, d₂) ∈ z → d₁ = d₂ := by
    change ∀ k d₁ d₂, (k, d₁) ∈ (Live.sim b.family b.client sw).tr_pure_final →
      (k, d₂) ∈ (Live.sim b.family b.client sw).tr_pure_final → d₁ = d₂
    unfold Live.sim
    rw [execSim_tr_pure_eq_byteRun v2EquivF_comp b.family b.client sw.1 sw.2]
    exact byteRun_consistent _ _ _
  -- 3. Apply verified PIN-5 verifier refinement (`verifier_checked`) on `z_pure`.
  have hmodel : V2.Refine.Iff.ModelAccepted (b.submit v i).pay (b.submit v i).env
      (Qpriv + 1124 * Npriv) z (b.submit v i).proof := by
    have hbytes' : V2.Refine.bytes c.proof.val = (b.submit v i).proof := hbytes
    rw [← hbytes']
    exact (vf (b := c.proof) (s := ()) alloc hcommon (hygiene hclean)).mp hrecPure
  -- 4. Extract D1 witness `w` directly via constructive `readWireD1M_of_modelAccepted` (abstract `Q`).
  obtain ⟨w, hgot1, hair, _⟩ :=
    readWireD1M_of_modelAccepted hclean hzlen hzcons hvalid hmodel
  have hgotk : (wireRunBatch z (b.submit v)).val i = some w := by
    rw [wireRunBatch, bind_val, tabM_val]
    exact hgot1
  have halg : wireAlgorithm E.build (publish E.schedule x) sw i = some (V2.Redirect.opening w) := by
    unfold wireAlgorithm
    exact congrArg (Option.map V2.Redirect.opening) hgotk
  -- 5. Block-26 nullifier equation (`openedD1`) splits into owner preimage vs nullifier collision.
  have hnf : nf (opening w) = nf (V2.Redirect2.input E.schedule x E.target) := by
    have h1 : nf (opening w) = (b.submit v i).pay.nullifier := openedD1 hair.1
    exact h1.trans hser
  by_cases heq : opening w = V2.Redirect2.input E.schedule x E.target
  · refine Or.inl ⟨i, opening w, halg, E.schedule.idx E.target, ?_⟩
    rw [heq, keyPart_input]
  · exact Or.inr ⟨i, opening w, halg, E.target, heq, hnf⟩

/-! ## 4. Privacy-Coupled Transport and Variable-Payment Redirect Resistance -/

/-- Combined simulation overhead for variable-payment redirect transport through `E.Coupling`:
`privacyLimit` (`< 2^-130.24`), coupled-oracle collision term `1124 * N * (Q + 1124 * N) / 2^256`,
`TxDigestHit` term `245 * N * (Q + 1124 * N) / 2^256`, and simulated-trace extraction error
`oracleCost (Q + 1124 * N)`. -/
def overheadSim : ℝ :=
  privacyLimit +
  1369 * (Npriv : ℝ) * ((Qpriv : ℝ) + 1124 * (Npriv : ℝ)) / (radix : ℝ) +
  V2.Campaign.oracleCost (Qpriv + 1124 * Npriv)

/-- UNIFY10: `overheadSim` plus the attempt-seed collision loss `seedCollisionLoss` (`1 / 2^211`)
of the seed-based campaign coupling `E.Coupling.marginal`, which is a `Close` statement at that
loss and no longer an equality of laws. Every redirect bound below charges this total. -/
def overheadPriv : ℝ := overheadSim + seedCollisionLoss

private theorem combineStore_empty_start :
    combineStore (traceStore []) start = start := by
  funext k
  unfold combineStore traceStore start
  simp [List.lookup]

/-- Per-key simulation transport for ANY view predicate `P : View I → Prop` under `Close`
at `privacyLimit`, charging `overheadPriv`. -/
theorem simulate_view_of_privacyLimit {family : I → PublicPayment}
    {client : Client I V Npriv Qpriv} {realDist : PMF (Live.CampaignOut I V)}
    (hpriv : V2.ZK3.Close realDist
      (Wire.interact12 v2EquivF_comp family (record client [] []) start) privacyLimit)
    (P : View I → Prop) :
    mass (realDist.map projectView) P ≤
      mass (simWorldLaw12 v2EquivF_comp Npriv Qpriv)
        (fun sw => P (Live.seen family client sw) ∧
          ¬ TxDigestHit (Live.sim family client sw).toSimState ∧
          ¬ Live.missing family client sw) +
      overheadSim := by
  have priv := V2.SimSound3.Close.map hpriv projectView
  have disj : DisjointDom (traceStore []) start := fun _ h => by
    unfold traceStore at h; simp [List.lookup] at h
  have tx0 : TxOnly family start [] [] := fun _ h => by unfold start at h; simp at h
  have cp := Close_interact12_coupled v2EquivF_comp family client [] start [] [] [] disj tx0
  rw [combineStore_empty_start] at cp
  let μ := simWorldLaw12 v2EquivF_comp Npriv Qpriv
  have eq : coupledInteract12 v2EquivF_comp family client [] start [] [] [] =
      μ.map (fun sw => (Live.sim family client sw).toSimState) := by
    rw [coupledInteract12_eq_simTape_exec]
    unfold μ simWorldLaw12
    rw [PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext ω
    rw [PMF.map_comp]; rfl
  have h1 : mass (realDist.map projectView) P ≤
      mass μ (fun sw => P (Live.seen family client sw)) +
      (privacyLimit + 1124 * (Npriv : ℝ) * ((Qpriv : ℝ) + 1124 * (Npriv : ℝ)) / (radix : ℝ)) := by
    have h := priv.trans cp (PMF.pure ∘ fun v => decide (P v))
    rw [eq, PMF.map_comp] at h
    rw [add_comm]
    apply sub_le_iff_le_add.mp
    change |mass (realDist.map projectView) P -
      mass (μ.map ((fun st => (st.tr_ask, st.qs)) ∘ fun sw => (Live.sim family client sw).toSimState)) P| ≤ _ at h
    unfold V2.Campaign.mass at h
    rw [PMF.map_comp, PMF.map_comp] at h
    unfold V2.Campaign.mass
    rw [PMF.map_comp]
    simpa only [List.length_nil, Nat.cast_zero, zero_add, Function.comp_def, Live.seen] using!
      (abs_sub_le_iff.mp h).1
  have tx := prob_txDigestHit12_le v2EquivF_comp family client
  rw [eq, PMF.map_comp] at tx
  have h2 := splitMass μ (fun sw => P (Live.seen family client sw))
    (fun sw => P (Live.seen family client sw) ∧
      ¬ TxDigestHit (Live.sim family client sw).toSimState ∧
      ¬ Live.missing family client sw)
    (fun sw => TxDigestHit (Live.sim family client sw).toSimState ∨ Live.missing family client sw)
    (fun sw hp => by
      by_cases htx : TxDigestHit (Live.sim family client sw).toSimState
      · exact Or.inr (Or.inl htx)
      · by_cases hms : Live.missing family client sw
        · exact Or.inr (Or.inr hms)
        · exact Or.inl ⟨hp, htx, hms⟩)
  have h3 := (splitMass μ _
      (fun sw => TxDigestHit (Live.sim family client sw).toSimState)
      (Live.missing family client) (fun _ h => h)).trans
    (add_le_add tx (Live.missingMass12 family client))
  unfold overheadSim
  refine h1.trans ((add_le_add_left (h2.trans (add_le_add_right h3 _)) _).trans_eq ?_)
  unfold μ V2.Campaign.mass
  ring

private theorem variable_redirectOn_core_of_dom (E : Experiment R I V h m Q k)
    {cpi : CpiMap R h Q}
    (vf : VerifierRefinesModel5)
    (alloc : V2.Refine.Rev.VerifierAllocations)
    (C : E.Coupling)
    (hDomEv : ∀ s, redirectOn E cpi s → viewOfferRedirect E s.2.1 (projectView (E.out s))) :
    mass E.law (redirectOn E cpi) ≤
      overheadPriv +
      V2.Redirect2.avg (fun x : Keys h =>
        mass (simWorldLaw12 v2EquivF_comp Npriv Qpriv)
          (fun sw => V2.Redirect2.guessed x (wireAlgorithm E.build (publish E.schedule x) sw))) +
      V2.Redirect2.avg (fun x : Keys h =>
        mass (simWorldLaw12 v2EquivF_comp Npriv Qpriv)
          (fun sw => V2.Redirect2.clash E.schedule x (wireAlgorithm E.build (publish E.schedule x) sw))) := by
  let μ := simWorldLaw12 v2EquivF_comp Npriv Qpriv
  have hdom : mass E.law (redirectOn E cpi) ≤
      mass (E.law.map fun s => (s.2.1, E.out s)) (fun p => viewOfferRedirect E p.1 (projectView p.2)) := by
    have h1 := V2.SimSound.yes_pure_decide_le E.law (redirectOn E cpi)
      (fun s => viewOfferRedirect E s.2.1 (projectView (E.out s))) hDomEv
    unfold V2.Campaign.mass at h1 ⊢
    rw [PMF.map_comp]
    exact h1
  have hmarg := C.marginal (PMF.pure ∘ fun p =>
    decide (viewOfferRedirect E p.1 (projectView p.2)))
  change |mass (E.law.map fun s => (s.2.1, E.out s))
      (fun p => viewOfferRedirect E p.1 (projectView p.2)) -
    mass (Live.runningCampaign (V2.ZK.uniformOfFintype (Keys h)) E.schedule E.build
      C.honest C.model.seedLaw) (fun p => viewOfferRedirect E p.1 (projectView p.2))| ≤
    seedCollisionLoss at hmarg
  have hdom := hdom.trans (by linarith only [(abs_sub_le_iff.mp hmarg).1] :
    mass (E.law.map fun s => (s.2.1, E.out s)) (fun p => viewOfferRedirect E p.1 (projectView p.2)) ≤
    mass (Live.runningCampaign (V2.ZK.uniformOfFintype (Keys h)) E.schedule E.build
      C.honest C.model.seedLaw) (fun p => viewOfferRedirect E p.1 (projectView p.2)) +
      seedCollisionLoss)
  have havgEq : mass (Live.runningCampaign (V2.ZK.uniformOfFintype (Keys h)) E.schedule E.build
      C.honest C.model.seedLaw) (fun p => viewOfferRedirect E p.1 (projectView p.2)) =
      V2.Redirect2.avg (fun x : Keys h =>
        mass ((V2.MultiRho3.runWith V2.MultiRho3.traceOrder v2EquivF_comp (E.plan x).family
          (C.honest x) (record (E.plan x).client [] []) (C.model.seedLaw x)).map projectView)
          (viewOfferRedirect E x)) := by
    have h1 := V2.Redirect2.jointMass_eq_avg (h := h)
      (rfl : V2.Redirect2.WalletKeysIndependentUniform (V2.ZK.uniformOfFintype (Keys h)))
      (fun x => (V2.MultiRho3.runWith V2.MultiRho3.traceOrder v2EquivF_comp (E.plan x).family
        (C.honest x) (record (E.plan x).client [] []) (C.model.seedLaw x)).map projectView)
      (viewOfferRedirect E)
    rw [← h1]
    unfold V2.Redirect2.jointMass Live.runningCampaign V2.Campaign.mass
    congr 1
    rw [PMF.map_bind, PMF.map_bind]
    apply congrArg (PMF.bind (V2.ZK.uniformOfFintype (Keys h)))
    funext x
    rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]
    rfl
  rw [havgEq] at hdom
  have hper : ∀ x : Keys h,
      mass ((V2.MultiRho3.runWith V2.MultiRho3.traceOrder v2EquivF_comp (E.plan x).family
        (C.honest x) (record (E.plan x).client [] []) (C.model.seedLaw x)).map projectView)
        (viewOfferRedirect E x) ≤
      mass μ (fun sw => V2.Redirect2.guessed x (wireAlgorithm E.build (publish E.schedule x) sw)) +
      mass μ (fun sw => V2.Redirect2.clash E.schedule x (wireAlgorithm E.build (publish E.schedule x) sw)) +
      overheadSim := by
    intro x
    have hpriv : V2.ZK3.Close
        (V2.MultiRho3.runWith V2.MultiRho3.traceOrder v2EquivF_comp (E.plan x).family
          (C.honest x) (record (E.plan x).client [] []) (C.model.seedLaw x))
        (Wire.interact12 v2EquivF_comp (E.plan x).family (record (E.plan x).client [] []) start)
        privacyLimit :=
      V2.MultiRho3.runningPrivacy v2EquivF_comp (E.plan x).family (C.honest x)
        (record (E.plan x).client [] []) (C.model.seedLaw x) (C.model.seedEntropy x)
        Qpriv Npriv Npriv (by omega) (C.model.rustMasked x)
    refine (simulate_view_of_privacyLimit hpriv (viewOfferRedirect E x)).trans ?_
    refine add_le_add ?_ le_rfl
    exact splitMass μ _ _ _ fun sw ⟨hview, hnoTx, hnotMiss⟩ =>
      sim_viewOfferRedirect_hits E vf alloc x sw hnoTx hnotMiss hview
  have hsum := (V2.Redirect2.avg_mono hper).trans_eq (by
    rw [V2.Redirect2.avg_add, V2.Redirect2.avg_add, V2.Redirect2.avg_const])
  unfold overheadPriv
  linarith only [hdom, hsum]

/-- Core variable-payment redirect reduction: bounds `mass E.law (redirectOn E cpi)` by the
expected success of the public-data wire extractor `wireAlgorithm E.build` (splitting into
`V2.Redirect2.guessed` and `V2.Redirect2.clash`) plus `overheadPriv`, with ZERO
`E.SerialReduction`, ZERO `E.Reduction`, and ZERO `TwoSliceAgreement`. -/
theorem variable_redirectOn_core (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid} {cpi : CpiMap R h Q}
    (vf : VerifierRefinesModel5)
    (rt : VisibleRuntimeOn E spec cpi)
    (C : E.Coupling) :
    mass E.law (redirectOn E cpi) ≤
      overheadPriv +
      V2.Redirect2.avg (fun x : Keys h =>
        mass (simWorldLaw12 v2EquivF_comp Npriv Qpriv)
          (fun sw => V2.Redirect2.guessed x (wireAlgorithm E.build (publish E.schedule x) sw))) +
      V2.Redirect2.avg (fun x : Keys h =>
        mass (simWorldLaw12 v2EquivF_comp Npriv Qpriv)
          (fun sw => V2.Redirect2.clash E.schedule x (wireAlgorithm E.build (publish E.schedule x) sw))) :=
  variable_redirectOn_core_of_dom E vf rt.alloc C (fun _ h => viewOfferRedirect_of_redirectOn rt h)

/-- Core variable-payment redirect reduction for `ExecutedVisibleRuntime` (ZERO `replayVisible`,
ZERO `replayOn`). -/
theorem variable_redirectOn_core_executed (G : ExecutedExperiment R I V h m Q k)
    {spec : VaultCustodySpec G.pool.pid} {cpi : CpiMap R h Q}
    (vf : VerifierRefinesModel5)
    (rt : ExecutedVisibleRuntime G spec cpi)
    (C : G.toExperiment.Coupling) :
    mass G.toExperiment.law (redirectOn G.toExperiment cpi) ≤
      overheadPriv +
      V2.Redirect2.avg (fun x : Keys h =>
        mass (simWorldLaw12 v2EquivF_comp Npriv Qpriv)
          (fun sw => V2.Redirect2.guessed x (wireAlgorithm G.build (publish G.schedule x) sw))) +
      V2.Redirect2.avg (fun x : Keys h =>
        mass (simWorldLaw12 v2EquivF_comp Npriv Qpriv)
          (fun sw => V2.Redirect2.clash G.schedule x (wireAlgorithm G.build (publish G.schedule x) sw))) :=
  variable_redirectOn_core_of_dom G.toExperiment vf rt.alloc C
    (fun _ h => viewOfferRedirect_of_redirectOn_executed rt h)

/-- **Variable-Payment Redirect Resistance (`OwnerNfPre` + `NullifierCR` form)**:
discharges `E.SerialReduction` / `E.Reduction` for arbitrary adaptive variable payments
(amounts, fees, recipients chosen adaptively by `E.build`) using `C : E.Coupling`,
`VisibleRuntimeOn`, `wireAccounted`, `OwnerNfPre`, and `NullifierCR`. -/
theorem variable_redirectOn_le (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid} {cpi : CpiMap R h Q}
    {meter : Meter h m k (Live.Tape Npriv Qpriv)} {U : ℕ}
    (vf : VerifierRefinesModel5)
    (rt : VisibleRuntimeOn E spec cpi)
    (C : E.Coupling)
    (paid : wireAccounted E.schedule E.build meter U)
    (pre : OwnerNfPre meter)
    (cr : NullifierCR meter) :
    mass E.law (redirectOn E cpi) ≤
      overheadPriv + V2.Redirect2.openingBound (V2.Campaign.work Npriv Qpriv k U) h m := by
  have hcore := variable_redirectOn_core E vf rt C
  have hcost := wireAccounted_within paid
  have hpre := pre E.schedule (simWorldLaw12 v2EquivF_comp Npriv Qpriv) (wireAlgorithm E.build)
    (V2.Campaign.work Npriv Qpriv k U) hcost
  have hcr := cr E.schedule (simWorldLaw12 v2EquivF_comp Npriv Qpriv) (wireAlgorithm E.build)
    (V2.Campaign.work Npriv Qpriv k U) hcost
  -- Notice `openingBound t h m = min 1 (ownerBound t h m + crBound t)`.
  -- If `ownerBound + crBound ≥ 1`, use the trivial bound `mass ≤ 1 ≤ overheadPriv + 1`.
  by_cases h1 : (V2.Redirect2.ownerBound (V2.Campaign.work Npriv Qpriv k U) h m : ℝ) +
      (V2.Redirect2.crBound (V2.Campaign.work Npriv Qpriv k U) : ℝ) ≤ 1
  · unfold V2.Redirect2.openingBound
    rw [min_eq_right h1]
    linarith only [hcore, hpre, hcr]
  · unfold V2.Redirect2.openingBound
    rw [min_eq_left (le_of_not_ge h1)]
    have hle1 : V2.Campaign.mass E.law (redirectOn E cpi) ≤ 1 := V2.SimSound3.yes_le_one _
    have hnn : 0 ≤ overheadPriv := by
      unfold overheadPriv overheadSim
      have hseed : 0 ≤ seedCollisionLoss := by unfold seedCollisionLoss; positivity
      have hp : 0 ≤ privacyLimit := by
        unfold privacyLimit Npriv Qpriv
        exact le_of_lt (lt_trans (by norm_num) V2.ZK3.Pin3.campaign.1)
      have ho : 0 ≤ V2.Campaign.oracleCost (Qpriv + 1124 * Npriv) := by
        unfold V2.Campaign.oracleCost
        have hf : (0 : ℚ) ≤ factor :=
          le_max_of_le_left (le_max_of_le_left zero_le_one)
        have hr : (0 : ℚ) ≤ readLimit := by
          unfold readLimit unit133; positivity
        have hj : (0 : ℚ) ≤ J (Qpriv + 1124 * Npriv) := by
          unfold J; positivity
        exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Rat.cast_nonneg.mpr (mul_nonneg hf hr)))
          (Rat.cast_nonneg.mpr hj)
      have hterm : 0 ≤ 1369 * (Npriv : ℝ) * ((Qpriv : ℝ) + 1124 * (Npriv : ℝ)) / (radix : ℝ) := by
        positivity
      exact add_nonneg (add_nonneg (add_nonneg hp hterm) ho) hseed
    linarith only [hle1, hnn]

/-- Standard 128-bit single-target level versions of `OwnerNfPre` and `NullifierCR`
(`level t = min 1 (t / 2^128)`), matching the Plonky3 0.6.1 128-bit design level. -/
def OwnerNfPreLevel {Ω : Type} (meter : Meter h m k Ω) : Prop :=
  ∀ d μ a t, within meter d μ a t →
    V2.Redirect2.avg (fun x : Keys h => mass μ (fun ω => V2.Redirect2.guessed x (a (publish d x) ω))) ≤
      level t

def NullifierCRLevel {Ω : Type} (meter : Meter h m k Ω) : Prop :=
  ∀ d μ a t, within meter d μ a t →
    V2.Redirect2.avg (fun x : Keys h => mass μ (fun ω => V2.Redirect2.clash d x (a (publish d x) ω))) ≤
      level t

/-- **Variable-Payment Redirect Resistance (128-bit work-curve `level` form)**:
bounds `mass E.law (redirectOn E cpi)` by `overheadPriv + 2 * level (work Npriv Qpriv k U)`. -/
theorem variable_redirectOn_level_le (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid} {cpi : CpiMap R h Q}
    {meter : Meter h m k (Live.Tape Npriv Qpriv)} {U : ℕ}
    (vf : VerifierRefinesModel5)
    (rt : VisibleRuntimeOn E spec cpi)
    (C : E.Coupling)
    (paid : wireAccounted E.schedule E.build meter U)
    (pre : OwnerNfPreLevel meter)
    (cr : NullifierCRLevel meter) :
    mass E.law (redirectOn E cpi) ≤
      overheadPriv + 2 * level (V2.Campaign.work Npriv Qpriv k U) := by
  have hcore := variable_redirectOn_core E vf rt C
  have hcost := wireAccounted_within paid
  have hpre := pre E.schedule (simWorldLaw12 v2EquivF_comp Npriv Qpriv) (wireAlgorithm E.build)
    (V2.Campaign.work Npriv Qpriv k U) hcost
  have hcr := cr E.schedule (simWorldLaw12 v2EquivF_comp Npriv Qpriv) (wireAlgorithm E.build)
    (V2.Campaign.work Npriv Qpriv k U) hcost
  linarith only [hcore, hpre, hcr]

/-- **Variable-Payment Redirect Resistance (`ExecutedVisibleRuntime`, ZERO `replayVisible`,
ZERO `replayOn`, constructive metered `wireAlgorithm`)**. -/
theorem variable_redirectOn_le_executed (G : ExecutedExperiment R I V h m Q k)
    {spec : VaultCustodySpec G.pool.pid} {cpi : CpiMap R h Q}
    {meter : Meter h m k (Live.Tape Npriv Qpriv)} {U : ℕ}
    (vf : VerifierRefinesModel5)
    (rt : ExecutedVisibleRuntime G spec cpi)
    (C : G.toExperiment.Coupling)
    (paid : wireAccounted G.schedule G.build meter U)
    (pre : OwnerNfPre meter)
    (cr : NullifierCR meter) :
    mass G.toExperiment.law (redirectOn G.toExperiment cpi) ≤
      overheadPriv + V2.Redirect2.openingBound (V2.Campaign.work Npriv Qpriv k U) h m := by
  have hcore := variable_redirectOn_core_executed G vf rt C
  have hcost := wireAccounted_within paid
  have hpre := pre G.schedule (simWorldLaw12 v2EquivF_comp Npriv Qpriv) (wireAlgorithm G.build)
    (V2.Campaign.work Npriv Qpriv k U) hcost
  have hcr := cr G.schedule (simWorldLaw12 v2EquivF_comp Npriv Qpriv) (wireAlgorithm G.build)
    (V2.Campaign.work Npriv Qpriv k U) hcost
  by_cases h1 : (V2.Redirect2.ownerBound (V2.Campaign.work Npriv Qpriv k U) h m : ℝ) +
      (V2.Redirect2.crBound (V2.Campaign.work Npriv Qpriv k U) : ℝ) ≤ 1
  · unfold V2.Redirect2.openingBound
    rw [min_eq_right h1]
    linarith only [hcore, hpre, hcr]
  · unfold V2.Redirect2.openingBound
    rw [min_eq_left (le_of_not_ge h1)]
    have hle1 : V2.Campaign.mass G.toExperiment.law (redirectOn G.toExperiment cpi) ≤ 1 :=
      V2.SimSound3.yes_le_one _
    have hnn : 0 ≤ overheadPriv := by
      unfold overheadPriv overheadSim
      have hseed : 0 ≤ seedCollisionLoss := by unfold seedCollisionLoss; positivity
      have hp : 0 ≤ privacyLimit := by
        unfold privacyLimit Npriv Qpriv
        exact le_of_lt (lt_trans (by norm_num) V2.ZK3.Pin3.campaign.1)
      have ho : 0 ≤ V2.Campaign.oracleCost (Qpriv + 1124 * Npriv) := by
        unfold V2.Campaign.oracleCost
        have hf : (0 : ℚ) ≤ factor :=
          le_max_of_le_left (le_max_of_le_left zero_le_one)
        have hr : (0 : ℚ) ≤ readLimit := by
          unfold readLimit unit133; positivity
        have hj : (0 : ℚ) ≤ J (Qpriv + 1124 * Npriv) := by
          unfold J; positivity
        exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Rat.cast_nonneg.mpr (mul_nonneg hf hr)))
          (Rat.cast_nonneg.mpr hj)
      have hterm : 0 ≤ 1369 * (Npriv : ℝ) * ((Qpriv : ℝ) + 1124 * (Npriv : ℝ)) / (radix : ℝ) := by
        positivity
      exact add_nonneg (add_nonneg (add_nonneg hp hterm) ho) hseed
    linarith only [hle1, hnn]

/-- **Variable-Payment Redirect Resistance (`ExecutedVisibleRuntime`, 128-bit work-curve `level`
form, ZERO `replayVisible`, ZERO `replayOn`, constructive metered `wireAlgorithm`)**. -/
theorem variable_redirectOn_level_le_executed (G : ExecutedExperiment R I V h m Q k)
    {spec : VaultCustodySpec G.pool.pid} {cpi : CpiMap R h Q}
    {meter : Meter h m k (Live.Tape Npriv Qpriv)} {U : ℕ}
    (vf : VerifierRefinesModel5)
    (rt : ExecutedVisibleRuntime G spec cpi)
    (C : G.toExperiment.Coupling)
    (paid : wireAccounted G.schedule G.build meter U)
    (pre : OwnerNfPreLevel meter)
    (cr : NullifierCRLevel meter) :
    mass G.toExperiment.law (redirectOn G.toExperiment cpi) ≤
      overheadPriv + 2 * level (V2.Campaign.work Npriv Qpriv k U) := by
  have hcore := variable_redirectOn_core_executed G vf rt C
  have hcost := wireAccounted_within paid
  have hpre := pre G.schedule (simWorldLaw12 v2EquivF_comp Npriv Qpriv) (wireAlgorithm G.build)
    (V2.Campaign.work Npriv Qpriv k U) hcost
  have hcr := cr G.schedule (simWorldLaw12 v2EquivF_comp Npriv Qpriv) (wireAlgorithm G.build)
    (V2.Campaign.work Npriv Qpriv k U) hcost
  linarith only [hcore, hpre, hcr]

private theorem readWireD1M_eq_of_wireEq
    (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (idx : ByteTraceIndex) {p₁ p₂ : Payment.Public} {env₁ env₂ : Envelope}
    {x₁ x₂ : Exchange.Bytes} (scan : Scan)
    (hpb : publicBytes p₁ env₁ = publicBytes p₂ env₂) (hx : x₁ = x₂) :
    readWireD1M tableA tableB idx p₁ env₁ x₁ scan =
      readWireD1M tableA tableB idx p₂ env₂ x₂ scan := by
  unfold readWireD1M
  rw [hpb, hx]
  rfl

private theorem wireRunBatch_eq_of_wireEq {j : ℕ} (z : Exchange.Trace) {b₁ b₂ : Fin j → Offer}
    (h : ∀ i, publicBytes (b₁ i).pay (b₁ i).env = publicBytes (b₂ i).pay (b₂ i).env ∧
      (b₁ i).proof = (b₂ i).proof) :
    wireRunBatch z b₁ = wireRunBatch z b₂ := by
  unfold wireRunBatch
  apply congrArg (fun f => indexByteTraceM z >>= f)
  funext idx
  apply congrArg tabM
  funext i
  exact readWireD1M_eq_of_wireEq v2TableA v2TableB idx V2.Sound.Geom.v2Scan (h i).1 (h i).2

/-- Pointwise invariance of the constructive metered wire extractor under `publicBytes` +
`proof` equivalence (completing the game equivalence for `wireAccounted`, since `recoverD1M`
does not depend on its unused `_s : Payment.Statement` parameter). -/
theorem wireAlgorithm_eq_of_offerAgree
    {build₁ build₂ : Public h m → Live.Plan I V Npriv Qpriv k}
    (hFam : ∀ pub, (build₁ pub).family = (build₂ pub).family)
    (hCli : ∀ pub, (build₁ pub).client = (build₂ pub).client)
    (hOff : ∀ pub v i,
      publicBytes ((build₁ pub).submit v i).pay ((build₁ pub).submit v i).env =
        publicBytes ((build₂ pub).submit v i).pay ((build₂ pub).submit v i).env ∧
      ((build₁ pub).submit v i).proof = ((build₂ pub).submit v i).proof) :
    wireAlgorithm build₁ = wireAlgorithm build₂ := by
  funext pub sw i
  unfold wireAlgorithm
  rw [hFam pub, hCli pub, wireRunBatch_eq_of_wireEq _ (fun j => hOff pub _ j)]

/-- Pointwise invariance of the metered batch step count `wireBatchSteps` under `publicBytes` +
`proof` equivalence. -/
theorem wireBatchSteps_eq_of_offerAgree
    {build₁ build₂ : Public h m → Live.Plan I V Npriv Qpriv k}
    (hFam : ∀ pub, (build₁ pub).family = (build₂ pub).family)
    (hCli : ∀ pub, (build₁ pub).client = (build₂ pub).client)
    (hOff : ∀ pub v i,
      publicBytes ((build₁ pub).submit v i).pay ((build₁ pub).submit v i).env =
        publicBytes ((build₂ pub).submit v i).pay ((build₂ pub).submit v i).env ∧
      ((build₁ pub).submit v i).proof = ((build₂ pub).submit v i).proof) :
    wireBatchSteps build₁ = wireBatchSteps build₂ := by
  funext pub sw
  unfold wireBatchSteps
  dsimp only
  rw [hFam pub, hCli pub, wireRunBatch_eq_of_wireEq _ (fun j => hOff pub _ j)]

/-- Full `wireAccounted` transfer under `publicBytes` + `proof` equivalence, completing the
game-equivalence transfer between `VisibleRuntimeOn` and `ExecutedVisibleRuntime`. -/
theorem wireAccounted_of_offerAgree
    {d : Schedule h m}
    {build₁ build₂ : Public h m → Live.Plan I V Npriv Qpriv k}
    {meter : Meter h m k (Live.Tape Npriv Qpriv)} {U : ℕ}
    (hFam : ∀ pub, (build₁ pub).family = (build₂ pub).family)
    (hCli : ∀ pub, (build₁ pub).client = (build₂ pub).client)
    (hOff : ∀ pub v i,
      publicBytes ((build₁ pub).submit v i).pay ((build₁ pub).submit v i).env =
        publicBytes ((build₂ pub).submit v i).pay ((build₂ pub).submit v i).env ∧
      ((build₁ pub).submit v i).proof = ((build₂ pub).submit v i).proof)
    (hPaid : wireAccounted d build₁ meter U) :
    wireAccounted d build₂ meter U := by
  unfold wireAccounted at hPaid ⊢
  rw [← wireAlgorithm_eq_of_offerAgree hFam hCli hOff,
      ← wireBatchSteps_eq_of_offerAgree hFam hCli hOff]
  exact hPaid

end VariableExtractor

#print axioms tr_ask_consistent
#print axioms recorded_tr_ask_to_tr_pure_final
#print axioms f5IsExcludedM_val_iff
#print axioms findOutsideLoopM_cost_le
#print axioms findOutsideLoopM_val_eq
#print axioms replayWireTranscriptM_cost_le
#print axioms replayWireTranscriptM_eq_replayByteTranscriptM
#print axioms wireRunBatch_cost_le
#print axioms wireBatchSteps_le
#print axioms wireAccounted_within
#print axioms viewOfferRedirect_of_redirectOn
#print axioms viewOfferRedirect_of_redirectOn_executed
#print axioms sim_viewOfferRedirect_hits
#print axioms simulate_view_of_privacyLimit
#print axioms variable_redirectOn_core
#print axioms variable_redirectOn_core_executed
#print axioms variable_redirectOn_le
#print axioms variable_redirectOn_le_executed
#print axioms variable_redirectOn_level_le
#print axioms variable_redirectOn_level_le_executed
#print axioms wireAlgorithm_eq_of_offerAgree
#print axioms wireBatchSteps_eq_of_offerAgree
#print axioms wireAccounted_of_offerAgree

end V2.Funds12
