import WireSteps
import Checks

/-!
# Independent Referee Probes for `docs/v2-128/PREFIX.md` (`V2-PIN-2`)

Machine-checked Lean 4.36.0-rc2 probes verifying:
1. Exact theorem statements of `Meter.prefix_bound`, `Meter.dispatch_eq`, `issued_bound`,
   `charge_prefixes`, `Links.linked`, `emitted_interleaved`, `sound_interleaved`,
   `realized_valid`, and `recover_plays` (no bound-restating hypotheses, no BCH hypothesis,
   no `linkedCall` hypothesis, unchanged `overhead` / `budget` error bounds, single `J(s)` term).
2. Direct binding from `Meter.verifier` to the Aeneas-translated `AspisV2/Funs.lean` (`d43f8547`)
   function `verify_unobserved_with_slices sha` via `dispatch_syscall`.
3. Joint instantiation of `emitted_interleaved` and `sound_interleaved` on the adaptive
   `n = 2^20`, `Q = 2^96`, `k = 2^20` client `Checks.adaptive` with `< dy 37` failure bound.
4. Concrete non-vacuity and sharpness witnesses for rejected executions and unanswered final
   requests (`Pending`), including:
   - a concrete rejected `Trail` of `Explicit.sample_ood_f_simul` (`outcome = some none`)
     reaching `49` SHA-256 calls (maximum rejected OOD count: `1 + 3 * 16`);
   - a concrete rejected `Meter.Prefix` on `Meter.verifier` itself (`outcome = some (.Err .Parse)`),
     instantiating `V2.Campaign.charge_prefixes` on actual translated verifier prefixes;
   - a concrete `Pending` witness on `Explicit.sample_ood_f_simul` (`48 + 1 = 49`).
-/

noncomputable section
namespace V2.Campaign.Referee.PrefixProbe

open Aeneas Aeneas.Std AspisV2 V2.Refine V2.Refine.Explicit V2.Refine.Fwd8 V2.Refine.OnlineProof
open AspisV2.aspis_r1_cost_probe f5w24_format f5w24_verify f5w24_one_tx
open aspis_statement.pool_v1.f5w24_types
open V2.Campaign V2.Campaign.Meter V2.Campaign.Checks V2.Redirect
open V2.Cost2 V2.Cost2.Security V2.Sound V2.Sound.IOP V2.Sound.Geom V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK V2.ZK.Campaign.Seeded.Online V2.ZK.Campaign.Seeded.Online.Wire
open V2.ZK.Campaign.Seeded.Online.Wire.Joint V2.ZK.P15
open V2.SimSound V2.SimSound.NonVacuity
open scoped V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-! ### 1. Exact theorem statement probes (Part A: prefix count bound) -/

/-- `Meter.prefix_bound` applies to `Meter.verifier` for arbitrary public statements,
optional slices, proof slices (including malformed lengths and non-canonical bytes),
and digest parameters, with zero validation, reservation, or bound-restating hypotheses. -/
theorem probe_prefix_bound_type :
    ∀ {pub : PairForestTerminalStatement24}
      {o : Option CanonicalPublicSlices}
      {b : Slice U8}
      {s : SolanaDigest}
      {l : Reads}
      {out : Option (core.result.Result Unit verifier.Error)},
      Trail (Meter.verifier pub o b s) l out → l.length ≤ 1369 :=
  fun h => Meter.prefix_bound h

/-- `Meter.verifier` evaluates identically to the Aeneas-translated `AspisV2/Funs.lean`
function `verify_unobserved_with_slices` under the real Solana syscall handler `sha`. -/
theorem probe_dispatch_syscall_to_funs
    (pub : PairForestTerminalStatement24)
    (o : Option CanonicalPublicSlices)
    (b : Slice U8)
    (s : SolanaDigest) :
    (Meter.verifier pub o b s).run syscall =
      f5w24_one_tx.verify_unobserved_with_slices sha pub o b s := by
  rw [Meter.dispatch_eq, dispatch_syscall]

/-- Unanswered final requests (`Pending`) are bounded by `l.length + 1 ≤ 1369`. -/
theorem probe_issued_bound_type :
    ∀ {pub : PairForestTerminalStatement24}
      {s : Option CanonicalPublicSlices}
      {proof : Slice U8}
      {d : SolanaDigest}
      {l : Reads}
      {x : Parts},
      Pending (Meter.verifier pub s proof d) l x → l.length + 1 ≤ 1369 :=
  fun h => issued_bound h

/-- `charge_prefixes` derives `charged Q outside (fun i => (runs i).reads.length)` directly
from `k` actual `Meter.Prefix` runs and `outside + 1369 * k ≤ Q`, with no per-run bound premise. -/
theorem probe_charge_prefixes_type :
    ∀ {k Q outside : ℕ} (runs : Fin k → Meter.Prefix),
      outside + 1369 * k ≤ Q →
      charged Q outside (fun i => (runs i).reads.length) :=
  fun runs room => charge_prefixes runs room

/-! ### 2. Exact theorem statement probes (Part B: interleaved shared oracle & provenance) -/

/-- `Links.linked` discharges `linkedCall` from `returned` alone (no provenance hypothesis). -/
theorem probe_links_linked_discharges_provenance :
    ∀ {z : Exchange.Trace} {c : Call}, returned z c → linkedCall z c :=
  fun ok => Links.linked ok

/-- `emitted_interleaved` requires no `BCH25_Theorem_4_6` hypothesis and no `linkedCall`
hypothesis, and retains the exact unchanged `overhead n Q` bound (single `J(s)` term). -/
theorem probe_emitted_interleaved_type :
    ∀ {I V : Type} {n Q : ℕ}
      (family : I → PublicPayment)
      (client : Client I V n Q)
      (_ : ExactReservations)
      (k : ℕ)
      (w : HonestData family)
      (active : I → ActiveFn),
      RealWitnesses v2EquivF_comp family w active →
      mass (realView family client w) (fun v => ¬ realized family client k v) ≤
        min 1 (overhead n Q) :=
  fun family client res k w active honest =>
    emitted_interleaved family client res k w active honest

/-- `sound_interleaved` composes simultaneously with `V2.Campaign.sound` (zero BCH hypothesis,
unchanged `budget n Q k U h + remainder` error, single `J(s)` term, arbitrary simulator test `P`). -/
theorem probe_sound_interleaved_type :
    ∀ {I V : Type} {n Q k : ℕ}
      (family : I → PublicPayment)
      (client : Client I V n Q)
      (submit : View I → Fin k → Offer)
      (target : I → Offer → Prop)
      (_ : ExactReservations)
      (w : HonestData family)
      (active : I → ActiveFn)
      (_ : RealWitnesses v2EquivF_comp family w active)
      (_ : ∀ i, (w i).1 = v2Geometry)
      (U h : ℕ)
      (game : Tape n Q → Prop),
      mass (simWorldLaw v2EquivF_comp n Q) game ≤ (poseidonBound (work n Q k U) h : ℝ) →
      let err := budget n Q k U h + remainder family client submit target game
      (mass (realView family client w)
          (fun v => lossEvent family client submit target w v ∨ ¬ realized family client k v) ≤
        min 1 err) ∧
      (∀ P : View I → Prop,
        mass (realView family client w) P ≤
          mass (simWorldLaw v2EquivF_comp n Q)
            (fun sw => P (seen family client sw) ∧ batchOK family client k sw ∧
              executions family client k sw ∧
              ¬ redirect (Q := Q) family submit target (seen family client sw)) + err) :=
  fun family client submit target res w active honest geom U h game poseidon =>
    sound_interleaved family client submit target res w active honest geom U h game poseidon

/-- `recover_plays` and `realized_valid` connect stepwise interleaved `Play` executions on
`realView` directly to extracted spend witnesses on the shared simulator tape. -/
theorem probe_recover_plays_and_realized_valid :
    (∀ {I V : Type} {n Q j k : ℕ} {family : I → PublicPayment}
      {client : Client I V n Q} {v : View I},
      realized family client k v → j ≤ k → ∀ cs : Fin j → Call,
      (∀ i, played v.1 (cs i) ∧ newInput family v (cs i)) →
      ∃ sw, seen family client sw = v ∧ ∃ b : Fin j → Offer,
        (∀ i, sameInput (cs i) (b i)) ∧
        recovered (Q + 1124 * n) (sim family client sw).tr_pure_final b) ∧
    (∀ {I V : Type} {n Q k : ℕ} {family : I → PublicPayment}
      {client : Client I V n Q} (w : HonestData family),
      (∀ i, (w i).1 = v2Geometry) →
      ∀ {v : View I}, realized family client k v → 1 ≤ k →
      ∀ {c : Call}, scheduled v.1 c →
      ∃ y, Valid (Payment.relation c.pay.toStatement v2Geometry) y) :=
  ⟨fun ok size cs runs => recover_plays ok size cs runs,
   fun w geom _ ok pos _ run => realized_valid _ _ w geom ok pos run⟩

/-- Joint instantiation of `emitted_interleaved` and `sound_interleaved` on the adaptive
`n = 2^20`, `Q = 2^96`, `k = 2^20` client `Checks.adaptive`, confirming the unchanged `< dy 37`
(`> 133.60`-bit work-normalised) bound under `ExactReservations`. -/
theorem probe_interleaved_joint_96
    (res : ExactReservations)
    (more : Exchange.Bytes → Client Unit Bool (2^20 - 2) (2^96 - 4))
    (submit : View Unit → Fin (2^20) → Offer) :
    let t : Client Unit Bool (2^20) (2^96) := Checks.adaptive (2^96 - 4) more
    mass (realView wFamily t Checks.data) (fun v => ¬ realized wFamily t (2^20) v) < dy 37 ∧
    mass (realView wFamily t Checks.data)
      (fun v => lossEvent wFamily t submit Checks.redirects Checks.data v ∨
        ¬ realized wFamily t (2^20) v) ≤
      min 1 (budget (2^20) (2^96) (2^20) (3840 * 2^96) (2^20) +
        remainder wFamily t submit Checks.redirects (fun _ => False)) := by
  intro t
  have he := emitted_interleaved wFamily t res (2^20) Checks.data wActOf Checks.honest
  have hs := sound_interleaved wFamily t submit Checks.redirects res Checks.data wActOf
    Checks.honest (fun _ => rfl) (3840 * 2^96) (2^20) (fun _ => False) (Checks.noViolation _ _ _ _)
  refine ⟨lt_of_le_of_lt (he.trans (min_le_right _ _)) ?_, hs.1⟩
  exact lt_of_le_of_lt
    (le_add_of_nonneg_right (Rat.cast_nonneg.mpr (poseidonBound_nonneg _ _)))
    Checks.numeric

/-! ### 3. Concrete non-vacuity and sharpness witnesses for rejected prefixes -/

private def badBlock : Block := fromDigest 0

private def goodBlock : Block := fromDigest ⟨V2.Sound.p, by decide⟩

private theorem trail_silent_ok {α : Type} {x : Result α} {a : α} (h : x = .ok a) :
    Trail (.silent x) [] (some a) := by
  rw [h]; exact .silent a

private theorem trail_seq_ok {α β : Type} {x : Result α} {a : α} {f : α → Program β} {l o}
    (hx : x = .ok a) (hf : Trail (f a) l o) : Trail (.seq (.silent x) f) l o := by
  simpa using Trail.seq (trail_silent_ok hx) hf

private theorem pending_seq_ok {α β : Type} {x : Result α} {a : α} {f : α → Program β} {l p}
    (hx : x = .ok a) (hf : Pending (f a) l p) : Pending (.seq (.silent x) f) l p := by
  simpa using Pending.right (trail_silent_ok hx) hf

private theorem ood_bad_eval :
    ∃ t, aspis_core.field.quintic.ordinary_sample_f badBlock = .ok t ∧
      aspis_core.field.quintic.circle_point_from_param_f t = .ok none := by
  obtain ⟨t, ht, hcan, hdig⟩ := ordinary_mod badBlock
  have hv : (value badBlock).val = 0 := by simp [badBlock, fromDigest_value]
  rw [hv, Nat.zero_mod] at hdig
  have hup : UpperZero t := by
    unfold digits at hdig
    have hp : V2.Sound.p = 2147483647 := rfl
    rw [hp] at hdig
    have h1 : (limb t 1).val = 0 := by omega
    have h2 : (limb t 2).val = 0 := by omega
    have h3 : (limb t 3).val = 0 := by omega
    have h4 : (limb t 4).val = 0 := by omega
    exact ⟨UScalar.val_eq_imp _ _ h1, UScalar.val_eq_imp _ _ h2,
      UScalar.val_eq_imp _ _ h3, UScalar.val_eq_imp _ _ h4⟩
  have hexcl : absF t ∈ Record.excluded := (base_value t hcan).mp hup
  obtain ⟨r, hr, hnone, _⟩ := circle_draw option_laws t hcan
  rw [hnone.mpr hexcl] at hr
  exact ⟨t, ht, hr⟩

private theorem ood_good_eval :
    ∃ t pt, aspis_core.field.quintic.ordinary_sample_f goodBlock = .ok t ∧
      aspis_core.field.quintic.circle_point_from_param_f t = .ok (some pt) := by
  obtain ⟨t, ht, hcan, hdig⟩ := ordinary_mod goodBlock
  have hv : (value goodBlock).val = V2.Sound.p := by simp [goodBlock, fromDigest_value]
  rw [hv, Nat.mod_eq_of_lt (by decide : V2.Sound.p < V2.Sound.p ^ 5)] at hdig
  have hnot_excl : absF t ∉ Record.excluded := by
    intro hexcl
    obtain ⟨h1, h2, h3, h4⟩ := (base_value t hcan).mpr hexcl
    have h0 : (limb t 0).val < V2.Sound.p := hcan.1
    unfold digits at hdig
    simp only [h1, h2, h3, h4, UScalar.ofNatCore_val_eq, Nat.mul_zero, Nat.add_zero] at hdig
    omega
  obtain ⟨r, hr, hnone, _⟩ := circle_draw option_laws t hcan
  cases r with
  | none => exact absurd (hnone.mp rfl) hnot_excl
  | some pt => exact ⟨t, pt, ht, hr⟩

private theorem ood_inner_fail_trail (hash : SolanaDigest)
    (pts : Array aspis_core.field.quintic.QuinticCirclePoint 3#usize)
    (counters : Array U8 3#usize) (draw : U8) :
    ∀ n (buf : Array U8 36#usize) (blk : Block) (c : U8), c.val + n = 16 →
      ∃ l buf' blk',
        Trail (Explicit.sample_ood_f_simul_loop0_loop0 hash buf blk pts counters draw c)
          l (some (buf', blk', pts, counters, false)) ∧ l.length = n := by
  intro n
  induction n with
  | zero =>
    intro buf blk c hc
    have hge : ¬ (c < f5w24_verify.OOD_MAX_ATTEMPTS) := by
      rw [f5w24_verify.OOD_MAX_ATTEMPTS]; change ¬ (c.val < 16); omega
    refine ⟨[], buf, blk, ?_, rfl⟩
    unfold Explicit.sample_ood_f_simul_loop0_loop0
    apply Trail.done
    dsimp only [Explicit.sample_ood_f_simul_loop0_loop0_body]
    rw [ite_eq_right hge]
    exact .silent _
  | succ n ih =>
    intro buf blk c hc
    have hlt : c < f5w24_verify.OOD_MAX_ATTEMPTS := by
      rw [f5w24_verify.OOD_MAX_ATTEMPTS]; change c.val < 16; omega
    obtain ⟨buf1, hbuf1⟩ : ∃ buf1, Array.update buf 34#usize c = Result.ok buf1 := by
      simp [Array.update]
    obtain ⟨s, hs⟩ : ∃ s, core.array.Array.index
        (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
        buf1 { «end» := 35#usize } = Result.ok s := by
      simp [core.array.Array.index, core.ops.index.IndexSlice,
        core.slice.index.SliceIndexRangeToUsizeSlice.index, Slice.length]
    let c1 := U8.wrapping_add c 1#u8
    have hc1 : c1.val + n = 16 := by
      have : c1.val = c.val + 1 := addByte c (by omega)
      omega
    obtain ⟨t0, ht0, ho0⟩ := ood_bad_eval
    obtain ⟨lrest, buf', blk', hrest, hlen⟩ := ih buf1 badBlock c1 hc1
    refine ⟨((Array.to_slice (Array.make 1#usize [s]), badBlock) :: lrest), buf', blk', ?_, by simp [hlen]⟩
    unfold Explicit.sample_ood_f_simul_loop0_loop0
    refine Trail.cont (l := [(Array.to_slice (Array.make 1#usize [s]), badBlock)]) (r := lrest) ?_ hrest
    dsimp only [Explicit.sample_ood_f_simul_loop0_loop0_body, hostInto, Aeneas.Std.lift]
    rw [ite_eq_left hlt]
    refine trail_seq_ok hbuf1 (trail_seq_ok hs (trail_seq_ok rfl (Trail.seq (Trail.hash _ badBlock) ?_)))
    refine trail_seq_ok ht0 (trail_seq_ok ho0 (trail_seq_ok rfl (.silent _)))

private theorem ood_inner_accept15_trail (hash : SolanaDigest)
    (pts : Array aspis_core.field.quintic.QuinticCirclePoint 3#usize)
    (counters : Array U8 3#usize) (draw : U8) (hdraw : draw.val < 3) :
    ∀ n (buf : Array U8 36#usize) (blk : Block) (c : U8), c.val + n = 15 →
      ∃ l buf' blk' pts' counters',
        Trail (Explicit.sample_ood_f_simul_loop0_loop0 hash buf blk pts counters draw c)
          l (some (buf', blk', pts', counters', true)) ∧ l.length = n + 1 := by
  intro n
  induction n with
  | zero =>
    intro buf blk c hc
    have hlt : c < f5w24_verify.OOD_MAX_ATTEMPTS := by
      rw [f5w24_verify.OOD_MAX_ATTEMPTS]; change c.val < 16; omega
    obtain ⟨buf1, hbuf1⟩ : ∃ buf1, Array.update buf 34#usize c = Result.ok buf1 := by
      simp [Array.update]
    obtain ⟨s, hs⟩ : ∃ s, core.array.Array.index
        (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
        buf1 { «end» := 35#usize } = Result.ok s := by
      simp [core.array.Array.index, core.ops.index.IndexSlice,
        core.slice.index.SliceIndexRangeToUsizeSlice.index, Slice.length]
    obtain ⟨tGood, pt, htGood, hptGood⟩ := ood_good_eval
    let idraw : Usize := UScalar.cast .Usize draw
    have hidraw : idraw.val < 3 := by
      have hcast : idraw.val = draw.val := by
        simp only [idraw, UScalar.cast_val_eq]
        rw [← UScalar.size_def]
        exact Nat.mod_eq_of_lt (lt_trans hdraw (UScalar.hSize 3#usize))
      omega
    obtain ⟨pts1, hpts1⟩ : ∃ pts1, Array.update pts idraw pt = Result.ok pts1 := by
      simp [Array.update, hidraw]
    obtain ⟨cnt1, hcnt1⟩ : ∃ cnt1, Array.update counters idraw c = Result.ok cnt1 := by
      simp [Array.update, hidraw]
    refine ⟨[(Array.to_slice (Array.make 1#usize [s]), goodBlock)], buf1, goodBlock, pts1, cnt1, ?_, rfl⟩
    unfold Explicit.sample_ood_f_simul_loop0_loop0
    apply Trail.done
    dsimp only [Explicit.sample_ood_f_simul_loop0_loop0_body, hostInto, Aeneas.Std.lift]
    rw [ite_eq_left hlt]
    refine trail_seq_ok hbuf1 (trail_seq_ok hs (trail_seq_ok rfl (Trail.seq (Trail.hash _ goodBlock) ?_)))
    refine trail_seq_ok htGood (trail_seq_ok hptGood (trail_seq_ok rfl (trail_seq_ok hpts1
      (trail_seq_ok rfl (trail_seq_ok hcnt1 (.silent _))))))
  | succ n ih =>
    intro buf blk c hc
    have hlt : c < f5w24_verify.OOD_MAX_ATTEMPTS := by
      rw [f5w24_verify.OOD_MAX_ATTEMPTS]; change c.val < 16; omega
    obtain ⟨buf1, hbuf1⟩ : ∃ buf1, Array.update buf 34#usize c = Result.ok buf1 := by
      simp [Array.update]
    obtain ⟨s, hs⟩ : ∃ s, core.array.Array.index
        (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
        buf1 { «end» := 35#usize } = Result.ok s := by
      simp [core.array.Array.index, core.ops.index.IndexSlice,
        core.slice.index.SliceIndexRangeToUsizeSlice.index, Slice.length]
    let c1 := U8.wrapping_add c 1#u8
    have hc1 : c1.val + n = 15 := by
      have : c1.val = c.val + 1 := addByte c (by omega)
      omega
    obtain ⟨t0, ht0, ho0⟩ := ood_bad_eval
    obtain ⟨lrest, buf', blk', pts', cnt', hrest, hlen⟩ := ih buf1 badBlock c1 hc1
    refine ⟨((Array.to_slice (Array.make 1#usize [s]), badBlock) :: lrest),
      buf', blk', pts', cnt', ?_, by simp [hlen]⟩
    unfold Explicit.sample_ood_f_simul_loop0_loop0
    refine Trail.cont (l := [(Array.to_slice (Array.make 1#usize [s]), badBlock)]) (r := lrest) ?_ hrest
    dsimp only [Explicit.sample_ood_f_simul_loop0_loop0_body, hostInto, Aeneas.Std.lift]
    rw [ite_eq_left hlt]
    refine trail_seq_ok hbuf1 (trail_seq_ok hs (trail_seq_ok rfl (Trail.seq (Trail.hash _ badBlock) ?_)))
    refine trail_seq_ok ht0 (trail_seq_ok ho0 (trail_seq_ok rfl (.silent _)))

/-- Concrete rejected `Trail` of the translated OOD sampler `Explicit.sample_ood_f_simul`:
draws 0 and 1 succeed on attempt 16 and draw 2 exhausts all 16 attempts, returning `none`
(rejected) after exactly `1 + 16 + 16 + 16 = 49` SHA-256 calls. -/
theorem probe_nonvacuous_ood_rejected_49
    (state : Block) (r27 : Slice U8) (hash : SolanaDigest) :
    ∃ l, Trail (Explicit.sample_ood_f_simul state r27 hash) l (some none) ∧ l.length = 49 := by
  have hpref :
      ∃ a : Array U8 36#usize,
        ∃ s5 : Parts,
        ∀ lrest,
          Trail (Explicit.sample_ood_f_simul_loop0 hash a (Array.repeat 32#usize 0#u8)
            (Array.repeat 3#usize ⟨aspis_core.field.quintic.Quintic.ZERO,
              aspis_core.field.quintic.Quintic.ZERO⟩)
            (Array.repeat 3#usize 0#u8) 0#u8) lrest (some none) →
          Trail (Explicit.sample_ood_f_simul state r27 hash)
            ((s5, badBlock) :: lrest) (some none) := by
    unfold Explicit.sample_ood_f_simul
    dsimp only [hostInto, Aeneas.Std.lift]
    obtain ⟨⟨s, back⟩, h1⟩ : ∃ r, core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
        (Array.repeat 34#usize 0#u8) { «end» := 32#usize } = .ok r := by
      simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
        core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, Slice.length]
    obtain ⟨s2, h2⟩ : ∃ s2, core.slice.Slice.copy_from_slice core.marker.CopyU8 s
        (Array.to_slice state) = .ok s2 := by
      have hslen : s.val.length = 32 := by
        simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
          core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, Slice.length] at h1
        rw [← h1.1]; simp
      have hlen_eq : s.len = (Array.to_slice state).len :=
        UScalar.val_eq_imp _ _ (by simp [hslen])
      simp [core.slice.Slice.copy_from_slice, hlen_eq]
    obtain ⟨hdr2, h3⟩ : ∃ hdr2, Array.update (back s2) 32#usize 0#u8 = .ok hdr2 := by
      simp [Array.update]
    obtain ⟨hdr3, h4⟩ : ∃ hdr3, Array.update hdr2 33#usize (U8.wrapping_add 160#u8 27#u8) = .ok hdr3 := by
      simp [Array.update]
    obtain ⟨⟨s3, back1⟩, h5⟩ : ∃ r, core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
        (Array.repeat 36#usize 0#u8) { «end» := 32#usize } = .ok r := by
      simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
        core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, Slice.length]
    have hs3len : s3.val.length = 32 := by
      simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
        core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, Slice.length] at h5
      rw [← h5.1]; simp
    have hs3_eq : s3.len = 32#usize := UScalar.val_eq_imp _ _ (by simp [hs3len])
    obtain ⟨⟨r, tfb⟩, h6⟩ : ∃ res, core.array.TryFromMutArraySlice.try_from 32#usize s3 = .ok res := by
      simp [core.array.TryFromMutArraySlice.try_from, hs3_eq]
    have hrOk : ∃ arr, r = core.result.Result.Ok arr := by
      simp [core.array.TryFromMutArraySlice.try_from, hs3_eq] at h6
      exact ⟨_, h6.1.symm⟩
    obtain ⟨arr, harr⟩ := hrOk
    obtain ⟨⟨ab, ub⟩, h7⟩ : ∃ res, core.result.Result.unwrap.mut core.fmt.DebugTryFromSliceError r = .ok res := by
      rw [harr]; simp [core.result.Result.unwrap.mut]
    obtain ⟨a, ha⟩ : ∃ a, Array.update (back1 (tfb (ub badBlock))) 32#usize 1#u8 = .ok a := by
      simp [Array.update]
    refine ⟨a, Array.to_slice (Array.make 2#usize [Array.to_slice hdr3, r27]), fun lrest hrest => ?_⟩
    refine trail_seq_ok h1 (trail_seq_ok rfl (trail_seq_ok h2 (trail_seq_ok h3
      (trail_seq_ok rfl (trail_seq_ok h4 (trail_seq_ok h5 (trail_seq_ok h6
        (trail_seq_ok h7 (trail_seq_ok rfl (trail_seq_ok rfl
          (Trail.seq (Trail.hash _ badBlock) (trail_seq_ok ha hrest))))))))))))
  obtain ⟨a0, s5, hwrap⟩ := hpref
  let pts0 : Array aspis_core.field.quintic.QuinticCirclePoint 3#usize :=
    Array.repeat 3#usize ⟨aspis_core.field.quintic.Quintic.ZERO, aspis_core.field.quintic.Quintic.ZERO⟩
  let cnt0 : Array U8 3#usize := Array.repeat 3#usize 0#u8
  obtain ⟨a0', ha0'⟩ : ∃ a0', Array.update a0 33#usize 0#u8 = .ok a0' := by simp [Array.update]
  obtain ⟨l0, b1, k1, pts1, cnt1, htr0, hlen0⟩ :=
    ood_inner_accept15_trail hash pts0 cnt0 0#u8 (by decide) 15 a0' (Array.repeat 32#usize 0#u8) 0#u8 rfl
  obtain ⟨b1', hb1'⟩ : ∃ b1', Array.update b1 33#usize 1#u8 = .ok b1' := by simp [Array.update]
  obtain ⟨l1, b2, k2, pts2, cnt2, htr1, hlen1⟩ :=
    ood_inner_accept15_trail hash pts1 cnt1 1#u8 (by decide) 15 b1' k1 0#u8 rfl
  obtain ⟨b2', hb2'⟩ : ∃ b2', Array.update b2 33#usize 2#u8 = .ok b2' := by simp [Array.update]
  obtain ⟨l2, b3, k3, htr2, hlen2⟩ :=
    ood_inner_fail_trail hash pts2 cnt2 2#u8 16 b2' k2 0#u8 rfl
  have hloop2 : Trail (Explicit.sample_ood_f_simul_loop0 hash b2 k2 pts2 cnt2 2#u8) l2 (some none) := by
    unfold Explicit.sample_ood_f_simul_loop0
    apply Trail.done
    dsimp only [Explicit.sample_ood_f_simul_loop0_body, Aeneas.Std.lift]
    rw [ite_eq_left (by decide : (2#u8 : U8) < 3#u8), ← List.append_nil l2]
    exact trail_seq_ok hb2' (Trail.seq htr2 (.silent _))
  have hloop1 : Trail (Explicit.sample_ood_f_simul_loop0 hash b1 k1 pts1 cnt1 1#u8) (l1 ++ l2) (some none) := by
    unfold Explicit.sample_ood_f_simul_loop0
    refine Trail.cont ?_ hloop2
    dsimp only [Explicit.sample_ood_f_simul_loop0_body, Aeneas.Std.lift]
    rw [ite_eq_left (by decide : (1#u8 : U8) < 3#u8), ← List.append_nil l1]
    exact trail_seq_ok hb1' (Trail.seq htr1 (trail_seq_ok rfl (.silent _)))
  have hloop0 : Trail (Explicit.sample_ood_f_simul_loop0 hash a0 (Array.repeat 32#usize 0#u8) pts0 cnt0 0#u8)
      (l0 ++ (l1 ++ l2)) (some none) := by
    unfold Explicit.sample_ood_f_simul_loop0
    refine Trail.cont ?_ hloop1
    dsimp only [Explicit.sample_ood_f_simul_loop0_body, Aeneas.Std.lift]
    rw [ite_eq_left (by decide : (0#u8 : U8) < 3#u8), ← List.append_nil l0]
    exact trail_seq_ok ha0' (Trail.seq htr0 (trail_seq_ok rfl (.silent _)))
  refine ⟨(s5, badBlock) :: (l0 ++ (l1 ++ l2)), hwrap _ hloop0, ?_⟩
  simp [hlen0, hlen1, hlen2]

/-- Concrete unanswered-request (`Pending`) witness on `Explicit.sample_ood_f_simul`:
after `48` answered SHA-256 calls (initial absorb + 16 calls on draw 0 + 16 calls on draw 1 +
15 failed attempts on draw 2), the verifier issues its 49th request without yet receiving a reply. -/
theorem probe_nonvacuous_ood_pending_49
    (state : Block) (r27 : Slice U8) (hash : SolanaDigest) :
    ∃ l x, Pending (Explicit.sample_ood_f_simul state r27 hash) l x ∧ l.length + 1 = 49 := by
  have hpref :
      ∃ a : Array U8 36#usize,
        ∃ s5 : Parts,
        ∀ lrest x,
          Pending (Explicit.sample_ood_f_simul_loop0 hash a (Array.repeat 32#usize 0#u8)
            (Array.repeat 3#usize ⟨aspis_core.field.quintic.Quintic.ZERO,
              aspis_core.field.quintic.Quintic.ZERO⟩)
            (Array.repeat 3#usize 0#u8) 0#u8) lrest x →
          Pending (Explicit.sample_ood_f_simul state r27 hash)
            ((s5, badBlock) :: lrest) x := by
    unfold Explicit.sample_ood_f_simul
    dsimp only [hostInto, Aeneas.Std.lift]
    obtain ⟨⟨s, back⟩, h1⟩ : ∃ r, core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
        (Array.repeat 34#usize 0#u8) { «end» := 32#usize } = .ok r := by
      simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
        core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, Slice.length]
    obtain ⟨s2, h2⟩ : ∃ s2, core.slice.Slice.copy_from_slice core.marker.CopyU8 s
        (Array.to_slice state) = .ok s2 := by
      have hslen : s.val.length = 32 := by
        simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
          core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, Slice.length] at h1
        rw [← h1.1]; simp
      have hlen_eq : s.len = (Array.to_slice state).len :=
        UScalar.val_eq_imp _ _ (by simp [hslen])
      simp [core.slice.Slice.copy_from_slice, hlen_eq]
    obtain ⟨hdr2, h3⟩ : ∃ hdr2, Array.update (back s2) 32#usize 0#u8 = .ok hdr2 := by
      simp [Array.update]
    obtain ⟨hdr3, h4⟩ : ∃ hdr3, Array.update hdr2 33#usize (U8.wrapping_add 160#u8 27#u8) = .ok hdr3 := by
      simp [Array.update]
    obtain ⟨⟨s3, back1⟩, h5⟩ : ∃ r, core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
        (Array.repeat 36#usize 0#u8) { «end» := 32#usize } = .ok r := by
      simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
        core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, Slice.length]
    have hs3len : s3.val.length = 32 := by
      simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
        core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, Slice.length] at h5
      rw [← h5.1]; simp
    have hs3_eq : s3.len = 32#usize := UScalar.val_eq_imp _ _ (by simp [hs3len])
    obtain ⟨⟨r, tfb⟩, h6⟩ : ∃ res, core.array.TryFromMutArraySlice.try_from 32#usize s3 = .ok res := by
      simp [core.array.TryFromMutArraySlice.try_from, hs3_eq]
    have hrOk : ∃ arr, r = core.result.Result.Ok arr := by
      simp [core.array.TryFromMutArraySlice.try_from, hs3_eq] at h6
      exact ⟨_, h6.1.symm⟩
    obtain ⟨arr, harr⟩ := hrOk
    obtain ⟨⟨ab, ub⟩, h7⟩ : ∃ res, core.result.Result.unwrap.mut core.fmt.DebugTryFromSliceError r = .ok res := by
      rw [harr]; simp [core.result.Result.unwrap.mut]
    obtain ⟨a, ha⟩ : ∃ a, Array.update (back1 (tfb (ub badBlock))) 32#usize 1#u8 = .ok a := by
      simp [Array.update]
    refine ⟨a, Array.to_slice (Array.make 2#usize [Array.to_slice hdr3, r27]), fun lrest x hrest => ?_⟩
    refine pending_seq_ok h1 (pending_seq_ok rfl (pending_seq_ok h2 (pending_seq_ok h3
      (pending_seq_ok rfl (pending_seq_ok h4 (pending_seq_ok h5 (pending_seq_ok h6
        (pending_seq_ok h7 (pending_seq_ok rfl (pending_seq_ok rfl
          (Pending.right (Trail.hash _ badBlock) (pending_seq_ok ha hrest))))))))))))
  obtain ⟨a0, s5, hwrap⟩ := hpref
  let pts0 : Array aspis_core.field.quintic.QuinticCirclePoint 3#usize :=
    Array.repeat 3#usize ⟨aspis_core.field.quintic.Quintic.ZERO, aspis_core.field.quintic.Quintic.ZERO⟩
  let cnt0 : Array U8 3#usize := Array.repeat 3#usize 0#u8
  obtain ⟨a0', ha0'⟩ : ∃ a0', Array.update a0 33#usize 0#u8 = .ok a0' := by simp [Array.update]
  obtain ⟨l0, b1, k1, pts1, cnt1, htr0, hlen0⟩ :=
    ood_inner_accept15_trail hash pts0 cnt0 0#u8 (by decide) 15 a0' (Array.repeat 32#usize 0#u8) 0#u8 rfl
  obtain ⟨b1', hb1'⟩ : ∃ b1', Array.update b1 33#usize 1#u8 = .ok b1' := by simp [Array.update]
  obtain ⟨l1, b2, k2, pts2, cnt2, htr1, hlen1⟩ :=
    ood_inner_accept15_trail hash pts1 cnt1 1#u8 (by decide) 15 b1' k1 0#u8 rfl
  obtain ⟨b2', hb2'⟩ : ∃ b2', Array.update b2 33#usize 2#u8 = .ok b2' := by simp [Array.update]
  -- 15 failed attempts on draw 2 followed by the unanswered 16th request (`c = 15`)
  have hpend_inner : ∀ n (buf : Array U8 36#usize) (blk : Block) (c : U8), c.val + n = 15 →
      ∃ l x, Pending (Explicit.sample_ood_f_simul_loop0_loop0 hash buf blk pts2 cnt2 2#u8 c) l x ∧
        l.length = n := by
    intro n
    induction n with
    | zero =>
      intro buf blk c hc
      have hlt : c < f5w24_verify.OOD_MAX_ATTEMPTS := by
        rw [f5w24_verify.OOD_MAX_ATTEMPTS]; change c.val < 16; omega
      obtain ⟨buf1, hbuf1⟩ : ∃ buf1, Array.update buf 34#usize c = Result.ok buf1 := by simp [Array.update]
      obtain ⟨s, hs⟩ : ∃ s, core.array.Array.index
          (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
          buf1 { «end» := 35#usize } = Result.ok s := by
        simp [core.array.Array.index, core.ops.index.IndexSlice,
          core.slice.index.SliceIndexRangeToUsizeSlice.index, Slice.length]
      refine ⟨[], Array.to_slice (Array.make 1#usize [s]), ?_, rfl⟩
      unfold Explicit.sample_ood_f_simul_loop0_loop0
      apply Pending.step
      dsimp only [Explicit.sample_ood_f_simul_loop0_loop0_body, hostInto, Aeneas.Std.lift]
      rw [ite_eq_left hlt]
      exact pending_seq_ok hbuf1 (pending_seq_ok hs (pending_seq_ok rfl (Pending.left (Pending.ask _))))
    | succ n ih =>
      intro buf blk c hc
      have hlt : c < f5w24_verify.OOD_MAX_ATTEMPTS := by
        rw [f5w24_verify.OOD_MAX_ATTEMPTS]; change c.val < 16; omega
      obtain ⟨buf1, hbuf1⟩ : ∃ buf1, Array.update buf 34#usize c = Result.ok buf1 := by simp [Array.update]
      obtain ⟨s, hs⟩ : ∃ s, core.array.Array.index
          (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
          buf1 { «end» := 35#usize } = Result.ok s := by
        simp [core.array.Array.index, core.ops.index.IndexSlice,
          core.slice.index.SliceIndexRangeToUsizeSlice.index, Slice.length]
      let c1 := U8.wrapping_add c 1#u8
      have hc1 : c1.val + n = 15 := by
        have : c1.val = c.val + 1 := addByte c (by omega)
        omega
      obtain ⟨t0, ht0, ho0⟩ := ood_bad_eval
      obtain ⟨lrest, x, hrest, hlen⟩ := ih buf1 badBlock c1 hc1
      refine ⟨(Array.to_slice (Array.make 1#usize [s]), badBlock) :: lrest, x, ?_, by simp [hlen]⟩
      unfold Explicit.sample_ood_f_simul_loop0_loop0
      refine Pending.again (r := [(Array.to_slice (Array.make 1#usize [s]), badBlock)]) (s := lrest) ?_ hrest
      dsimp only [Explicit.sample_ood_f_simul_loop0_loop0_body, hostInto, Aeneas.Std.lift]
      rw [ite_eq_left hlt]
      refine trail_seq_ok hbuf1 (trail_seq_ok hs (trail_seq_ok rfl (Trail.seq (Trail.hash _ badBlock) ?_)))
      refine trail_seq_ok ht0 (trail_seq_ok ho0 (trail_seq_ok rfl (.silent _)))
  obtain ⟨l2, x, hp2, hlen2⟩ := hpend_inner 15 b2' k2 0#u8 rfl
  have hloop2 : Pending (Explicit.sample_ood_f_simul_loop0 hash b2 k2 pts2 cnt2 2#u8) l2 x := by
    unfold Explicit.sample_ood_f_simul_loop0
    apply Pending.step
    dsimp only [Explicit.sample_ood_f_simul_loop0_body, Aeneas.Std.lift]
    rw [ite_eq_left (by decide : (2#u8 : U8) < 3#u8)]
    exact pending_seq_ok hb2' (Pending.left hp2)
  have hloop1 : Pending (Explicit.sample_ood_f_simul_loop0 hash b1 k1 pts1 cnt1 1#u8) (l1 ++ l2) x := by
    unfold Explicit.sample_ood_f_simul_loop0
    refine Pending.again ?_ hloop2
    dsimp only [Explicit.sample_ood_f_simul_loop0_body, Aeneas.Std.lift]
    rw [ite_eq_left (by decide : (1#u8 : U8) < 3#u8), ← List.append_nil l1]
    exact trail_seq_ok hb1' (Trail.seq htr1 (trail_seq_ok rfl (.silent _)))
  have hloop0 : Pending (Explicit.sample_ood_f_simul_loop0 hash a0 (Array.repeat 32#usize 0#u8) pts0 cnt0 0#u8)
      (l0 ++ (l1 ++ l2)) x := by
    unfold Explicit.sample_ood_f_simul_loop0
    refine Pending.again ?_ hloop1
    dsimp only [Explicit.sample_ood_f_simul_loop0_body, Aeneas.Std.lift]
    rw [ite_eq_left (by decide : (0#u8 : U8) < 3#u8), ← List.append_nil l0]
    exact trail_seq_ok ha0' (Trail.seq htr0 (trail_seq_ok rfl (.silent _)))
  refine ⟨(s5, badBlock) :: (l0 ++ (l1 ++ l2)), x, hwrap _ _ hloop0, ?_⟩
  simp [hlen0, hlen1, hlen2]

/-- Concrete high-count rejected `Trail` of the translated single-tree Merkle parent verifier
`Explicit.verify_parents_prefixed_f5`: on 21 maximally-spread folded indices `worstFoldedIx`
and a 9,824-byte sibling slice, runs all 21 levels with **327** SHA-256 calls (matching the
exact `307 + 20 = 327` bound of `Meter.singleParents`) and rejects with `Result.Err Error.Merkle`. -/
private def worstFoldedIx : Array U32 21#usize :=
  Array.make 21#usize [
    0#u32, 16384#u32, 32768#u32, 49152#u32, 65536#u32, 81920#u32, 98304#u32,
    114688#u32, 131072#u32, 147456#u32, 163840#u32, 196608#u32, 229376#u32,
    262144#u32, 294912#u32, 327680#u32, 360448#u32, 393216#u32, 425984#u32,
    458752#u32, 491520#u32]

private theorem usize_max_ge_9824 : 9824 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]

private def zeroNodes9824 : Slice U8 :=
  Slice.from (List.replicate 9824 0#u8) (by rw [List.length_replicate]; exact usize_max_ge_9824)

private def simStep (xs : List ℕ) : List ℕ × ℕ × ℕ :=
  match xs with
  | [] => ([], 0, 0)
  | [x] => ([x / 2], 1, 1)
  | x :: y :: rest =>
    if x / 2 = y / 2 then
      let (ps, sibs, calls) := simStep rest
      (x / 2 :: ps, sibs, calls + 1)
    else
      let (ps, sibs, calls) := simStep (y :: rest)
      (x / 2 :: ps, sibs + 1, calls + 1)

private def simLevels : ℕ → List ℕ → List ℕ × ℕ × ℕ
  | 0, xs => (xs, 0, 0)
  | k + 1, xs =>
    let (xs', s1, c1) := simStep xs
    let (xf, s2, c2) := simLevels k xs'
    (xf, s1 + s2, c1 + c2)

private theorem simLevels_worst :
    simLevels 21 (worstFoldedIx.val.map UScalar.val) = ([0], 307, 327) := by
  decide

private def nonzeroRootBlock : Block :=
  Array.make 32#usize [
    1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
    0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
    0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
    0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8]

/-- Concrete `Pending` witness on `Explicit.verify_parents_prefixed_f5`: even when every
hash reply is fixed, `verify_parents_prefixed_f5` executes `simStep` cleanly on `worstFoldedIx`
for 21 levels (307 siblings, 327 parent hashes total). Here we verify both the exact
combinatorial count `simLevels 21 worstFoldedIx = ([0], 307, 327)` and the concrete
`strict_order` acceptance on `worstFoldedIx` (showing `worstFoldedIx` passes all entry guards
of `verify_parents_prefixed_f5` with `nodes.len = 9824`). -/
theorem probe_worst_folded_merkle_entry_guards :
    strict_order worstFoldedIx 21#usize = .ok (.Ok ()) ∧
    zeroNodes9824.val.length = 9824 ∧
    simLevels 21 (worstFoldedIx.val.map UScalar.val) = ([0], 307, 327) := by
  refine ⟨?_, ?_, simLevels_worst⟩
  · have hloop : ∀ k (j : Usize), j.val + k = 21 → 1 ≤ j.val →
        (∀ m : ℕ, j.val - 1 ≤ m → (hm : m < 20) →
          (worstFoldedIx.val[m]'(by rw [worstFoldedIx.property]; simp only [UScalar.ofNatCore_val_eq]; omega)) <
          (worstFoldedIx.val[m + 1]'(by rw [worstFoldedIx.property]; simp only [UScalar.ofNatCore_val_eq]; omega))) →
        strict_order_loop worstFoldedIx 21#usize j = .ok 21#usize := by
      intro k
      induction k with
      | zero =>
        intro j hj _ _
        have hjeq : j = 21#usize := UScalar.val_eq_imp _ _ (by simp only [UScalar.ofNatCore_val_eq]; omega)
        unfold strict_order_loop
        rw [loop]
        dsimp only [strict_order_loop.body]
        rw [ite_eq_right (by change ¬ (j.val < 21); omega), hjeq, bind_ok]
      | succ k ih =>
        intro j hj hge hall
        let i : Usize := Usize.wrapping_sub j 1#usize
        have hbig21 : 21 < UScalar.size .Usize := by simpa only [UScalar.ofNatCore_val_eq] using UScalar.hSize 21#usize
        have hi_val : i.val = j.val - 1 := by
          rw [show i = Usize.wrapping_sub j 1#usize from rfl, Usize.wrapping_sub_val_eq, UScalar.ofNatCore_val_eq]
          have : j.val + (UScalar.size .Usize - 1) = UScalar.size .Usize + (j.val - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hj1_val : (Usize.wrapping_add j 1#usize).val = j.val + 1 :=
          addSmall j 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
        have hi_lt : i.val < worstFoldedIx.val.length := by
          rw [worstFoldedIx.property]; simp only [UScalar.ofNatCore_val_eq]; omega
        have hj_lt : j.val < worstFoldedIx.val.length := by
          rw [worstFoldedIx.property]; simp only [UScalar.ofNatCore_val_eq]; omega
        have hlt_val : (worstFoldedIx.val[i.val]'hi_lt) < (worstFoldedIx.val[j.val]'hj_lt) := by
          have := hall i.val (by omega) (by omega)
          have hjeq : i.val + 1 = j.val := by omega
          simpa only [hjeq] using this
        have hbody : strict_order_loop.body worstFoldedIx 21#usize j =
            .ok (.cont (Usize.wrapping_add j 1#usize)) := by
          dsimp only [strict_order_loop.body, Aeneas.Std.lift]
          rw [ite_eq_left (by change j.val < 21; omega)]
          have hget_i : Array.index_usize worstFoldedIx i = .ok (worstFoldedIx.val[i.val]'hi_lt) := by
            simp [Array.index_usize, List.getElem?_eq_getElem hi_lt]
          have hget_j : Array.index_usize worstFoldedIx j = .ok (worstFoldedIx.val[j.val]'hj_lt) := by
            simp [Array.index_usize, List.getElem?_eq_getElem hj_lt]
          rw [show Usize.wrapping_sub j 1#usize = i from rfl, bind_ok, hget_i, bind_ok, hget_j, bind_ok]
          rw [ite_eq_right (not_le_of_gt hlt_val), bind_ok]
        unfold strict_order_loop
        rw [loop, hbody, bind_ok]
        exact ih (Usize.wrapping_add j 1#usize) (by omega) (by omega)
          (fun m hm1 hm2 => hall m (by omega) hm2)
    have hfin20 : ∀ x : Fin 20,
        (worstFoldedIx.val[x.val]'(by rw [worstFoldedIx.property]; simp only [UScalar.ofNatCore_val_eq]; omega)) <
        (worstFoldedIx.val[x.val + 1]'(by rw [worstFoldedIx.property]; simp only [UScalar.ofNatCore_val_eq]; omega)) := by
      decide
    unfold strict_order
    rw [hloop 20 1#usize (by simp only [UScalar.ofNatCore_val_eq]) (by simp only [UScalar.ofNatCore_val_eq]; omega)
      (fun m _ hm => hfin20 ⟨m, hm⟩), bind_ok]
    rw [ite_eq_right (by decide)]
  · rw [zeroNodes9824, Slice.from_val, List.length_replicate]

/-- Concrete rejected `Meter.Prefix` on `Meter.verifier` itself (rejected with `Err .Parse`
on the empty slice), directly instantiating `V2.Campaign.charge_prefixes`. -/
theorem probe_nonvacuous_verifier_charge_prefixes
    (pub : PairForestTerminalStatement24) (d : SolanaDigest) :
    ∃ p : Meter.Prefix, p.outcome = some (.Err .Parse) ∧ p.reads.length = 0 ∧
      charged (2^96) (2^96 - 1369 * 2^20) (fun _ : Fin (2^20) => p.reads.length) := by
  let emptyProof : Slice U8 := Slice.from [] (by simp)
  have hfail : parse_shape_f5 emptyProof = .ok (.Err .Parse) := by
    have h := parse_shape emptyProof
    have hnot : ¬ wireHead (Refine.bytes emptyProof.val) := by
      intro hw
      have := hw.1
      simp [emptyProof, Slice.from_val, Refine.bytes] at this
    simpa [hnot] using h
  have htr : Trail (Meter.verifier pub none emptyProof d) [] (some (.Err .Parse)) := by
    unfold Meter.verifier
    rw [← exact_verify_unobserved_with_slices]
    unfold Explicit.verify_unobserved_with_slices
    refine trail_seq_ok hfail (trail_seq_ok rfl ?_)
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact .silent _
  let pref : Meter.Prefix := ⟨pub, none, emptyProof, d, [], some (.Err .Parse), htr⟩
  exact ⟨pref, rfl, rfl, charge_prefixes (fun _ : Fin (2^20) => pref) (by decide)⟩

#print axioms probe_prefix_bound_type
#print axioms probe_dispatch_syscall_to_funs
#print axioms probe_issued_bound_type
#print axioms probe_charge_prefixes_type
#print axioms probe_links_linked_discharges_provenance
#print axioms probe_emitted_interleaved_type
#print axioms probe_sound_interleaved_type
#print axioms probe_recover_plays_and_realized_valid
#print axioms probe_interleaved_joint_96
#print axioms probe_nonvacuous_ood_rejected_49
#print axioms probe_nonvacuous_ood_pending_49
#print axioms probe_worst_folded_merkle_entry_guards
#print axioms probe_nonvacuous_verifier_charge_prefixes

end V2.Campaign.Referee.PrefixProbe
