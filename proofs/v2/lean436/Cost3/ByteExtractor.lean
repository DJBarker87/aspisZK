import Cost3.ByteReplay
import Cost3.Extractor

/-!
# Self-contained byte-oracle campaign extractor inside `CostM` (`Cost3/ByteExtractor.lean`)

Closes Scope Limit 3 of `REFEREE-XCOST2.md` completely: both trace lifting (`z ↦ idx`) and
transcript digest extraction (`roots`, `affineDigs`, `fold0Digs`, `fold1Digs`, `finalCoeff`)
execute inside `CostM` with zero unmetered external lifting (`glog`) or external digest extraction
(`wireSubmissionOfOnline`).

1. `extractFromByteIndexV3M` takes the shared `ByteTraceIndex` and one raw wire proof
   `(p, env, x, claims, stops)`: it calls `replayByteTranscriptM` functionally on `idx.fwd`,
   returns `none` if any format check or transcript lookup fails, and otherwise feeds the
   extracted `rc.roots` into `recoverLeavesV2M idx.merkle`, `decodeLeavesV3M` (scaled, pinned
   `546 / 194 / 194`-byte leaves), and `extractCoreM2`.
2. `extractByteCampaignV3M` calls `indexByteTraceM z` ONCE across all `k` submissions and proves
   `cost.total ≤ 5,912 * z.length + 99,014,419,355 * k`.
3. `v2_costed_full_byteOracle` bounds the probability of `v2FullByteCampaignFailure` — which runs
   `extractByteCampaignV3M` directly on `z = Exchange.byteRun u Q [] y` and the `k` raw wire
   proofs with no existential `glog` or `wireSubmissionOfOnline` — by
   `Q * (factor * readLimit) + J Q`.
-/

namespace V2.Cost3

open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.Geom V2.Sound.GeomDec
open V2.Cost V2.Cost.CostM V2.Cost2
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-! ### Part 1: Trace consistency and `probe` ↔ `z.lookup` bridge -/

private theorem trace_prefix_consistent {Q : ℕ} (u : Exchange.User) (w : Exchange.Words Q) :
    ∀ (n : ℕ) (hn : n ≤ Q) (k : Exchange.Bytes) (y : Digest),
      (k, y) ∈ Exchange.prefixLog u w n hn →
      (Exchange.prefixLog u w n hn).lookup k = some y := by
  intro n
  induction n with
  | zero => intro _ k y h; simp [Exchange.prefixLog, Exchange.byteRun] at h
  | succ n ih =>
    intro hn k y h
    rw [Exchange.prefix_step u w n hn] at h ⊢
    rcases List.mem_cons.mp h with heq | htail
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      simp [List.lookup]
    · by_cases hk : k = Exchange.keyAt u w ⟨n, hn⟩
      · subst hk
        have hprev := ih (Nat.le_of_succ_le hn) _ y htail
        simp [List.lookup, hprev]
      · simp [List.lookup, beq_false_of_ne hk, ih (Nat.le_of_succ_le hn) k y htail]

/-- On any trace `z` lifted by `v : Exchange.Lift`, every entry `(k, y)` recorded at index `i`
is returned by `z.lookup k = some y`. -/
theorem trace_lookup_of_entry {Q : ℕ} {u : Exchange.User} {e : Fin RO.orderF ≃ F}
    {z : Exchange.Trace} {glog : Log Exchange.Bytes (Raw (RO.v2 e))}
    (v : Exchange.Lift e u Q z glog) (i : Fin Q) {k : Exchange.Bytes} {y : Digest}
    (h : Exchange.entry z i = some (k, y)) :
    z.lookup k = some y := by
  have hmem : (k, y) ∈ z := by
    unfold Exchange.entry at h
    exact List.mem_of_mem_drop (List.mem_of_head? h)
  have h0 := Exchange.rebuildLog v Q le_rfl
  rw [Nat.sub_self, List.drop_zero] at h0
  have hmem' : (k, y) ∈ Exchange.prefixLog u v.offers Q le_rfl :=
    Eq.mp (congrArg ((k, y) ∈ ·) h0) hmem
  have hlk := trace_prefix_consistent u v.offers Q le_rfl k y hmem'
  exact Eq.mp (congrArg (fun l => l.lookup k = some y) h0.symm) hlk

private theorem producer_mem_and_output :
    ∀ (l : Exchange.Trace) (d : Digest) (j : ℕ) (x : Exchange.Bytes),
      Exchange.producer l d = some (j, x) →
      j < l.length ∧ (l.drop (l.length - (j + 1))).head? = some (x, d) := by
  intro l
  induction l with
  | nil => intro d j x h; simp [Exchange.producer] at h
  | cons hd rest ih =>
    rcases hd with ⟨x0, y0⟩
    intro d j x h
    unfold Exchange.producer at h
    cases hp : Exchange.producer rest d with
    | some pair =>
      rcases pair with ⟨pj, px⟩
      rw [hp] at h
      change some (pj, px) = some (j, x) at h
      rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
      obtain ⟨hj, hhead⟩ := ih d pj px hp
      refine ⟨by simp; omega, ?_⟩
      have hsub : (rest.length + 1) - (pj + 1) = (rest.length - (pj + 1)) + 1 := by omega
      simp only [List.length_cons, hsub, List.drop_succ_cons]
      exact hhead
    | none =>
      rw [hp] at h
      change (if y0 = d ∧ ¬(33 ≤ x0.length ∧ x0.length ≤ 35 ∧ x0[32]? = some 1)
        then some (rest.length, x0) else none) = some (j, x) at h
      split_ifs at h with hc
      have hpair := Option.some.inj h
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      refine ⟨by simp, ?_⟩
      simp [hc.1]

private theorem octets_digest_prefix (b : Exchange.Bytes) (h : 32 ≤ b.length) :
    Exchange.octets (Exchange.digest b 0) ++ b.drop 32 = b := by
  have hlen : (Exchange.octets (Exchange.digest b 0) ++ b.drop 32).length = b.length := by
    simp [Exchange.octets]; omega
  apply List.ext_getElem hlen
  intro k hk1 hk2
  by_cases hk32 : k < 32
  · have hget : (Exchange.octets (Exchange.digest b 0) ++ b.drop 32)[k]? = some b[k] := by
      rw [List.getElem?_append_left (by simp [Exchange.octets]; exact hk32)]
      rw [List.getElem?_eq_getElem (by simp [Exchange.octets]; exact hk32)]
      simp only [Exchange.octets, List.getElem_ofFn, Exchange.digest, Equiv.symm_apply_apply,
        Nat.zero_add, List.getElem?_eq_getElem hk2, Option.getD_some, UInt8.ofNat_toNat]
    rw [List.getElem?_eq_getElem hk1] at hget
    exact Option.some.inj hget
  · have hget : (Exchange.octets (Exchange.digest b 0) ++ b.drop 32)[k]? = some b[k] := by
      rw [List.getElem?_append_right (by simp [Exchange.octets]; omega)]
      have hsz : (Exchange.octets (Exchange.digest b 0)).length = 32 := by simp [Exchange.octets]
      rw [hsz, List.getElem?_drop, show 32 + (k - 32) = k by omega, List.getElem?_eq_getElem hk2]
    rw [List.getElem?_eq_getElem hk1] at hget
    exact Option.some.inj hget

private theorem locate_nonscan_producer (l : Exchange.Trace) (d : Digest) (j r n_out : ℕ)
    (hr : r = 30 ∨ r = 32 ∨ r = 33) (n : ℕ) (fuel : ℕ)
    (h : Exchange.locate l d n fuel = some (j, r, n_out)) :
    n = 0 ∧ n_out = 0 ∧ ∃ x, Exchange.producer l d = some (j, x) := by
  have hzero : ∀ (f' : ℕ) (d' : Digest) (m a b c : ℕ),
      Exchange.locate l d' m f' = some (a, b, c) → (b ≠ 34 → m = 0 ∧ c = 0) := by
    intro f'
    induction f' with
    | zero => intro _ _ _ _ _ h'; simp [Exchange.locate] at h'
    | succ f' ihf =>
      intro d' m a b c h' hb34
      unfold Exchange.locate at h'
      cases hp' : Exchange.producer l d' with
      | none => simp [hp'] at h'
      | some px' =>
        rcases px' with ⟨i', x'⟩
        simp only [hp', Option.bind_eq_bind, Option.bind_some] at h'
        split_ifs at h' with h2 hbad hr3 hr6
        · have ⟨hm1, _⟩ := ihf _ (m + 1) a b c h' hb34
          omega
        · simp only [Option.bind_eq_some_iff] at h'
          obtain ⟨_, _, hpair⟩ := h'
          rcases Prod.mk.inj (Option.some.inj hpair) with ⟨_, hbc⟩
          rcases Prod.mk.inj hbc with ⟨hrb, hmc⟩
          subst hrb; subst hmc
          have : ¬(m ≠ 0 ∧ Exchange.row x' ≠ 34) := fun hne => hbad (Or.inr hne)
          have hm0 : m = 0 := by by_contra hne; exact this ⟨hne, hb34⟩
          exact ⟨hm0, hm0⟩
        · simp only [Option.bind_eq_some_iff] at h'
          obtain ⟨_, _, hpair⟩ := h'
          rcases Prod.mk.inj (Option.some.inj hpair) with ⟨_, hbc⟩
          rcases Prod.mk.inj hbc with ⟨hrb, hmc⟩
          subst hrb; subst hmc
          have : ¬(m ≠ 0 ∧ Exchange.row x' ≠ 34) := fun hne => hbad (Or.inr hne)
          have hm0 : m = 0 := by by_contra hne; exact this ⟨hne, hb34⟩
          exact ⟨hm0, hm0⟩
        · rcases Prod.mk.inj (Option.some.inj h') with ⟨_, hbc⟩
          rcases Prod.mk.inj hbc with ⟨hrb, hmc⟩
          subst hrb; subst hmc
          have : ¬(m ≠ 0 ∧ Exchange.row x' ≠ 34) := fun hne => hbad (Or.inr hne)
          have hm0 : m = 0 := by by_contra hne; exact this ⟨hne, hb34⟩
          exact ⟨hm0, hm0⟩
  have hr34 : r ≠ 34 := by omega
  obtain ⟨hn0, hno0⟩ := hzero fuel d n j r n_out h hr34
  subst hn0; subst hno0
  cases fuel with
  | zero => simp [Exchange.locate] at h
  | succ fuel =>
    unfold Exchange.locate at h
    cases hp : Exchange.producer l d with
    | none => simp [hp] at h
    | some px =>
      rcases px with ⟨i, x⟩
      simp only [hp, Option.bind_eq_bind, Option.bind_some] at h
      split_ifs at h with h2 hbad hr3 hr6
      · exfalso
        have ⟨h1, _⟩ := hzero fuel (Exchange.digest x 0) 1 j r 0 h hr34
        omega
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨_, _, hpair⟩ := h
        rcases Prod.mk.inj (Option.some.inj hpair) with ⟨_, hbc⟩
        rcases Prod.mk.inj hbc with ⟨hrx, _⟩
        omega
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨_, _, hpair⟩ := h
        rcases Prod.mk.inj (Option.some.inj hpair) with ⟨_, hbc⟩
        rcases Prod.mk.inj hbc with ⟨hrx, _⟩
        omega
      · rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, hbc⟩
        rcases Prod.mk.inj hbc with ⟨rfl, _⟩
        exact ⟨rfl, rfl, x, rfl⟩

private theorem probe_eq_lookup_group {Q : ℕ} {u : Exchange.User} {e : Fin RO.orderF ≃ F}
    {z : Exchange.Trace} {glog : Log Exchange.Bytes (Raw (RO.v2 e))}
    (v : Exchange.Lift e u Q z glog) (pos : Fin Q)
    (t : Test) (k : Fin (RO.v2 e t).count) (w0 : Fin (Exchange.width t))
    (y : Digest) (suffix : Exchange.Bytes)
    (hprobe : Exchange.Strict.Run.probe e z pos t k w0 = some y)
    (hrow : ∀ r s n, Exchange.slot e r s n = some ⟨t, k, w0⟩ →
      (r = 30 ∨ r = 32 ∨ r = 33) ∧ s = suffix) :
    z.lookup (Exchange.octets (Exchange.Strict.output z pos) ++ suffix) = some y := by
  unfold Exchange.Strict.Run.probe at hprobe
  split at hprobe
  · rename_i hex
    obtain ⟨idx, hent, _, hass⟩ := (Exchange.squeezeLaw v).mp hprobe
    have hroute : Exchange.route e z idx = some (pos, ⟨t, k, w0⟩) := by
      unfold Exchange.assignment at hass
      split_ifs at hass
      exact hass
    unfold Exchange.route at hroute
    rw [hent] at hroute
    simp only [Option.bind_eq_bind, Option.bind_some] at hroute
    cases hloc : Exchange.locate (Exchange.beforeRead z idx) (Exchange.digest hex.choose 0) 0 8 with
    | none => simp [hloc] at hroute
    | some jrn =>
      rcases jrn with ⟨j, r, n⟩
      simp only [hloc, Option.bind_some] at hroute
      cases hsl : Exchange.slot e r (hex.choose.drop 32) n with
      | none => simp [hsl] at hroute
      | some sl =>
        simp only [hsl, Option.bind_some] at hroute
        split_ifs at hroute with hj
        have hpair := Option.some.inj hroute
        have hj_eq : j = pos.val := congrArg (fun q => q.1.val) hpair
        have hsl_eq : sl = ⟨t, k, w0⟩ := congrArg Prod.snd hpair
        subst hj_eq; subst hsl_eq
        obtain ⟨hr_cases, hsuf⟩ := hrow r (hex.choose.drop 32) n hsl
        obtain ⟨_, _, x_pos, hprod⟩ := locate_nonscan_producer _ _ pos.val r n hr_cases 0 8 hloc
        obtain ⟨_, hhead⟩ := producer_mem_and_output _ _ pos.val x_pos hprod
        have hblen : (Exchange.beforeRead z idx).length = idx.val := by
          unfold Exchange.beforeRead
          rw [Exchange.rebuildLog v idx.val idx.isLt.le]
          have hpl : ∀ (m : ℕ) (hm : m ≤ Q), (Exchange.prefixLog u v.offers m hm).length = m := by
            intro m; induction m with
            | zero => intro _; rfl
            | succ m ihm => intro hm; rw [Exchange.prefix_step, List.length_cons, ihm (Nat.le_of_succ_le hm)]
          exact hpl idx.val idx.isLt.le
        have hent_pos : Exchange.entry z pos = some (x_pos, Exchange.digest hex.choose 0) := by
          unfold Exchange.entry
          unfold Exchange.beforeRead at hhead hblen
          rw [hblen, List.drop_drop] at hhead
          have hadd : Q - idx.val + (idx.val - (pos.val + 1)) = Q - (pos.val + 1) := by omega
          rwa [hadd] at hhead
        have hout_pos : Exchange.Strict.output z pos = Exchange.digest hex.choose 0 := by
          unfold Exchange.Strict.output; rw [hent_pos]; rfl
        have h32 : 32 ≤ hex.choose.length := by
          have hne : hex.choose.drop 32 ≠ [] := by
            intro hempty
            rw [hempty] at hsl
            simp [Exchange.slot, Exchange.position] at hsl
          by_contra hlt
          exact hne (List.drop_eq_nil_of_le (by omega))
        have hkey_eq : Exchange.octets (Exchange.Strict.output z pos) ++ suffix = hex.choose := by
          rw [hout_pos, ← hsuf]
          exact octets_digest_prefix hex.choose h32
        rw [hkey_eq]
        exact trace_lookup_of_entry v idx hent
  · contradiction

private theorem stageOf_eq_affine (r : ℕ) (h : (Exchange.stageOf r).1 = .affineBatch) : r = 30 := by
  unfold Exchange.stageOf at h
  split_ifs at h
  split at h <;> first | rfl | contradiction

private theorem stageOf_eq_fold0 (r : ℕ) (h : (Exchange.stageOf r).1 = .fold₀) : r = 32 := by
  unfold Exchange.stageOf at h
  split_ifs at h
  split at h <;> first | rfl | contradiction

private theorem stageOf_eq_fold1 (r : ℕ) (h : (Exchange.stageOf r).1 = .fold₁) : r = 33 := by
  unfold Exchange.stageOf at h
  split_ifs at h
  split at h <;> first | rfl | contradiction

private theorem slot_affineBatch_eq (e : Fin RO.orderF ≃ F) (r : ℕ) (s : Exchange.Bytes) (n : ℕ)
    (k : Fin 58) (h : Exchange.slot e r s n = some ⟨.affineBatch, k, (0 : Fin 1)⟩) :
    (r = 30 ∨ r = 32 ∨ r = 33) ∧
    s = [1, (k.val / 2 + 1).toUInt8, (k.val % 2).toUInt8] := by
  unfold Exchange.slot at h
  cases hpos : Exchange.position r s n with
  | none => simp [hpos] at h
  | some ij =>
    rcases ij with ⟨i, j⟩
    simp only [hpos, Option.bind_eq_bind, Option.bind_some] at h
    split_ifs at h with hlt
    have heq := Option.some.inj h
    have hr30 : r = 30 := stageOf_eq_affine r (congrArg Sigma.fst heq)
    subst hr30
    have hk_eq : i = k.val := by
      have := congrArg (fun x : Exchange.Slot e => x.2.1.val) heq
      simpa using this
    unfold Exchange.position at hpos
    split at hpos
    · simp at hpos
    · simp at hpos
    · rename_i b1 b2
      simp only [show (30 : ℕ) ≠ 27 by decide, ↓reduceIte] at hpos
      split_ifs at hpos with hc
      have hp := Option.some.inj hpos
      have hi : 2 * (b1.toNat - 1) + b2.toNat = k.val := by
        rw [← hk_eq]; exact (Prod.mk.inj hp).1
      have hb1_lt : b1.toNat < 256 := b1.toNat_lt
      have hb2_lt : b2.toNat < 2 := hc.2.2
      have hb1_ge : 1 ≤ b1.toNat := hc.2.1
      have hb1_eq : b1 = (k.val / 2 + 1).toUInt8 := by
        apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        simp [UInt8.toNat_ofNat']; omega
      have hb2_eq : b2 = (k.val % 2).toUInt8 := by
        apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        simp [UInt8.toNat_ofNat']; omega
      exact ⟨Or.inl rfl, by rw [hb1_eq, hb2_eq]⟩
    · simp at hpos

private theorem slot_fold0_eq (e : Fin RO.orderF ≃ F) (r : ℕ) (s : Exchange.Bytes) (n : ℕ)
    (k : Fin 2) (h : Exchange.slot e r s n = some ⟨.fold₀, k, (0 : Fin 1)⟩) :
    (r = 30 ∨ r = 32 ∨ r = 33) ∧ s = [1, k.val.toUInt8] := by
  unfold Exchange.slot at h
  cases hpos : Exchange.position r s n with
  | none => simp [hpos] at h
  | some ij =>
    rcases ij with ⟨i, j⟩
    simp only [hpos, Option.bind_eq_bind, Option.bind_some] at h
    split_ifs at h with hlt
    have heq := Option.some.inj h
    have hr32 : r = 32 := stageOf_eq_fold0 r (congrArg Sigma.fst heq)
    subst hr32
    have hk_eq : i = k.val := by
      have := congrArg (fun x : Exchange.Slot e => x.2.1.val) heq
      simpa using this
    unfold Exchange.position at hpos
    split at hpos
    · simp at hpos
    · rename_i b1
      split_ifs at hpos
      have hp := Option.some.inj hpos
      have hi : b1.toNat = k.val := by rw [← hk_eq]; exact (Prod.mk.inj hp).1
      have hb1_eq : b1 = k.val.toUInt8 := by
        apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        simp [UInt8.toNat_ofNat', hi]; omega
      exact ⟨Or.inr (Or.inl rfl), by rw [hb1_eq]⟩
    · simp at hpos
    · simp at hpos

private theorem slot_fold1_eq (e : Fin RO.orderF ≃ F) (r : ℕ) (s : Exchange.Bytes) (n : ℕ)
    (k : Fin 2) (h : Exchange.slot e r s n = some ⟨.fold₁, k, (0 : Fin 1)⟩) :
    (r = 30 ∨ r = 32 ∨ r = 33) ∧ s = [1, k.val.toUInt8] := by
  unfold Exchange.slot at h
  cases hpos : Exchange.position r s n with
  | none => simp [hpos] at h
  | some ij =>
    rcases ij with ⟨i, j⟩
    simp only [hpos, Option.bind_eq_bind, Option.bind_some] at h
    split_ifs at h with hlt
    have heq := Option.some.inj h
    have hr33 : r = 33 := stageOf_eq_fold1 r (congrArg Sigma.fst heq)
    subst hr33
    have hk_eq : i = k.val := by
      have := congrArg (fun x : Exchange.Slot e => x.2.1.val) heq
      simpa using this
    unfold Exchange.position at hpos
    split at hpos
    · simp at hpos
    · rename_i b1
      split_ifs at hpos
      have hp := Option.some.inj hpos
      have hi : b1.toNat = k.val := by rw [← hk_eq]; exact (Prod.mk.inj hp).1
      have hb1_eq : b1 = k.val.toUInt8 := by
        apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        simp [UInt8.toNat_ofNat', hi]; omega
      exact ⟨Or.inr (Or.inr rfl), by rw [hb1_eq]⟩
    · simp at hpos
    · simp at hpos

/-! ### Part 2: Main correspondence theorem for `replayByteTranscriptM` -/

private theorem octets_length (d : Digest) : (Exchange.octets d).length = 32 := by
  unfold Exchange.octets
  exact List.length_ofFn

private theorem branch_length (l r : Digest) : (Exchange.branch l r).length = 66 := by
  unfold Exchange.branch
  rw [List.length_append, List.length_append, octets_length, octets_length]
  rfl

private theorem digest_append_slice (pre x : Exchange.Bytes) (off size : ℕ)
    (hsize : 32 ≤ size) :
    Exchange.digest (pre ++ Exchange.Strict.Sequential.slice x off size) pre.length =
      Exchange.digest x off := by
  unfold Exchange.digest
  apply congrArg (finFunctionFinEquiv (m := 256) (n := 32))
  funext j
  apply Fin.ext
  have h1 : (pre ++ Exchange.Strict.Sequential.slice x off size)[pre.length + j.val]? =
      (Exchange.Strict.Sequential.slice x off size)[j.val]? := by
    rw [List.getElem?_append_right (by omega), show pre.length + j.val - pre.length = j.val by omega]
  have h2 : (Exchange.Strict.Sequential.slice x off size)[j.val]? = x[off + j.val]? := by
    unfold Exchange.Strict.Sequential.slice
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
  exact congrArg (fun o => (o.getD 0).toNat) (h1.trans h2)

private theorem header_length : Exchange.header.length = 70 := by decide

private def keyRoot {P : Type} : Key P → Digest
  | .ask _ _ _ _ r => r
  | _ => 0

private theorem parse_header_root (pub x k : Exchange.Bytes)
    (hpub : pub.length = 2037) (hx : 48 ≤ x.length)
    (hk : k = Exchange.header ++ pub ++ Exchange.Strict.Sequential.slice x 16 32)
    (prev root : Digest)
    (hparse : Exchange.parse k = Key.ask .copy 0 k prev root) :
    Exchange.digest x 16 = root := by
  have hsl : (Exchange.Strict.Sequential.slice x 16 32).length = 32 := by
    unfold Exchange.Strict.Sequential.slice; rw [List.length_take, List.length_drop]; omega
  have hlen_key : k.length = Exchange.header.length + 2037 + 32 := by
    rw [hk, List.length_append, List.length_append, hpub, hsl]
  have htake_key : k.take Exchange.header.length = Exchange.header := by
    rw [hk, List.append_assoc, List.take_left]
  have hnot_br : k ≠ Exchange.branch (Exchange.digest k 2) (Exchange.digest k 34) := by
    intro hbr
    have h1 := congrArg List.length hbr
    rw [branch_length] at h1; omega
  have hnot_lf : ¬ Exchange.leaf k := by
    intro hlf; rcases hlf with ⟨hl, _⟩ | ⟨hl, _⟩ <;> omega
  unfold Exchange.parse at hparse
  rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_br),
    ite_eq_right_of_eq_false _ _ (eq_false hnot_lf),
    ite_eq_left_of_eq_true _ _ (eq_true ⟨hlen_key, htake_key⟩)] at hparse
  have hroot : Exchange.digest k (Exchange.header.length + 2037) = root := by
    have h := congrArg keyRoot hparse
    simpa [keyRoot] using h
  rw [← hroot, hk]
  have hprelen : (Exchange.header ++ pub).length = Exchange.header.length + 2037 := by
    rw [List.length_append, hpub]
  rw [← hprelen]
  exact (digest_append_slice (Exchange.header ++ pub) x 16 32 (by decide)).symm

private theorem frameBytes_row4 (x claims f : Exchange.Bytes)
    (hf : Exchange.Strict.Sequential.frameBytes x claims 4 = some f) :
    f = [0, (160 + 4 : ℕ).toUInt8] ++ ([1] ++ Exchange.le32 32) ++
      Exchange.Strict.Sequential.slice x 73 32 := by
  unfold Exchange.Strict.Sequential.frameBytes at hf
  have hs4 : Exchange.shape 4 = some ([1], 32) := rfl
  simp only [hs4, Option.bind_eq_bind, Option.bind_some] at hf
  split_ifs at hf with h1 h2
  · exact (Option.some.inj hf).symm
  · exact (Option.some.inj hf).symm

private theorem frameBytes_row33 (x claims f : Exchange.Bytes)
    (hf : Exchange.Strict.Sequential.frameBytes x claims 33 = some f) :
    f = [0, (160 + 33 : ℕ).toUInt8] ++ ([] ++ Exchange.le32 272) ++
      Exchange.Strict.Sequential.slice x 10120 272 := by
  unfold Exchange.Strict.Sequential.frameBytes at hf
  have hs33 : Exchange.shape 33 = some ([], 272) := rfl
  simp only [hs33, Option.bind_eq_bind, Option.bind_some] at hf
  split_ifs at hf with h1 h2
  · exact (Option.some.inj hf).symm
  · exact (Option.some.inj hf).symm

private theorem parse_row4_root (d : Digest) (x : Exchange.Bytes)
    (hx : 105 ≤ x.length) (prev root : Digest)
    (hparse : Exchange.parse (Exchange.octets d ++
        ([0, (160 + 4 : ℕ).toUInt8] ++ ([1] ++ Exchange.le32 32) ++
          Exchange.Strict.Sequential.slice x 73 32)) =
      Key.ask .theta 0 (Exchange.octets d ++
        ([0, (160 + 4 : ℕ).toUInt8] ++ ([1] ++ Exchange.le32 32) ++
          Exchange.Strict.Sequential.slice x 73 32)) prev root) :
    Exchange.digest x 73 = root := by
  set f4 := [0, (160 + 4 : ℕ).toUInt8] ++ ([1] ++ Exchange.le32 32) ++
    Exchange.Strict.Sequential.slice x 73 32 with hf4_def
  set k := Exchange.octets d ++ f4 with hk_def
  have hsl : (Exchange.Strict.Sequential.slice x 73 32).length = 32 := by
    unfold Exchange.Strict.Sequential.slice; rw [List.length_take, List.length_drop]; omega
  have hle32 : (Exchange.le32 32).length = 4 := by decide
  have hlen : k.length = 71 := by
    rw [hk_def, List.length_append, octets_length, hf4_def, List.length_append, List.length_append,
      List.length_append, hle32, hsl]
    rfl
  have hrow4 : Exchange.row k = 4 := by
    unfold Exchange.row
    rw [hk_def, List.getElem?_append_right (by rw [octets_length]; omega), octets_length]
    rw [hf4_def]
    rfl
  have hfr4 : Exchange.framed k 4 := by
    refine ⟨[1], 32, rfl, by rw [hlen]; rfl, ?_⟩
    rw [hk_def, List.drop_left' (octets_length d), hf4_def]
    rfl
  have hnot_br : k ≠ Exchange.branch (Exchange.digest k 2) (Exchange.digest k 34) := by
    intro hbr; have h1 := congrArg List.length hbr; rw [branch_length] at h1; omega
  have hnot_lf : ¬ Exchange.leaf k := by
    intro hlf; rcases hlf with ⟨hl, _⟩ | ⟨hl, _⟩ <;> omega
  have hnot_hd : ¬(k.length = Exchange.header.length + 2037 + 32 ∧
      k.take Exchange.header.length = Exchange.header) := by
    intro ⟨hl, _⟩
    have hhd : Exchange.header.length = 70 := by decide
    omega
  have hnot_rs : ¬(k.length = 66 ∧ k.take 34 = Exchange.reseed) := by
    intro ⟨hl, _⟩; omega
  unfold Exchange.parse at hparse
  rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_br),
    ite_eq_right_of_eq_false _ _ (eq_false hnot_lf),
    ite_eq_right_of_eq_false _ _ (eq_false hnot_hd),
    ite_eq_right_of_eq_false _ _ (eq_false hnot_rs),
    ite_eq_left_of_eq_true _ _ (eq_true (by rw [hrow4]; exact hfr4))] at hparse
  rw [hrow4] at hparse
  have hroot : Exchange.digest k 39 = root := by
    have h := congrArg keyRoot hparse
    simpa [keyRoot] using h
  rw [← hroot, hk_def, hf4_def]
  rw [← List.append_assoc]
  have hprelen : (Exchange.octets d ++ ([0, (160 + 4 : ℕ).toUInt8] ++ ([1] ++ Exchange.le32 32))).length = 39 := by
    rw [List.length_append, octets_length, List.length_append, List.length_append, hle32]; rfl
  rw [← hprelen]
  exact (digest_append_slice _ x 73 32 (by decide)).symm

private theorem parse_row33_root (d : Digest) (x : Exchange.Bytes)
    (hx : 10392 ≤ x.length) (prev root : Digest)
    (hparse : Exchange.parse (Exchange.octets d ++
        ([0, (160 + 33 : ℕ).toUInt8] ++ ([] ++ Exchange.le32 272) ++
          Exchange.Strict.Sequential.slice x 10120 272)) =
      Key.ask .fold₁ 0 (Exchange.octets d ++
        ([0, (160 + 33 : ℕ).toUInt8] ++ ([] ++ Exchange.le32 272) ++
          Exchange.Strict.Sequential.slice x 10120 272)) prev root) :
    Exchange.digest x 10120 = root := by
  set f33 := [0, (160 + 33 : ℕ).toUInt8] ++ ([] ++ Exchange.le32 272) ++
    Exchange.Strict.Sequential.slice x 10120 272 with hf33_def
  set k := Exchange.octets d ++ f33 with hk_def
  have hsl : (Exchange.Strict.Sequential.slice x 10120 272).length = 272 := by
    unfold Exchange.Strict.Sequential.slice; rw [List.length_take, List.length_drop]; omega
  have hle32 : (Exchange.le32 272).length = 4 := by decide
  have hlen : k.length = 310 := by
    rw [hk_def, List.length_append, octets_length, hf33_def, List.length_append, List.length_append,
      List.length_append, hle32, hsl]
    rfl
  have hrow33 : Exchange.row k = 33 := by
    unfold Exchange.row
    rw [hk_def, List.getElem?_append_right (by rw [octets_length]; omega), octets_length]
    rw [hf33_def]
    rfl
  have hfr33 : Exchange.framed k 33 := by
    refine ⟨[], 272, rfl, by rw [hlen]; rfl, ?_⟩
    rw [hk_def, List.drop_left' (octets_length d), hf33_def]
    rfl
  have hnot_br : k ≠ Exchange.branch (Exchange.digest k 2) (Exchange.digest k 34) := by
    intro hbr; have h1 := congrArg List.length hbr; rw [branch_length] at h1; omega
  have hnot_lf : ¬ Exchange.leaf k := by
    intro hlf; rcases hlf with ⟨hl, _⟩ | ⟨hl, _⟩ <;> omega
  have hnot_hd : ¬(k.length = Exchange.header.length + 2037 + 32 ∧
      k.take Exchange.header.length = Exchange.header) := by
    intro ⟨hl, _⟩
    have hhd : Exchange.header.length = 70 := by decide
    omega
  have hnot_rs : ¬(k.length = 66 ∧ k.take 34 = Exchange.reseed) := by
    intro ⟨hl, _⟩; omega
  unfold Exchange.parse at hparse
  rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_br),
    ite_eq_right_of_eq_false _ _ (eq_false hnot_lf),
    ite_eq_right_of_eq_false _ _ (eq_false hnot_hd),
    ite_eq_right_of_eq_false _ _ (eq_false hnot_rs),
    ite_eq_left_of_eq_true _ _ (eq_true (by rw [hrow33]; exact hfr33))] at hparse
  rw [hrow33] at hparse
  have hroot : Exchange.digest k 38 = root := by
    have h := congrArg keyRoot hparse
    simpa [keyRoot] using h
  rw [← hroot, hk_def, hf33_def]
  rw [← List.append_assoc]
  have hprelen : (Exchange.octets d ++ ([0, (160 + 33 : ℕ).toUInt8] ++ ([] ++ Exchange.le32 272))).length = 38 := by
    rw [List.length_append, octets_length, List.length_append, List.length_append, hle32]; rfl
  rw [← hprelen]
  exact (digest_append_slice _ x 10120 272 (by decide)).symm

private theorem output_eq_of_lookup {Q : ℕ} {u : Exchange.User} {e : Fin RO.orderF ≃ F}
    {z : Exchange.Trace} {glog : Log Exchange.Bytes (Raw (RO.v2 e))}
    (v : Exchange.Lift e u Q z glog) (pos : Fin Q) (key : Exchange.Bytes) (val : Digest)
    (hin : Exchange.Strict.input z pos = key)
    (hlk : z.lookup key = some val) :
    Exchange.Strict.output z pos = val := by
  obtain ⟨y, hy, _⟩ := Exchange.records v pos
  have hkey : Exchange.keyAt u v.offers pos = key := by
    rw [← Exchange.Strict.requestAt v pos]; exact hin
  rw [hkey] at hy
  have hlk' := trace_lookup_of_entry v pos hy
  have heq : y = val := Option.some.inj (hlk'.symm.trans hlk)
  unfold Exchange.Strict.output
  rw [hy]; exact heq

private theorem rows_split4 : Exchange.Strict.Sequential.rows =
    [0, 1, 2, 3] ++ 4 :: (List.range' 5 23 ++ List.range' 30 6 ++ List.range' 49 7) := by decide
private theorem rows_split30 : Exchange.Strict.Sequential.rows =
    List.range 28 ++ 30 :: (List.range' 31 5 ++ List.range' 49 7) := by decide
private theorem rows_split32 : Exchange.Strict.Sequential.rows =
    (List.range 28 ++ [30, 31]) ++ 32 :: ([33, 34, 35] ++ List.range' 49 7) := by decide
private theorem rows_split33 : Exchange.Strict.Sequential.rows =
    (List.range 28 ++ [30, 31, 32]) ++ 33 :: ([34, 35] ++ List.range' 49 7) := by decide

private theorem replayRowsM_split_row {Q : ℕ} (z : Exchange.Trace) (b : Exchange.Strict.Script Q)
    (x claims : Exchange.Bytes) (stops : Exchange.Strict.Sequential.Stops)
    (init d_end : Digest) (initAcc acc : ReplayAcc) (hinit : initAcc.state = init)
    (hfold : Exchange.Strict.Sequential.rows.foldlM
      (Exchange.Strict.Sequential.step z b x claims stops) init = some d_end)
    (hrows_eq : (replayRowsM (indexByteTraceM z).val.fwd x claims stops
      Exchange.Strict.Sequential.rows initAcc).val = some acc)
    (pre post : List ℕ) (r : ℕ)
    (hsplit : Exchange.Strict.Sequential.rows = pre ++ r :: post) :
    ∃ d f v_r u_r acc1 acc2,
      pre.foldlM (Exchange.Strict.Sequential.step z b x claims stops) init = some d ∧
      Exchange.Strict.Sequential.frameBytes x claims r = some f ∧
      Exchange.Strict.input z (b (Exchange.stageOf r).1 (Exchange.stageOf r).2).pos =
        Exchange.octets d ++ f ∧
      z.lookup (Exchange.octets d ++ f) = some v_r ∧
      Exchange.Strict.Sequential.squeezeRow z stops r v_r = some u_r ∧
      (replayRowsM (indexByteTraceM z).val.fwd x claims stops pre initAcc).val = some acc1 ∧
      acc1.state = d ∧
      (replayRowM (indexByteTraceM z).val.fwd x claims stops acc1 r).val = some acc2 ∧
      (replayRowsM (indexByteTraceM z).val.fwd x claims stops post acc2).val = some acc ∧
      (r = 4 → acc2.secondAns = v_r) ∧
      (r = 33 → acc2.foldedAns = v_r) ∧
      (r = 30 → ∀ k : Fin 58,
        z.lookup (Exchange.octets v_r ++ [1, (k.val / 2 + 1).toUInt8, (k.val % 2).toUInt8]) =
          some (acc2.affineDigs k)) ∧
      (r = 32 → ∀ j : Fin 2,
        z.lookup (Exchange.octets v_r ++ [1, j.val.toUInt8]) = some (acc2.fold0Digs j)) ∧
      (r = 33 → ∀ j : Fin 2,
        z.lookup (Exchange.octets v_r ++ [1, j.val.toUInt8]) = some (acc2.fold1Digs j)) ∧
      (4 ∉ post → acc.secondAns = acc2.secondAns) ∧
      (33 ∉ post → acc.foldedAns = acc2.foldedAns) ∧
      (30 ∉ post → acc.affineDigs = acc2.affineDigs) ∧
      (32 ∉ post → acc.fold0Digs = acc2.fold0Digs) ∧
      (33 ∉ post → acc.fold1Digs = acc2.fold1Digs) := by
  have hfold' : (pre ++ r :: post).foldlM (Exchange.Strict.Sequential.step z b x claims stops) init = some d_end := by
    rwa [← hsplit]
  obtain ⟨d, u_r, hpre, hstep, hpost⟩ :=
    Exchange.Strict.Sequential.cutAt z b x claims stops pre post r init d_end hfold'
  have hpre' : pre.foldlM (Exchange.Strict.Sequential.step z b x claims stops) initAcc.state = some d := by
    rwa [hinit]
  obtain ⟨acc1, hacc1, hst1, _, _, _, _, _⟩ :=
    replayRowsM_of_foldlM z b x claims stops pre initAcc d hpre'
  have hstep1 : Exchange.Strict.Sequential.step z b x claims stops acc1.state r = some u_r := by
    rwa [hst1]
  obtain ⟨f, v_r, _, acc2, hf, hv_r, hrow2, hst2, h4, _, h33, _, h30, _, h32, _, h33f, _⟩ :=
    replayRowM_of_step z b x claims stops acc1 r u_r hstep1
  rw [hst1] at hv_r
  obtain ⟨f', v', hf', hin', hv', hsq'⟩ := Exchange.Strict.Sequential.absorbedBefore z b x claims stops hstep
  have hf_eq : f' = f := Option.some.inj (hf'.symm.trans hf)
  subst hf_eq
  have hv_eq : v' = v_r := Option.some.inj (hv'.symm.trans hv_r)
  subst hv_eq
  have hpost2 : post.foldlM (Exchange.Strict.Sequential.step z b x claims stops) acc2.state = some d_end := by
    rwa [hst2]
  obtain ⟨acc3, hacc3, _, hp4, hp33, hp30, hp32, hp33f⟩ :=
    replayRowsM_of_foldlM z b x claims stops post acc2 d_end hpost2
  have hacc_eq : acc3 = acc := by
    have h1 := hrows_eq
    rw [hsplit, replayRowsM_append, hacc1] at h1
    simp only [Option.bind_some, replayRowsM, bind_val, hrow2, hacc3] at h1
    exact Option.some.inj h1
  subst hacc_eq
  exact ⟨d, f', v', u_r, acc1, acc2, hpre, hf, hin', hv_r, hsq', hacc1, hst1, hrow2, hacc3,
    h4, h33, h30, h32, h33f, hp4, hp33, hp30, hp32, hp33f⟩

private theorem replayByteTranscriptM_of_parseProof {Q : ℕ}
    (z : Exchange.Trace) (b : Exchange.Strict.Script Q)
    (pub x claims : Exchange.Bytes) (stops : Exchange.Strict.Sequential.Stops)
    (d_end : Digest)
    (hd : Exchange.Strict.Sequential.parseProof z b x claims stops pub = some d_end) :
    ∃ (init d4 v4 d33 v33 v30 v32 : Digest) (f4 f33 : Exchange.Bytes) (acc : ReplayAcc),
      pub.length = 2037 ∧
      Exchange.Strict.Sequential.format x ∧
      Exchange.Strict.input z (b .copy 0).pos =
        Exchange.header ++ pub ++ Exchange.Strict.Sequential.slice x 16 32 ∧
      (Exchange.header ++ pub ++ Exchange.Strict.Sequential.slice x 16 32).length = 2139 ∧
      z.lookup (Exchange.header ++ pub ++ Exchange.Strict.Sequential.slice x 16 32) = some init ∧
      (replayByteTranscriptM (indexByteTraceM z).val.fwd pub x claims stops).val =
        some (finalizeExtractedM x (Exchange.digest x 16) init acc).val ∧
      f4 = [0, (160 + 4 : ℕ).toUInt8] ++ ([1] ++ Exchange.le32 32) ++
        Exchange.Strict.Sequential.slice x 73 32 ∧
      (Exchange.octets d4 ++ f4).length = 71 ∧
      Exchange.Strict.input z (b .theta 0).pos = Exchange.octets d4 ++ f4 ∧
      z.lookup (Exchange.octets d4 ++ f4) = some v4 ∧
      acc.secondAns = v4 ∧
      f33 = [0, (160 + 33 : ℕ).toUInt8] ++ ([] ++ Exchange.le32 272) ++
        Exchange.Strict.Sequential.slice x 10120 272 ∧
      (Exchange.octets d33 ++ f33).length = 310 ∧
      Exchange.Strict.input z (b .fold₁ 0).pos = Exchange.octets d33 ++ f33 ∧
      z.lookup (Exchange.octets d33 ++ f33) = some v33 ∧
      acc.foldedAns = v33 ∧
      (∀ j : Fin 2, z.lookup (Exchange.octets v33 ++ [1, j.val.toUInt8]) = some (acc.fold1Digs j)) ∧
      (∃ f30 d30, Exchange.Strict.input z (b .affineBatch 0).pos = Exchange.octets d30 ++ f30 ∧
        z.lookup (Exchange.octets d30 ++ f30) = some v30) ∧
      (∀ k : Fin 58, z.lookup (Exchange.octets v30 ++
        [1, (k.val / 2 + 1).toUInt8, (k.val % 2).toUInt8]) = some (acc.affineDigs k)) ∧
      (∃ f32 d32, Exchange.Strict.input z (b .fold₀ 0).pos = Exchange.octets d32 ++ f32 ∧
        z.lookup (Exchange.octets d32 ++ f32) = some v32) ∧
      (∀ j : Fin 2, z.lookup (Exchange.octets v32 ++ [1, j.val.toUInt8]) = some (acc.fold0Digs j)) := by
  unfold Exchange.Strict.Sequential.parseProof at hd
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hd
  obtain ⟨_, hguard_fmt, _, hguard_in0, init, hinit_lk, hfold⟩ := hd
  have hfmt : pub.length = 2037 ∧ Exchange.Strict.Sequential.format x := by
    simp only [guard] at hguard_fmt; split_ifs at hguard_fmt with hf; exact hf
  have hin0 : Exchange.Strict.input z (b .copy 0).pos =
      Exchange.header ++ pub ++ Exchange.Strict.Sequential.slice x 16 32 := by
    simp only [guard] at hguard_in0; split_ifs at hguard_in0 with hi; exact hi
  have hfmt_true : (checkFormatM pub x).val = true := (checkFormatM_val_eq_true pub x).mpr hfmt
  have hkey0_len : (Exchange.header ++ pub ++ Exchange.Strict.Sequential.slice x 16 32).length = 2139 := by
    have hsl : (Exchange.Strict.Sequential.slice x 16 32).length = 32 := by
      unfold Exchange.Strict.Sequential.slice; rw [List.length_take, List.length_drop, hfmt.2.1]; omega
    rw [List.length_append, List.length_append, header_length, hfmt.1, hsl]
  have hkey0_lk : (ByteTrie.lookupM (Exchange.header ++ pub ++ Exchange.Strict.Sequential.slice x 16 32)
      (indexByteTraceM z).val.fwd).val = some init := by
    rw [indexByteTraceM_fwd_eq_lookup z _ (by rw [hkey0_len]; unfold maxTranscriptQueryBytes; omega)]
    exact hinit_lk
  let initAcc : ReplayAcc := ⟨init, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0⟩
  obtain ⟨acc, hrows_eq, _, _, _, _, _, _⟩ :=
    replayRowsM_of_foldlM z b x claims stops Exchange.Strict.Sequential.rows initAcc d_end hfold
  have hreplay : (replayByteTranscriptM (indexByteTraceM z).val.fwd pub x claims stops).val =
      some (finalizeExtractedM x (Exchange.digest x 16) init acc).val := by
    unfold replayByteTranscriptM
    rw [bind_val, hfmt_true]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_val, digestM_val, tickRead,
      hkey0_lk]
    change (match (replayRowsM (indexByteTraceM z).val.fwd x claims stops
        Exchange.Strict.Sequential.rows initAcc).val with
      | none => CostM.pure none
      | some acc => do
        let res ← finalizeExtractedM x (Exchange.digest x 16) init acc
        CostM.pure (some res)).val = _
    rw [hrows_eq]
    simp only [bind_val, mk_pure_val]
  have hrow_fact := replayRowsM_split_row z b x claims stops init d_end initAcc acc rfl hfold hrows_eq
  obtain ⟨d4, f4, v4, _, _, acc4, _, hf4, hin4, hv4, _, _, _, _, _, h4_ans, _, _, _, _, hp4, _, _, _, _⟩ :=
    hrow_fact _ _ 4 rows_split4
  have hf4_eq := frameBytes_row4 x claims f4 hf4
  have hkey4_len : (Exchange.octets d4 ++ f4).length = 71 := by
    rw [hf4_eq]
    have hsl : (Exchange.Strict.Sequential.slice x 73 32).length = 32 := by
      unfold Exchange.Strict.Sequential.slice; rw [List.length_take, List.length_drop, hfmt.2.1]; omega
    have hle32 : (Exchange.le32 32).length = 4 := by decide
    rw [List.length_append, octets_length, List.length_append, List.length_append,
      List.length_append, hle32, hsl]; rfl
  obtain ⟨d33, f33, v33, _, _, acc33, _, hf33, hin33, hv33, _, _, _, _, _, _, h33_ans, _, _, h33_f1, _, hp33, _, _, hp33f⟩ :=
    hrow_fact _ _ 33 rows_split33
  have hf33_eq := frameBytes_row33 x claims f33 hf33
  have hkey33_len : (Exchange.octets d33 ++ f33).length = 310 := by
    rw [hf33_eq]
    have hsl : (Exchange.Strict.Sequential.slice x 10120 272).length = 272 := by
      unfold Exchange.Strict.Sequential.slice; rw [List.length_take, List.length_drop, hfmt.2.1]; omega
    have hle32 : (Exchange.le32 272).length = 4 := by decide
    rw [List.length_append, octets_length, List.length_append, List.length_append,
      List.length_append, hle32, hsl]; rfl
  obtain ⟨d30, f30, v30, _, _, acc30, _, _, hin30, hv30, _, _, _, _, _, _, _, h30_aff, _, _, _, _, hp30, _, _⟩ :=
    hrow_fact _ _ 30 rows_split30
  obtain ⟨d32, f32, v32, _, _, acc32, _, _, hin32, hv32, _, _, _, _, _, _, _, _, h32_f0, _, _, _, _, hp32, _⟩ :=
    hrow_fact _ _ 32 rows_split32
  refine ⟨init, d4, v4, d33, v33, v30, v32, f4, f33, acc,
    hfmt.1, hfmt.2, hin0, hkey0_len, hinit_lk, hreplay,
    hf4_eq, hkey4_len, hin4, hv4, ?_,
    hf33_eq, hkey33_len, hin33, hv33, ?_, ?_,
    ⟨f30, d30, hin30, hv30⟩, ?_,
    ⟨f32, d32, hin32, hv32⟩, ?_⟩
  · rw [hp4 (by decide), h4_ans rfl]
  · rw [hp33 (by decide), h33_ans rfl]
  · intro j; rw [hp33f (by decide)]; exact h33_f1 rfl j
  · intro k; rw [hp30 (by decide)]; exact h30_aff rfl k
  · intro j; rw [hp32 (by decide)]; exact h32_f0 rfl j

private theorem rootDigests_eq_ofRoots {X : Type} (r : RO.Roots Exchange.Bytes X)
    {d1 a1 d2 a2 d3 a3 : Digest}
    (h1 : d1 = r.first.digest) (h2 : a1 = r.first.answer.1)
    (h3 : d2 = r.second.digest) (h4 : a2 = r.second.answer.1)
    (h5 : d3 = r.folded.digest) (h6 : a3 = r.folded.answer.1) :
    (⟨d1, a1, d2, a2, d3, a3⟩ : RootDigests) = RootDigests.ofRoots r := by
  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; rfl

private theorem finalizeExtractedM_val (x : Exchange.Bytes) (d1 a1 : Digest) (acc : ReplayAcc) :
    (finalizeExtractedM x d1 a1 acc).val = {
      roots := ⟨d1, a1, Exchange.digest x 73, acc.secondAns,
        Exchange.digest x 10120, acc.foldedAns⟩
      finalCoeff := (decodeFinalM (Exchange.Strict.Sequential.slice x 10392 2560)).val
      gCoeff := (sampleAffineBatchM acc.affineDigs).val
      alpha0 := (sampleG10M (acc.fold0Digs 0) (acc.fold0Digs 1)).val
      alpha1 := (sampleG10M (acc.fold1Digs 0) (acc.fold1Digs 1)).val } := by
  have h1 : (finalizeExtractedM x d1 a1 acc).val = {
      roots := ⟨d1, a1, (digestM x 73).val, acc.secondAns,
        (digestM x 10120).val, acc.foldedAns⟩
      finalCoeff := (decodeFinalM (Exchange.Strict.Sequential.slice x 10392 2560)).val
      gCoeff := (sampleAffineBatchM acc.affineDigs).val
      alpha0 := (sampleG10M (acc.fold0Digs 0) (acc.fold0Digs 1)).val
      alpha1 := (sampleG10M (acc.fold1Digs 0) (acc.fold1Digs 1)).val } := by
    unfold finalizeExtractedM
    rw [bind_val, bind_val, bind_val, bind_val, bind_val, bind_val, mk_pure_val]
  rw [h1, digestM_val, digestM_val]

private theorem finalizeExtractedM_roots (x : Exchange.Bytes) (d1 a1 : Digest) (acc : ReplayAcc) :
    (finalizeExtractedM x d1 a1 acc).val.roots =
      ⟨d1, a1, Exchange.digest x 73, acc.secondAns, Exchange.digest x 10120, acc.foldedAns⟩ :=
  congrArg ExtractedTranscript.roots (finalizeExtractedM_val x d1 a1 acc)

private theorem finalizeExtractedM_final (x : Exchange.Bytes) (d1 a1 : Digest) (acc : ReplayAcc)
    (t : Fin 64) :
    (finalizeExtractedM x d1 a1 acc).val.finalCoeff t =
      (decodeFinalM (Exchange.Strict.Sequential.slice x 10392 2560)).val t := by
  unfold finalizeExtractedM
  rw [bind_val, bind_val, bind_val, bind_val, bind_val, bind_val, mk_pure_val]

private theorem finalizeExtractedM_gCoeff (x : Exchange.Bytes) (d1 a1 : Digest) (acc : ReplayAcc)
    (j : Fin 29) :
    (finalizeExtractedM x d1 a1 acc).val.gCoeff j = (sampleAffineBatchM acc.affineDigs).val j := by
  unfold finalizeExtractedM
  rw [bind_val, bind_val, bind_val, bind_val, bind_val, bind_val, mk_pure_val]

private theorem finalizeExtractedM_alpha0 (x : Exchange.Bytes) (d1 a1 : Digest) (acc : ReplayAcc) :
    (finalizeExtractedM x d1 a1 acc).val.alpha0 =
      (sampleG10M (acc.fold0Digs 0) (acc.fold0Digs 1)).val :=
  congrArg ExtractedTranscript.alpha0 (finalizeExtractedM_val x d1 a1 acc)

private theorem finalizeExtractedM_alpha1 (x : Exchange.Bytes) (d1 a1 : Digest) (acc : ReplayAcc) :
    (finalizeExtractedM x d1 a1 acc).val.alpha1 =
      (sampleG10M (acc.fold1Digs 0) (acc.fold1Digs 1)).val :=
  congrArg ExtractedTranscript.alpha1 (finalizeExtractedM_val x d1 a1 acc)

private theorem online_roots_of_replay {u : Exchange.User} {Q : ℕ}
    (z : Exchange.Trace) (b : Exchange.Strict.Script Q)
    (pub x : Exchange.Bytes) (hpub_len : pub.length = 2037) (hx_len : 10392 ≤ x.length)
    (init d4 v4 d33 v33 : Digest) (f4 f33 : Exchange.Bytes) (acc : ReplayAcc)
    (hin0 : Exchange.Strict.input z (b .copy 0).pos =
      Exchange.header ++ pub ++ Exchange.Strict.Sequential.slice x 16 32)
    (hinit_lk : z.lookup (Exchange.header ++ pub ++ Exchange.Strict.Sequential.slice x 16 32) = some init)
    (hf4_eq : f4 = [0, (160 + 4 : ℕ).toUInt8] ++ ([1] ++ Exchange.le32 32) ++
      Exchange.Strict.Sequential.slice x 73 32)
    (hin4 : Exchange.Strict.input z (b .theta 0).pos = Exchange.octets d4 ++ f4)
    (hv4 : z.lookup (Exchange.octets d4 ++ f4) = some v4) (hacc4 : acc.secondAns = v4)
    (hf33_eq : f33 = [0, (160 + 33 : ℕ).toUInt8] ++ ([] ++ Exchange.le32 272) ++
      Exchange.Strict.Sequential.slice x 10120 272)
    (hin33 : Exchange.Strict.input z (b .fold₁ 0).pos = Exchange.octets d33 ++ f33)
    (hv33 : z.lookup (Exchange.octets d33 ++ f33) = some v33) (hacc33 : acc.foldedAns = v33)
    {glog : Log Exchange.Bytes (Raw (RO.v2 v2EquivF_comp))}
    (v : Exchange.Lift v2EquivF_comp u Q z glog)
    (hp_copy : Exchange.Strict.producerAt v2EquivF_comp z (b .copy 0).pos)
    (hk_copy : Exchange.parse (Exchange.Strict.input z (b .copy 0).pos) =
      Key.ask .copy 0 (Exchange.Strict.input z (b .copy 0).pos) (b .copy 0).prev (b .copy 0).root)
    (hp_theta : Exchange.Strict.producerAt v2EquivF_comp z (b .theta 0).pos)
    (hk_theta : Exchange.parse (Exchange.Strict.input z (b .theta 0).pos) =
      Key.ask .theta 0 (Exchange.Strict.input z (b .theta 0).pos) (b .theta 0).prev (b .theta 0).root)
    (hp_f1 : Exchange.Strict.producerAt v2EquivF_comp z (b .fold₁ 0).pos)
    (hk_f1 : Exchange.parse (Exchange.Strict.input z (b .fold₁ 0).pos) =
      Key.ask .fold₁ 0 (Exchange.Strict.input z (b .fold₁ 0).pos) (b .fold₁ 0).prev (b .fold₁ 0).root) :
    (⟨Exchange.digest x 16, init, Exchange.digest x 73, acc.secondAns,
      Exchange.digest x 10120, acc.foldedAns⟩ : RootDigests) =
      RootDigests.ofRoots ⟨Exchange.Strict.tree v (b .copy 0),
        Exchange.Strict.tree v (b .theta 0), Exchange.Strict.tree v (b .fold₁ 0)⟩ := by
  have hfirst_ans : init = (Exchange.Strict.tree v (b .copy 0)).answer.1 :=
    (output_eq_of_lookup v (b .copy 0).pos _ init hin0 hinit_lk).symm.trans
      (Exchange.Strict.record v hp_copy).2
  have hfirst_dig : Exchange.digest x 16 = (Exchange.Strict.tree v (b .copy 0)).digest :=
    parse_header_root pub x _ hpub_len (by omega) hin0 _ _ hk_copy
  have hsecond_ans : acc.secondAns = (Exchange.Strict.tree v (b .theta 0)).answer.1 := by
    rw [hacc4]
    exact (output_eq_of_lookup v (b .theta 0).pos _ v4 hin4 hv4).symm.trans
      (Exchange.Strict.record v hp_theta).2
  have hsecond_dig : Exchange.digest x 73 = (Exchange.Strict.tree v (b .theta 0)).digest := by
    rw [hin4, hf4_eq] at hk_theta
    exact parse_row4_root d4 x (by omega) _ _ hk_theta
  have hfolded_ans : acc.foldedAns = (Exchange.Strict.tree v (b .fold₁ 0)).answer.1 := by
    rw [hacc33]
    exact (output_eq_of_lookup v (b .fold₁ 0).pos _ v33 hin33 hv33).symm.trans
      (Exchange.Strict.record v hp_f1).2
  have hfolded_dig : Exchange.digest x 10120 = (Exchange.Strict.tree v (b .fold₁ 0)).digest := by
    rw [hin33, hf33_eq] at hk_f1
    exact parse_row33_root d33 x (by omega) _ _ hk_f1
  exact rootDigests_eq_ofRoots _ hfirst_dig hfirst_ans hsecond_dig hsecond_ans
    hfolded_dig hfolded_ans

private theorem online_challenges_of_replay {u : Exchange.User} {Q : ℕ}
    (z : Exchange.Trace) {l : List (Fin Q)}
    (log : Exchange.Strict.Run.Recorded z v2EquivF_comp l)
    (succ : ∀ i, (Exchange.Strict.Run.Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp
      z log i).isSome)
    (leaves : Leaves Exchange.Bytes)
    (pub x claims : Exchange.Bytes) (stops : Exchange.Strict.Sequential.Stops)
    (d_end : Digest)
    (hd : Exchange.Strict.Sequential.parseProof z (Exchange.Strict.Run.script log) x claims stops
      pub = some d_end)
    {glog : Log Exchange.Bytes (Raw (RO.v2 v2EquivF_comp))}
    (v : Exchange.Lift v2EquivF_comp u Q z glog)
    (v30 v32 v33 : Digest) (acc : ReplayAcc)
    (h30_in : ∃ f30 d30, Exchange.Strict.input z (Exchange.Strict.Run.script log .affineBatch 0).pos =
      Exchange.octets d30 ++ f30 ∧ z.lookup (Exchange.octets d30 ++ f30) = some v30)
    (hacc30_aff : ∀ k : Fin 58, z.lookup (Exchange.octets v30 ++
      [1, (k.val / 2 + 1).toUInt8, (k.val % 2).toUInt8]) = some (acc.affineDigs k))
    (h32_in : ∃ f32 d32, Exchange.Strict.input z (Exchange.Strict.Run.script log .fold₀ 0).pos =
      Exchange.octets d32 ++ f32 ∧ z.lookup (Exchange.octets d32 ++ f32) = some v32)
    (hacc32_f0 : ∀ j : Fin 2, z.lookup (Exchange.octets v32 ++ [1, j.val.toUInt8]) = some (acc.fold0Digs j))
    (h33_in : ∃ f33 d33, Exchange.Strict.input z (Exchange.Strict.Run.script log .fold₁ 0).pos =
      Exchange.octets d33 ++ f33 ∧ z.lookup (Exchange.octets d33 ++ f33) = some v33)
    (hacc33_f1 : ∀ j : Fin 2, z.lookup (Exchange.octets v33 ++ [1, j.val.toUInt8]) = some (acc.fold1Digs j)) :
    let b := Exchange.Strict.Run.script log
    let a := Exchange.Strict.Run.Online.attempt v2EquivF_comp v2Geometry v2Packing_comp
      z log succ leaves
    (∀ t, ((decodeFinalM (Exchange.Strict.Sequential.slice x 10392 2560)).val t).toG =
      Exchange.Payload.decode (Exchange.Strict.Sequential.bodies z b .queries 0) t) ∧
    (∀ j, ((sampleAffineBatchM acc.affineDigs).val j).toG = (a.w .affineBatch : Coeff G) j) ∧
    ((sampleG10M (acc.fold0Digs 0) (acc.fold0Digs 1)).val).toG = (a.w .fold₀ : G) ∧
    ((sampleG10M (acc.fold1Digs 0) (acc.fold1Digs 1)).val).toG = (a.w .fold₁ : G) := by
  dsimp only
  let b := Exchange.Strict.Run.script log
  let a := Exchange.Strict.Run.Online.attempt v2EquivF_comp v2Geometry v2Packing_comp
    z log succ leaves
  let exec := Exchange.Strict.Run.Online.execution v2EquivF_comp v2Geometry v2Packing_comp
    z log succ leaves
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    rw [decodeFinalM_toG]
    have hbody := Exchange.Strict.Sequential.boundBody z b x claims stops pub d_end hd 34 [] 2560
      (by decide) rfl (by decide)
    change Exchange.Strict.Sequential.bodies z b .queries 0 =
      Exchange.Strict.Sequential.pieces x claims 34 2560 at hbody
    change Exchange.Payload.decode (Exchange.Strict.Sequential.pieces x claims 34 2560) t =
      Exchange.Payload.decode (Exchange.Strict.Sequential.bodies z b .queries 0) t
    rw [hbody]
  · intro j
    rw [sampleAffineBatchM_toG]
    obtain ⟨f30, d30, hin30, hv30⟩ := h30_in
    have hgrp := exec.groups .affineBatch (by decide) (by decide)
    have hout30 : Exchange.Strict.output z (b .affineBatch 0).pos = v30 :=
      output_eq_of_lookup v (b .affineBatch 0).pos _ v30 hin30 hv30
    have hfun : (fun k : Fin 58 => RO.reduce v2EquivF_comp (acc.affineDigs k)) =
        (v2Packing_comp .affineBatch).symm (a.w .affineBatch) := by
      funext k
      obtain ⟨y, hy, hred⟩ := hgrp k
      have hlk_probe := probe_eq_lookup_group v (b .affineBatch 0).pos .affineBatch k (0 : Fin 1) y
        [1, (k.val / 2 + 1).toUInt8, (k.val % 2).toUInt8] hy
        (fun r s n h => slot_affineBatch_eq v2EquivF_comp r s n k h)
      rw [hout30] at hlk_probe
      have heq : acc.affineDigs k = y := Option.some.inj ((hacc30_aff k).symm.trans hlk_probe)
      rw [heq]; exact hred
    exact (congrFun (congrArg (v2Packing_comp .affineBatch) hfun) j).trans
      (congrFun (Equiv.apply_symm_apply (v2Packing_comp .affineBatch) (a.w .affineBatch)) j)
  · rw [sampleG10M_toG_fold0 acc.fold0Digs]
    obtain ⟨f32, d32, hin32, hv32⟩ := h32_in
    have hgrp := exec.groups .fold₀ (by decide) (by decide)
    have hout32 : Exchange.Strict.output z (b .fold₀ 0).pos = v32 :=
      output_eq_of_lookup v (b .fold₀ 0).pos _ v32 hin32 hv32
    have hfun : (fun j : Fin 2 => RO.reduce v2EquivF_comp (acc.fold0Digs j)) =
        (v2Packing_comp .fold₀).symm (a.w .fold₀) := by
      funext j
      obtain ⟨y, hy, hred⟩ := hgrp j
      have hlk_probe := probe_eq_lookup_group v (b .fold₀ 0).pos .fold₀ j (0 : Fin 1) y
        [1, j.val.toUInt8] hy (fun r s n h => slot_fold0_eq v2EquivF_comp r s n j h)
      rw [hout32] at hlk_probe
      have heq : acc.fold0Digs j = y := Option.some.inj ((hacc32_f0 j).symm.trans hlk_probe)
      rw [heq]; exact hred
    exact (congrArg (v2Packing_comp .fold₀) hfun).trans
      (Equiv.apply_symm_apply (v2Packing_comp .fold₀) (a.w .fold₀))
  · rw [sampleG10M_toG_fold1 acc.fold1Digs]
    obtain ⟨f33, d33, hin33, hv33⟩ := h33_in
    have hgrp := exec.groups .fold₁ (by decide) (by decide)
    have hout33 : Exchange.Strict.output z (b .fold₁ 0).pos = v33 :=
      output_eq_of_lookup v (b .fold₁ 0).pos _ v33 hin33 hv33
    have hfun : (fun j : Fin 2 => RO.reduce v2EquivF_comp (acc.fold1Digs j)) =
        (v2Packing_comp .fold₁).symm (a.w .fold₁) := by
      funext j
      obtain ⟨y, hy, hred⟩ := hgrp j
      have hlk_probe := probe_eq_lookup_group v (b .fold₁ 0).pos .fold₁ j (0 : Fin 1) y
        [1, j.val.toUInt8] hy (fun r s n h => slot_fold1_eq v2EquivF_comp r s n j h)
      rw [hout33] at hlk_probe
      have heq : acc.fold1Digs j = y := Option.some.inj ((hacc33_f1 j).symm.trans hlk_probe)
      rw [heq]; exact hred
    exact (congrArg (v2Packing_comp .fold₁) hfun).trans
      (Equiv.apply_symm_apply (v2Packing_comp .fold₁) (a.w .fold₁))

private theorem scaledSub_roots_eq {D : Geometry M F G} {Q : ℕ} {u : Exchange.User}
    {e : Fin RO.orderF ≃ F} (L : ScaledLayout M F G Exchange.Bytes)
    (z : Exchange.Trace) (a : Exchange.Strict.Sequential.Attempt D Q)
    {glog : Log Exchange.Bytes (Raw (RO.v2 e))} (v : Exchange.Lift e u Q z glog)
    (s : Payment.Statement) :
    (Exchange.Strict.submission D (scaledClaim D L z a) v s).roots =
      ⟨Exchange.Strict.tree v (a.script .copy 0),
       Exchange.Strict.tree v (a.script .theta 0),
       Exchange.Strict.tree v (a.script .fold₁ 0)⟩ := rfl

private theorem scaledSub_final_eq {D : Geometry M F G} {Q : ℕ} {u : Exchange.User}
    {e : Fin RO.orderF ≃ F} (L : ScaledLayout M F G Exchange.Bytes)
    (z : Exchange.Trace) (a : Exchange.Strict.Sequential.Attempt D Q)
    {glog : Log Exchange.Bytes (Raw (RO.v2 e))} (v : Exchange.Lift e u Q z glog)
    (s : Payment.Statement) (t : Fin 64) :
    (Exchange.Strict.submission D (scaledClaim D L z a) v s).messages.final t =
      Exchange.Payload.decode (Exchange.Strict.Sequential.bodies z a.script .queries 0) t := rfl

private theorem scaledSub_w_eq {D : Geometry M F G} {Q : ℕ} {u : Exchange.User}
    {e : Fin RO.orderF ≃ F} (L : ScaledLayout M F G Exchange.Bytes)
    (z : Exchange.Trace) (a : Exchange.Strict.Sequential.Attempt D Q)
    {glog : Log Exchange.Bytes (Raw (RO.v2 e))} (v : Exchange.Lift e u Q z glog)
    (s : Payment.Statement) (i : Test) :
    (Exchange.Strict.submission D (scaledClaim D L z a) v s).w i = a.w i := rfl

private theorem online_attempt_script {D : Geometry M F G} {Q : ℕ} {e : Fin RO.orderF ≃ F}
    {packing : Packing (RO.v2 e) (Game D Record.excluded)} {z : Exchange.Trace} {l : List (Fin Q)}
    (log : Exchange.Strict.Run.Recorded z e l)
    (succ : ∀ i, (Exchange.Strict.Run.Online.readCoins e D packing z log i).isSome)
    (leaves : Leaves Exchange.Bytes) :
    (Exchange.Strict.Run.Online.attempt e D packing z log succ leaves).script =
      Exchange.Strict.Run.script log := rfl

set_option maxHeartbeats 600000 in
/-- **Main transcript-replay equivalence theorem.** On any lifted byte-oracle trace `z` and
accepted online proof `(p, env, x, claims, stops)`, `replayByteTranscriptM (indexByteTraceM z).val.fwd`
succeeds and returns `some rc` whose `roots` equal `RootDigests.ofRoots sub.roots` and whose
decoded final polynomial and opening challenges match `sub` identically, together with the
three root producer and length invariants needed by `indexByteTraceM_recoverLeaves_eq_complete`. -/
theorem replayByteTranscriptM_matches_online {u : Exchange.User} {Q : ℕ}
    (z : Exchange.Trace) {l : List (Fin Q)}
    (log : Exchange.Strict.Run.Recorded z v2EquivF_comp l)
    (succ : ∀ i, (Exchange.Strict.Run.Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp
      z log i).isSome)
    (leaves : Leaves Exchange.Bytes)
    (p : Payment.Public) (env : Exchange.Strict.Run.Envelope)
    (x claims : Exchange.Bytes) (stops : Exchange.Strict.Sequential.Stops)
    (d_end : Digest)
    (hd : Exchange.Strict.Sequential.parseProof z (Exchange.Strict.Run.script log) x claims stops
      (Exchange.Strict.Run.publicBytes p env) = some d_end)
    {glog : Log Exchange.Bytes (Raw (RO.v2 v2EquivF_comp))}
    (v : Exchange.Lift v2EquivF_comp u Q z glog) :
    let b := Exchange.Strict.Run.script log
    let a := Exchange.Strict.Run.Online.attempt v2EquivF_comp v2Geometry v2Packing_comp
      z log succ leaves
    let sub := Exchange.Strict.submission v2Geometry
      (scaledClaim v2Geometry v2ScaledLayout z a) v p.toStatement
    ∃ rc : ExtractedTranscript,
      (replayByteTranscriptM (indexByteTraceM z).val.fwd
        (Exchange.Strict.Run.publicBytes p env) x claims stops).val = some rc ∧
      rc.roots = RootDigests.ofRoots sub.roots ∧
      (∀ t, (rc.finalCoeff t).toG = sub.messages.final t) ∧
      (∀ j, (rc.gCoeff j).toG = (sub.w .affineBatch : Coeff G) j) ∧
      rc.alpha0.toG = (sub.w .fold₀ : G) ∧
      rc.alpha1.toG = (sub.w .fold₁ : G) ∧
      Exchange.Strict.producerAt v2EquivF_comp z (b .copy 0).pos ∧
      Exchange.Strict.producerAt v2EquivF_comp z (b .theta 0).pos ∧
      Exchange.Strict.producerAt v2EquivF_comp z (b .fold₁ 0).pos ∧
      36 ≤ (Exchange.Strict.input z (b .copy 0).pos).length ∧
      36 ≤ (Exchange.Strict.input z (b .theta 0).pos).length ∧
      36 ≤ (Exchange.Strict.input z (b .fold₁ 0).pos).length := by
  dsimp only
  let b := Exchange.Strict.Run.script log
  let pub := Exchange.Strict.Run.publicBytes p env
  let a := Exchange.Strict.Run.Online.attempt v2EquivF_comp v2Geometry v2Packing_comp
    z log succ leaves
  let exec := Exchange.Strict.Run.Online.execution v2EquivF_comp v2Geometry v2Packing_comp
    z log succ leaves
  have hread := Exchange.Strict.Run.read v2EquivF_comp v2Geometry _ v2ScaledLayout.pathsLayout z a
    (Exchange.Strict.Run.orderSpec v2EquivF_comp v2Geometry v2Packing_comp) exec x claims pub stops d_end hd
  obtain ⟨init, d4, v4, d33, v33, v30, v32, f4, f33, acc,
    hpub_len, hfmt_x, hin0, hkey0_len, hinit_lk, hreplay,
    hf4_eq, hkey4_len, hin4, hv4, hacc4,
    hf33_eq, hkey33_len, hin33, hv33, hacc33, hacc33_f1,
    h30_in, hacc30_aff, h32_in, hacc32_f0⟩ :=
    replayByteTranscriptM_of_parseProof z b pub x claims stops d_end hd
  have hfr_copy := (hread.1.single .copy (by decide) (by decide)).1
  have hfr_theta := (hread.1.single .theta (by decide) (by decide)).1
  have hfr_f1 := (hread.1.single .fold₁ (by decide) (by decide)).1
  have hroots := online_roots_of_replay z b pub x hpub_len (by have := hfmt_x.1; omega)
    init d4 v4 d33 v33 f4 f33 acc hin0 hinit_lk hf4_eq hin4 hv4 hacc4 hf33_eq hin33 hv33 hacc33 v
    hfr_copy.1 hfr_copy.2.1 hfr_theta.1 hfr_theta.2.1 hfr_f1.1 hfr_f1.2.1
  obtain ⟨hfin, haff, hf0, hf1⟩ := online_challenges_of_replay z log succ leaves pub x claims stops
    d_end hd v v30 v32 v33 acc h30_in hacc30_aff h32_in hacc32_f0 ⟨f33, d33, hin33, hv33⟩ hacc33_f1
  refine ⟨(finalizeExtractedM x (Exchange.digest x 16) init acc).val, hreplay, ?_, ?_, ?_, ?_, ?_,
    hfr_copy.1, hfr_theta.1, hfr_f1.1,
    by rw [hin0, hkey0_len]; omega,
    by rw [hin4, hkey4_len]; omega,
    by rw [hin33, hkey33_len]; omega⟩
  · rw [finalizeExtractedM_roots, scaledSub_roots_eq, online_attempt_script]; exact hroots
  · intro t; rw [finalizeExtractedM_final, scaledSub_final_eq, online_attempt_script]; exact hfin t
  · intro j; rw [finalizeExtractedM_gCoeff, scaledSub_w_eq]; exact haff j
  · rw [finalizeExtractedM_alpha0, scaledSub_w_eq]; exact hf0
  · rw [finalizeExtractedM_alpha1, scaledSub_w_eq]; exact hf1

/-! ### Part 3: Fully self-contained byte-oracle campaign extractor inside `CostM` -/

/-- Extract one submission against an already-indexed `ByteTraceIndex` using only raw wire inputs
`(p, env, x, claims, stops)`. Returns `none` immediately if functional transcript replay fails. -/
noncomputable def extractFromByteIndexV3M (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (idx : ByteTraceIndex) (p : Payment.Public) (env : Exchange.Strict.Run.Envelope)
    (x claims : Exchange.Bytes) (stops : Exchange.Strict.Sequential.Stops) (scan : Scan) :
    CostM (Option (Witness M)) := do
  match ← replayByteTranscriptM idx.fwd (Exchange.Strict.Run.publicBytes p env) x claims stops with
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
    extractCoreM2 tableA tableB inp p.toStatement scan

/-- Per-acceptance cost of the self-contained byte-oracle extractor (`99,014,419,355` ops). -/
def perAcceptanceCostByte : OpCost :=
  replayByteTranscriptCost + recoverLeavesV2Cost + decodeLeavesV2ScaledCost + coreCost2

theorem perAcceptanceCostByte_exact :
    perAcceptanceCostByte =
      ⟨8013245891, 8361421345, 16779008, 26822474347, 29225188995, 26575309769⟩ ∧
    perAcceptanceCostByte.fieldOps = 16391446244 ∧
    perAcceptanceCostByte.total = 99014419355 :=
  ⟨rfl, rfl, rfl⟩

theorem perAcceptanceCostByte_lt_pow37 : perAcceptanceCostByte.total < 2 ^ 37 := by
  rw [perAcceptanceCostByte_exact.2.2]; decide

theorem extractFromByteIndexV3M_cost_le (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (idx : ByteTraceIndex) (p : Payment.Public) (env : Exchange.Strict.Run.Envelope)
    (x claims : Exchange.Bytes) (stops : Exchange.Strict.Sequential.Stops) (scan : Scan) :
    (extractFromByteIndexV3M tableA tableB idx p env x claims stops scan).cost ≤
      perAcceptanceCostByte := by
  unfold extractFromByteIndexV3M
  rw [bind_cost]
  have h1 := replayByteTranscriptM_cost_le idx.fwd (Exchange.Strict.Run.publicBytes p env) x claims stops
  cases (replayByteTranscriptM idx.fwd (Exchange.Strict.Run.publicBytes p env) x claims stops).val with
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
    have h4 := extractCoreM2_cost_le tableA tableB
      ⟨(decodeLeavesV3M tableA tableB (recoverLeavesV2M idx.merkle rc.roots).val).val.baseWord,
       (decodeLeavesV3M tableA tableB (recoverLeavesV2M idx.merkle rc.roots).val).val.maskWord,
       (decodeLeavesV3M tableA tableB (recoverLeavesV2M idx.merkle rc.roots).val).val.helperWord,
       (decodeLeavesV3M tableA tableB (recoverLeavesV2M idx.merkle rc.roots).val).val.Vword,
       rc.finalCoeff, rc.gCoeff, rc.alpha0, rc.alpha1⟩ p.toStatement scan
    have hsum := OpCost.add_le_add h1 (OpCost.add_le_add h2 (OpCost.add_le_add h3 h4))
    unfold perAcceptanceCostByte
    rw [OpCost.add_assoc, OpCost.add_assoc]
    exact hsum

/-- **Self-contained shared-index byte-oracle campaign extractor inside `CostM`.**
Takes ONLY the raw byte-oracle trace `z : Exchange.Trace` and `k` raw wire submissions
`(env i, x i, claims i, stops i)` for statement `p`. Indexes `z` once via `indexByteTraceM z`
and extracts all `k` witnesses against the shared `ByteTraceIndex`. -/
noncomputable def extractByteCampaignV3M {k : ℕ}
    (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (z : Exchange.Trace) (p : Payment.Public)
    (env : Fin k → Exchange.Strict.Run.Envelope)
    (x claims : Fin k → Exchange.Bytes)
    (stops : Fin k → Exchange.Strict.Sequential.Stops) (scan : Scan) :
    CostM (Fin k → Option (Witness M)) := do
  let idx ← indexByteTraceM z
  tabM fun i : Fin k => extractFromByteIndexV3M tableA tableB idx p (env i) (x i) (claims i) (stops i) scan

theorem extractByteCampaignV3M_bound {k : ℕ}
    (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (z : Exchange.Trace) (p : Payment.Public)
    (env : Fin k → Exchange.Strict.Run.Envelope)
    (x claims : Fin k → Exchange.Bytes)
    (stops : Fin k → Exchange.Strict.Sequential.Stops) (scan : Scan) :
    (extractByteCampaignV3M tableA tableB z p env x claims stops scan).cost ≤
      z.length • byteTraceEntryCost + k • perAcceptanceCostByte := by
  rw [extractByteCampaignV3M, bind_cost, tabM_cost]
  exact OpCost.add_le_add (indexByteTraceM_cost_le z)
    (sumFin_le_const fun i => extractFromByteIndexV3M_cost_le tableA tableB _ p (env i) (x i) (claims i) (stops i) scan)

theorem extractByteCampaignV3M_total_bound {k : ℕ}
    (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (z : Exchange.Trace) (p : Payment.Public)
    (env : Fin k → Exchange.Strict.Run.Envelope)
    (x claims : Fin k → Exchange.Bytes)
    (stops : Fin k → Exchange.Strict.Sequential.Stops) (scan : Scan) :
    (extractByteCampaignV3M tableA tableB z p env x claims stops scan).cost.total ≤
      5912 * z.length + 99014419355 * k := by
  have h := OpCost.total_le_of_le (extractByteCampaignV3M_bound tableA tableB z p env x claims stops scan)
  rw [OpCost.total_add, OpCost.total_smul, OpCost.total_smul,
    byteTraceEntryCost_exact.2.2, perAcceptanceCostByte_exact.2.2,
    Nat.mul_comm z.length, Nat.mul_comm k] at h
  exact h

/-! ### Part 4: Headline self-contained byte-oracle security theorem -/

/-- Self-contained byte-oracle `k`-submission failure event: `k` proofs accepted by
`scaledOnlineAccepted` on raw byte trace `z`, yet `extractByteCampaignV3M` (running directly on
`z` and the raw wire proofs, with zero external trace lifting or digest extraction) fails to
return `k` valid witnesses satisfying `SpendHolds` within `5,912 * Q + 99,014,419,355 * k` ops. -/
def v2FullByteCampaignFailure {k : ℕ}
    (p : Payment.Public) (env : Fin k → Exchange.Strict.Run.Envelope)
    (scan : Scan) (Q : ℕ) (z : Exchange.Trace) : Prop :=
  Payment.validate p = some p.toStatement ∧
  ∃ (l : Fin k → List (Fin Q))
    (log : ∀ i : Fin k, Exchange.Strict.Run.Recorded z v2EquivF_comp (l i))
    (succ : ∀ i : Fin k, ∀ t,
      (Exchange.Strict.Run.Online.readCoins v2EquivF_comp v2Geometry v2Packing_comp
        z (log i) t).isSome)
    (leaves : Fin k → Leaves Exchange.Bytes)
    (x claims : Fin k → Exchange.Bytes)
    (stops : Fin k → Exchange.Strict.Sequential.Stops),
    (∀ i : Fin k,
      scaledOnlineAccepted v2Geometry v2EquivF_comp v2Packing_comp v2ScaledLayout
        z (log i) (succ i) (leaves i) p (env i) (x i) (claims i) (stops i)) ∧
    let r := extractByteCampaignV3M v2TableA v2TableB z p env x claims stops scan
    ¬ ((∀ i : Fin k, ∃ y, r.val i = some y ∧
          Valid (Payment.relation p.toStatement v2Geometry) y ∧ SpendHolds p y) ∧
       r.cost.total ≤ 5912 * Q + 99014419355 * k)

private theorem trace_length_eq_Q {Q : ℕ} {u : Exchange.User} {e : Fin RO.orderF ≃ F}
    {z : Exchange.Trace} {glog : Log Exchange.Bytes (Raw (RO.v2 e))}
    (v : Exchange.Lift e u Q z glog) : z.length = Q := by
  have h0 := Exchange.rebuildLog v Q le_rfl
  rw [Nat.sub_self, List.drop_zero] at h0
  have hpl : ∀ (m : ℕ) (hm : m ≤ Q), (Exchange.prefixLog u v.offers m hm).length = m := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ihm => intro hm; rw [Exchange.prefix_step, List.length_cons, ihm (Nat.le_of_succ_le hm)]
  exact (congrArg List.length h0).trans (hpl Q le_rfl)

private theorem matchesInput_scaled_byte
    (T : Messages M F G) (w : Coins v2Geometry Record.excluded)
    (lv : Leaves Exchange.Bytes) (dl : DecodedLeaves) (rc : ExtractedTranscript)
    (hb : ∀ c j, dl.baseWord c j = (v2ScaledLayout.c1 c.1 (lv.first c.1) c.2).1 j)
    (hm : ∀ c, (dl.maskWord c).toF = (v2ScaledLayout.c1 c.1 (lv.first c.1) c.2).2)
    (hh : ∀ c j, (dl.helperWord c j).toF = v2ScaledLayout.c2 c.1 (lv.second c.1) c.2 j)
    (hv : ∀ u, (dl.Vword u).toG = v2ScaledLayout.fold u.1 (lv.folded u.1) u.2)
    (hf : ∀ t, (rc.finalCoeff t).toG = T.final t)
    (hg : ∀ j, (rc.gCoeff j).toG = (w .affineBatch : Coeff G) j)
    (ha0 : rc.alpha0.toG = (w .fold₀ : G))
    (ha1 : rc.alpha1.toG = (w .fold₁ : G)) :
    MatchesInput v2Geometry (scaledFill v2ScaledLayout T lv) w
      ⟨dl.baseWord, dl.maskWord, dl.helperWord, dl.Vword,
       rc.finalCoeff, rc.gCoeff, rc.alpha0, rc.alpha1⟩ :=
  ⟨hb, hm, hh, hv, hf, hg, ha0, ha1⟩

private theorem extractFromByteIndexV3M_eq_dense_of
    (tableA : Fin 2048 → PointM) (tableB : Fin 1024 → PointM)
    (hG : RealizesGeometry2 v2Geometry tableA tableB)
    (idx : ByteTraceIndex) (p : Payment.Public) (env : Exchange.Strict.Run.Envelope)
    (x claims : Exchange.Bytes) (stops : Exchange.Strict.Sequential.Stops) (scan : Scan)
    (T : Messages M F G) (w : Coins v2Geometry Record.excluded)
    (rc : ExtractedTranscript)
    (hrc : (replayByteTranscriptM idx.fwd (Exchange.Strict.Run.publicBytes p env) x claims stops).val = some rc)
    (lv : Leaves Exchange.Bytes) (hlv : (recoverLeavesV2M idx.merkle rc.roots).val = lv)
    (dl : DecodedLeaves) (hdl : (decodeLeavesV3M tableA tableB lv).val = dl)
    (hI : MatchesInput v2Geometry T w
      ⟨dl.baseWord, dl.maskWord, dl.helperWord, dl.Vword,
       rc.finalCoeff, rc.gCoeff, rc.alpha0, rc.alpha1⟩) :
    (extractFromByteIndexV3M tableA tableB idx p env x claims stops scan).val =
      (Dense.run (Dense.Metered.data v2Geometry T w Payment.perm
        (Payment.relation p.toStatement v2Geometry)) scan).1 := by
  unfold extractFromByteIndexV3M
  rw [bind_val, hrc]
  dsimp only
  rw [bind_val, bind_val, hlv, hdl]
  exact extractCoreM2_eq_dense_run hG hI p.toStatement scan

/-- **Headline theorem 3 (self-contained byte-string RO, scaled layout, pinned leaves, zero
external trace lifting or digest extraction).** -/
theorem v2_costed_full_byteOracle (u : Exchange.User) (k : ℕ)
    (p : Payment.Public) (env : Fin k → Exchange.Strict.Run.Envelope)
    (scan : Scan) (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    prob (event fun y => v2FullByteCampaignFailure p env scan Q
      (Exchange.byteRun u Q [] y)) ≤ Q * (factor * readLimit) + J Q ∧
    factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R := by
  let pack := Exchange.Strict.Run.inRounds v2EquivF_comp v2Geometry v2Packing_comp
  let sample := grouped (RO.v2 v2EquivF_comp) (Game v2Geometry Record.excluded) pack
  let reader := scaledReadPrefix v2Geometry v2ScaledLayout sample Exchange.Payload.decode
    (scaledAux v2Geometry v2EquivF_comp v2ScaledLayout p.toStatement v2Codes pack)
  let bk := Exchange.book v2Geometry v2Codes reader
  refine ⟨le_trans (prob_mono ?_) (Exchange.reduction v2EquivF_comp u v2Geometry pack bk bch Q),
    factor_small, factor_read⟩
  intro y hy
  rw [occurs] at hy ⊢
  rintro ⟨glog, ⟨v⟩, ok⟩
  obtain ⟨hval, l, log, succ, leaves, x, claims, stops, hacc_all, hmiss⟩ := hy
  let z := Exchange.byteRun u Q [] y
  let a : Fin k → Exchange.Strict.Sequential.Attempt v2Geometry Q := fun i =>
    Exchange.Strict.Run.Online.attempt v2EquivF_comp v2Geometry v2Packing_comp
      z (log i) (succ i) (leaves i)
  let sub : Fin k → Submission v2Geometry Exchange.Bytes (Raw (RO.v2 v2EquivF_comp)) := fun i =>
    Exchange.Strict.submission v2Geometry (scaledClaim v2Geometry v2ScaledLayout z (a i))
      v p.toStatement
  have hparse : ∀ i : Fin k, ∃ d,
      Exchange.Strict.Sequential.parseProof z
        (Exchange.Strict.Run.script (log i)) (x i) (claims i) (stops i)
        (Exchange.Strict.Run.publicBytes p (env i)) = some d :=
    fun i => Option.ne_none_iff_exists'.mp (hacc_all i).1
  have hread : ∀ i : Fin k,
      Exchange.Strict.Sequential.readsProof v2EquivF_comp v2Geometry
        v2ScaledLayout.pathsLayout pack z (a i) := fun i => by
    obtain ⟨d, hd⟩ := hparse i
    exact Exchange.Strict.Run.read v2EquivF_comp v2Geometry pack v2ScaledLayout.pathsLayout _ (a i)
      (Exchange.Strict.Run.orderSpec v2EquivF_comp v2Geometry v2Packing_comp)
      (Exchange.Strict.Run.Online.execution v2EquivF_comp v2Geometry v2Packing_comp
        _ (log i) (succ i) (leaves i))
      (x i) (claims i) _ (stops i) d hd
  have hsread : ∀ i : Fin k,
      scaledReadsProof v2Geometry v2EquivF_comp v2ScaledLayout pack z (a i) := fun i =>
    ⟨(read_scaledClaim_iff v2Geometry v2EquivF_comp v2ScaledLayout pack z (a i)).mpr (hread i).1,
     (hread i).2⟩
  have hpaths : ∀ i : Fin k,
      RO.Paths v2Geometry Record.excluded (sub i).w v2ScaledLayout.pathsLayout
        (sub i).roots (sub i).leaves glog := fun i => by
    obtain ⟨_, ⟨perm, c₁, c₂, vf, hnodes⟩, _, _, _⟩ := hacc_all i
    have hop := opened_scaledClaim v2Geometry v2ScaledLayout z (a i)
      (Exchange.Strict.Run.openings v2Geometry v2ScaledLayout.pathsLayout _ (a i)
        v2ScaledLayout_paths hnodes)
    exact Exchange.Strict.paths v2Geometry pack v2ScaledLayout.pathsLayout p
      (scaledClaim v2Geometry v2ScaledLayout z (a i)) v (hsread i).1 hop
  have hrest := scaledRestore v2Geometry u v2EquivF_comp v2ScaledLayout pack p v2Codes Q
  have hex : ∀ i : Fin k, ∃ w,
      (extractByteCampaignV3M v2TableA v2TableB z p env x claims stops scan).val i = some w ∧
      Valid (Payment.relation p.toStatement v2Geometry) w ∧ SpendHolds p w := fun i => by
    obtain ⟨d_end, hd⟩ := hparse i
    obtain ⟨rc, hrc_eq, hrc_roots, hrc_fin, hrc_g, hrc_a0, hrc_a1,
      hp1, hp2, hp3, hl1, hl2, hl3⟩ :=
      replayByteTranscriptM_matches_online z (log i) (succ i) (leaves i) p (env i)
        (x i) (claims i) (stops i) d_end hd v
    have hlv : (recoverLeavesV2M (indexByteTraceM z).val.merkle rc.roots).val =
        complete v2ScaledLayout.pathsLayout (sub i).roots := by
      rw [hrc_roots]
      exact indexByteTraceM_recoverLeaves_eq_complete v ok (Exchange.Strict.Run.script (log i))
        hp1 hp2 hp3 hl1 hl2 hl3 (sub i).w (sub i).leaves (hpaths i)
    obtain ⟨hd1, hd2, hd3, hd4⟩ :=
      decodeLeavesV3M_eq_v2ScaledLayout (complete v2ScaledLayout.pathsLayout (sub i).roots)
    have hI := matchesInput_scaled_byte (sub i).messages (sub i).w
      (complete v2ScaledLayout.pathsLayout (sub i).roots)
      (decodeLeavesV3M v2TableA v2TableB (complete v2ScaledLayout.pathsLayout (sub i).roots)).val
      rc hd1 hd2 hd3 hd4 hrc_fin hrc_g hrc_a0 hrc_a1
    have heq_ext : (extractByteCampaignV3M v2TableA v2TableB z p env x claims stops scan).val i =
        scaledRecover v2Geometry v2ScaledLayout scan (sub i) := by
      rw [extractByteCampaignV3M, bind_val, tabM_val]
      exact extractFromByteIndexV3M_eq_dense_of v2TableA v2TableB v2Geometry_realizes
        (indexByteTraceM z).val p (env i) (x i) (claims i) (stops i) scan
        (scaledFill v2ScaledLayout (sub i).messages (complete v2ScaledLayout.pathsLayout (sub i).roots))
        (sub i).w rc hrc_eq _ hlv _ rfl hI
    have hsub : scaledSubmissions v2Geometry u v2EquivF_comp v2ScaledLayout pack p Q glog (sub i) :=
      ⟨z, v, a i, hsread i, rfl⟩
    obtain ⟨w, hrec, hvalid⟩ :=
      scaledSame v2Geometry v2ScaledLayout scan _ sample bk v2Codes hrest glog ok (sub i) hsub
        (hpaths i) (hacc_all i).2.2.2.2
    exact ⟨w, heq_ext.trans hrec, hvalid, Payment.spend v2Geometry w p hval hvalid⟩
  have hcost : (extractByteCampaignV3M v2TableA v2TableB z p env x claims stops scan).cost.total ≤
      5912 * Q + 99014419355 * k := by
    have h1 := extractByteCampaignV3M_total_bound v2TableA v2TableB z p env x claims stops scan
    rwa [trace_length_eq_Q v] at h1
  exact hmiss ⟨hex, hcost⟩

#print axioms trace_lookup_of_entry
#print axioms replayByteTranscriptM_matches_online
#print axioms perAcceptanceCostByte_exact
#print axioms perAcceptanceCostByte_lt_pow37
#print axioms extractFromByteIndexV3M_cost_le
#print axioms extractByteCampaignV3M_bound
#print axioms extractByteCampaignV3M_total_bound
#print axioms v2_costed_full_byteOracle

end V2.Cost3
