import complete9.HonestParse1NK9

/-!
# `parseProof` Acceptance on `Wire.encode L i` (`HonestParse2`)

Proves `honest_parseProof_some` via abstract step-and-squeeze lemmas parameterized over
opaque `(t, b, x, claims, st, rep)` so the Lean kernel never unfolds `honestTrace`,
`honestRecorded`, `Wire.encode`, or `honestL` during `isDefEq`.
-/

noncomputable section
namespace V2.Complete9.HonestNK

open Aeneas Aeneas.Std
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.Sound.Geom V2.Sound.GeomDec
open V2.Refine V2.Refine.OnlineProof V2.Refine.Rev V2.Refine.Fwd8
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Honest.Trial V2.ZK3.Hybrid.Lazy V2.ZK3.Concrete
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open V2.Coupling V2.Coupling.R3
open V2.Coupling.Fifteen.Arith V2.Coupling.NK.R3 V2.Coupling.NK.R3.Stop12
open V2.NKWallet.Mask V2.NKWallet.Mask.GuardSZ V2.NKWallet.Mask.HeaderTransport V2.NKWallet.Mask.CausalNK
open V2.NKWallet.Join V2.NKWallet.Join.Normal12NK V2.NKWallet.Join.Helper3NK
open V2.NKWallet.Join.RealArithInstanceNK V2.NKWallet.Join.FieldOrderNK
open V2.NKWallet.Join.OnlineNK V2.NKWallet.Join.ReorderNK V2.NKWallet.Join.ArithLogNK
open V2.MultiRho3
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

local notation "e₀" => V2.Cost2.v2EquivF_comp
local notation "bF" => V2.Refine.OnlineProof.basisF
local notation "D₀" => v2Geometry
local notation "pack₀" => V2.Refine.OnlineProof.v2Packing v2Geometry
local instance : NeZero (2 * V2.Sound.N - 1) := ⟨by decide⟩

attribute [local irreducible] V2.Cost2.v2EquivF_comp V2.Refine.OnlineProof.basisF
  ReorderNK.logOfNK V2.Coupling.NK.R3.Stop12.log12 RealArithInstanceNK.realArithNK Online.stops
  Wire.Attempted.coeffWitness Helper3NK.rustActOfNK V2.Coupling.NK.Fifteen.bundle
  honestReq honestW honestL honestMerkleKeys honestTranscriptKeys honestKeys honestTrace

/-! ### Abstract `parseProof` and `squeezeRow` lemmas (opaque parameters) -/

private theorem parseProof_of_steps {Q : ℕ}
    (t : Exchange.Trace) (b : Script Q) (x claims : Bytes) (st : Stops)
    (pubBytes : Bytes) (rep : Fin 245 → Digest)
    (hpub : pubBytes.length = 2037) (hfmt : format x)
    (hcopy0 : input t (b .copy 0).pos = header ++ pubBytes ++ slice x 16 32)
    (hinit : t.lookup (header ++ pubBytes ++ slice x 16 32) = some (rep ⟨0, by decide⟩))
    (hstep_lo : ∀ m (hm : m < 27),
      step t b x claims st (rep ⟨3 * m, by omega⟩) m = some (rep ⟨3 * (m + 1), by omega⟩))
    (hstep27 : step t b x claims st (rep ⟨81, by decide⟩) 27 = some (rep ⟨132, by decide⟩))
    (hstep30 : step t b x claims st (rep ⟨132, by decide⟩) 30 = some (rep ⟨192, by decide⟩))
    (hstep31 : step t b x claims st (rep ⟨192, by decide⟩) 31 = some (rep ⟨195, by decide⟩))
    (hstep32 : step t b x claims st (rep ⟨195, by decide⟩) 32 = some (rep ⟨199, by decide⟩))
    (hstep33 : step t b x claims st (rep ⟨199, by decide⟩) 33 = some (rep ⟨203, by decide⟩))
    (hstep34 : step t b x claims st (rep ⟨203, by decide⟩) 34 =
      some (rep ⟨206 + 2 * st.scan.val, by have := st.scan.isLt; omega⟩))
    (hstep35 : step t b x claims st (rep ⟨206 + 2 * st.scan.val, by have := st.scan.isLt; omega⟩) 35 =
      some (rep ⟨223, by decide⟩))
    (hstep_cert : ∀ m (hm : m < 7),
      step t b x claims st (rep ⟨223 + 3 * m, by omega⟩) (49 + m) =
        some (rep ⟨223 + 3 * (m + 1), by omega⟩)) :
    parseProof t b x claims st pubBytes = some (rep 244) := by
  have hfold_27 : ∀ (m : ℕ) (hm : m ≤ 27),
      (List.range m).foldlM (Sequential.step t b x claims st) (rep ⟨0, by decide⟩) =
        some (rep ⟨3 * m, by omega⟩) := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hm27 : m < 27 := Nat.lt_of_succ_le hm
      rw [List.range_succ, List.foldlM_append, ih (Nat.le_of_lt hm27)]
      simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil]
      rw [hstep_lo m hm27]; rfl
  have hfold_cert : ∀ (m : ℕ) (hm : m ≤ 7),
      (List.range' 49 m).foldlM (Sequential.step t b x claims st) (rep ⟨223, by decide⟩) =
        some (rep ⟨223 + 3 * m, by omega⟩) := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hm7 : m < 7 := Nat.lt_of_succ_le hm
      rw [List.range'_concat, List.foldlM_append, ih (Nat.le_of_lt hm7)]
      simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil, Nat.one_mul]
      rw [hstep_cert m hm7]; rfl
  unfold parseProof
  simp only [Option.bind_eq_bind]
  rw [guard_option_of_true ⟨hpub, hfmt⟩, Option.bind_some]
  rw [guard_option_of_true hcopy0, Option.bind_some, hinit, Option.bind_some]
  unfold Sequential.rows
  rw [List.foldlM_append, List.foldlM_append]
  have h28 : List.range 28 = List.range 27 ++ [27] := List.range_succ
  rw [h28, List.foldlM_append, hfold_27 27 le_rfl]
  simp only [List.foldlM_cons, List.foldlM_nil, Option.bind_eq_bind, Option.bind_some, Pure.pure, pure]
  rw [hstep27, Option.bind_some]
  have h30_35 : List.range' 30 6 = [30, 31, 32, 33, 34, 35] := by decide
  rw [h30_35]
  simp only [List.foldlM_cons, List.foldlM_nil, Option.bind_eq_bind, Option.bind_some, Pure.pure, pure]
  rw [hstep30, Option.bind_some, hstep31, Option.bind_some, hstep32, Option.bind_some,
      hstep33, Option.bind_some, hstep34, Option.bind_some, hstep35, Option.bind_some]
  exact hfold_cert 7 le_rfl

private theorem squeezeRow_triple_abs (t : Exchange.Trace) (st : Stops) (r : ℕ) (a out : Digest)
    (h34 : r ≠ 34) (h27 : r ≠ 27) (h30 : r ≠ 30) (h32 : r ≠ 32) (h33 : r ≠ 33)
    (h1 : ∃ v, t.lookup (octets a ++ [1]) = some v)
    (h2 : t.lookup (octets a ++ [2]) = some out) :
    squeezeRow t st r a = some out := by
  unfold squeezeRow
  simp only [h34, h27, h30, h32, h33, or_self, ↓reduceIte, Option.bind_eq_bind]
  obtain ⟨v, hv⟩ := h1
  have hpr : presentHash t a [1] = true := by unfold presentHash; rw [hv]; rfl
  rw [guard_option_of_true hpr, Option.bind_some]
  exact h2

private theorem squeezeRow_27_abs (t : Exchange.Trace) (st : Stops) (a mid out : Digest)
    (hguard : ∀ (k : Fin 3) (n : ℕ), n ≤ (st.outside k).val →
      presentHash t a [1, k.val.toUInt8, n.toUInt8] = true)
    (h131 : t.lookup (octets a ++ (2 :: List.ofFn fun k => (st.outside k).val.toUInt8)) = some mid)
    (h132 : t.lookup (reseed ++ octets mid) = some out) :
    squeezeRow t st 27 a = some out := by
  unfold squeezeRow
  simp only [show (27 : ℕ) ≠ 34 by decide, ↓reduceIte, Option.bind_eq_bind]
  rw [guard_option_of_true hguard, Option.bind_some]
  unfold Sequential.advance
  rw [h131, Option.bind_some]
  exact h132

private theorem squeezeRow_30_abs (t : Exchange.Trace) (st : Stops) (a out : Digest)
    (hguard : ∀ (k : Fin 29) (b : Fin 2),
      presentHash t a [1, (k.val + 1).toUInt8, b.val.toUInt8] = true)
    (h2 : t.lookup (octets a ++ [2]) = some out) :
    squeezeRow t st 30 a = some out := by
  unfold squeezeRow
  simp only [show (30 : ℕ) ≠ 34 by decide, show (30 : ℕ) ≠ 27 by decide, ↓reduceIte, Option.bind_eq_bind]
  rw [guard_option_of_true hguard, Option.bind_some]
  exact h2

private theorem squeezeRow_fold_abs (t : Exchange.Trace) (st : Stops) (r : ℕ) (a out : Digest)
    (hr : r = 32 ∨ r = 33)
    (h0 : ∃ v, t.lookup (octets a ++ [1, 0]) = some v)
    (h1 : ∃ v, t.lookup (octets a ++ [1, 1]) = some v)
    (h2 : t.lookup (octets a ++ [2]) = some out) :
    squeezeRow t st r a = some out := by
  have h34 : r ≠ 34 := by rcases hr with rfl | rfl <;> decide
  have h27 : r ≠ 27 := by rcases hr with rfl | rfl <;> decide
  have h30 : r ≠ 30 := by rcases hr with rfl | rfl <;> decide
  unfold squeezeRow
  simp only [h34, h27, h30, hr, ↓reduceIte, Option.bind_eq_bind]
  have hg : ∀ b : Fin 2, presentHash t a [1, b.val.toUInt8] = true := fun b => by
    fin_cases b
    · obtain ⟨v, hv⟩ := h0
      change (t.lookup (octets a ++ [1, 0])).isSome = true
      rw [hv]; rfl
    · obtain ⟨v, hv⟩ := h1
      change (t.lookup (octets a ++ [1, 1])).isSome = true
      rw [hv]; rfl
  rw [guard_option_of_true hg, Option.bind_some]
  exact h2

private theorem scanBlocks_step_abs (t : Exchange.Trace) (rep : Fin 245 → Digest) (lim : ℕ) (hlim : lim ≤ 8)
    (h1 : ∀ base (hb : base < lim), ∃ v, t.lookup (octets (rep ⟨204 + 2 * base, by omega⟩) ++ [1]) = some v)
    (h2 : ∀ base (hb : base < lim), t.lookup (octets (rep ⟨204 + 2 * base, by omega⟩) ++ [2]) =
      some (rep ⟨206 + 2 * base, by omega⟩)) :
    ∀ (m base : ℕ) (hs : base + m = lim),
      scanBlocks t m (rep ⟨204 + 2 * base, by omega⟩) = some (rep ⟨204 + 2 * lim, by omega⟩) := by
  intro m; induction m with
  | zero =>
    intro base hsum
    have hbe : base = lim := by omega
    subst hbe; rfl
  | succ m ih =>
    intro base hsum
    have hbl : base < lim := by omega
    unfold scanBlocks; simp only [Option.bind_eq_bind]
    obtain ⟨v, hv⟩ := h1 base hbl
    rw [guard_option_of_true (by unfold presentHash; rw [hv]; rfl), Option.bind_some]
    unfold Sequential.advance
    rw [h2 base hbl, Option.bind_some]
    have hih := ih (base + 1) (by omega)
    simpa only [show 204 + 2 * (base + 1) = 206 + 2 * base by omega] using hih

private theorem squeezeRow_34_abs (t : Exchange.Trace) (st : Stops) (rep : Fin 245 → Digest)
    (h1 : ∀ base (hb : base < st.scan.val + 1),
      ∃ v, t.lookup (octets (rep ⟨204 + 2 * base, by have := st.scan.isLt; omega⟩) ++ [1]) = some v)
    (h2 : ∀ base (hb : base < st.scan.val + 1),
      t.lookup (octets (rep ⟨204 + 2 * base, by have := st.scan.isLt; omega⟩) ++ [2]) =
        some (rep ⟨206 + 2 * base, by have := st.scan.isLt; omega⟩)) :
    squeezeRow t st 34 (rep ⟨204, by decide⟩) =
      some (rep ⟨206 + 2 * st.scan.val, by have := st.scan.isLt; omega⟩) := by
  unfold squeezeRow; simp only [↓reduceIte]
  have hsc := st.scan.isLt
  have h := scanBlocks_step_abs t rep (st.scan.val + 1) (by omega) h1 h2 (st.scan.val + 1) 0 (by omega)
  simpa only [Nat.mul_zero, Nat.add_zero, show 204 + 2 * (st.scan.val + 1) = 206 + 2 * st.scan.val by omega] using h

private theorem step_of_parts {Q : ℕ}
    (t : Exchange.Trace) (b : Script Q) (x claims : Bytes) (st : Stops)
    (r : ℕ) (prev absD out : Digest) (f : Bytes)
    (hf : frameBytes x claims r = some f)
    (hpos : input t (b (stageOf r).1 (stageOf r).2).pos = octets prev ++ f)
    (hlu : t.lookup (octets prev ++ f) = some absD)
    (hsq : squeezeRow t st r absD = some out) :
    step t b x claims st prev r = some out := by
  unfold Sequential.step
  rw [hf]; simp only [Option.bind_eq_bind, Option.bind_some]
  rw [guard_option_of_true hpos, Option.bind_some, hlu, Option.bind_some]
  exact hsq

/-! ### Instantiation on `honestTrace H L i` -/

/-- Exact `parseProof` acceptance on `Wire.encode L i`, `Online.body req W L i 49 80`, and
`Online.stops e₀ (replies L i)`. -/
theorem honest_parseProof_some
    (pay : Wire.PublicPayment)
    (valid : ValidTrace (Payment.baseNK (Wire.statement pay).statement D₀))
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
    (hlive : live12 e₀ (honestW pay valid H s) (honestL pay valid H s) i)
    (hverd : verdict12 e₀ (honestL pay valid H s) i =
      .inr (some (challenges (replies (honestL pay valid H s) i))))
    (hinj : Set.InjOn (H8 H) {k | k ∈ honestKeys (honestL pay valid H s) i}) :
    let req := honestReq pay valid
    let W := honestW pay valid H s
    let L := honestL pay valid H s
    let log := honestRecorded pay valid H s i hlive hverd hinj
    parseProof (honestTrace H L i) (script log) (Wire.encode L i)
      (Online.body req W L i 49 80) (Online.stops e₀ (replies L i))
      (publicBytes pay.data pay.envelope) = some (replies L i 244) := by
  intro req W L log
  let x := Wire.encode L i
  let claims := Online.body req W L i 49 80
  let st := Online.stops e₀ (replies L i)
  let t := honestTrace H L i
  have hfmt := honest_format pay valid H s i hlive hverd
  have hpub_len : (publicBytes pay.data pay.envelope).length = 2037 :=
    (Exchange.Strict.Run.sizes pay.data pay.envelope).2
  have hlu_slot : ∀ (sl : Fin 245) (ha : slotActive st sl = true),
      t.lookup (Wire.keyAt L (.inr (i, sl))) = some (replies L i sl) := by
    intro sl ha
    have hmem : Wire.keyAt L (.inr (i, sl)) ∈ honestKeys L i := by
      rw [← honestKeys_slotPos L i sl ha]; exact List.getElem_mem _
    rw [honestTrace_lookup H L i hmem]
    exact congrArg some (active_slot_key_and_reply pay valid H s i hlive hverd sl ha).2.2.symm
  have hlu_readAt : ∀ (sl : Fin 245) (tail : Bytes)
      (hop : operation st sl.val = .readAt tail) (par : Fin 245),
      parentAt st sl.val = par.val →
      t.lookup (octets (replies L i par) ++ tail) = some (replies L i sl) := by
    intro sl tail hop par hpar
    have ha : slotActive st sl = true := by unfold slotActive; rw [hop]
    have hsh := transcript_key_shape pay valid H s i hlive hverd sl ha
    dsimp only at hsh; rw [hop] at hsh
    obtain ⟨_, hk, _, _⟩ := hsh
    have hpe : (⟨parentAt st sl.val, (backwards st sl.val (by intro h0; rw [h0] at hop; cases hop)).trans sl.isLt⟩ : Fin 245) = par :=
      Fin.ext hpar
    rw [hpe] at hk
    rw [← hk]
    exact hlu_slot sl ha
  have hroot0_sl : slice x 16 32 = octets (root L i 0) := by
    unfold slice x Wire.encode
    have h16 : Wire.headerBytes.length = 16 := by decide
    have h32 : (octets (root L i 0)).length = 32 := by simp [octets]
    simp only [List.append_assoc]
    rw [List.drop_left' h16, List.take_left' h32]
  have hact0 : slotActive st ⟨0, by decide⟩ = true := by unfold slotActive operation; rfl
  have hsh0 := transcript_key_shape pay valid H s i hlive hverd ⟨0, by decide⟩ hact0
  dsimp only at hsh0; rw [show operation st 0 = .start from rfl] at hsh0
  have hcopy0 := (honestRecorded_script_pos pay valid H s i hlive hverd hinj .copy 0 (by simp [arity])).2
  dsimp only [stageSlot] at hcopy0
  have hinit_key : header ++ publicBytes pay.data pay.envelope ++ slice x 16 32 =
      Wire.keyAt L (.inr (i, ⟨0, by decide⟩)) := by
    rw [hroot0_sl, hsh0.1]
  have hframe_eq := honest_frameBytes_eq pay valid H s i hlive hverd
  have hstep_gen : ∀ (r : ℕ) (hr : r ∈ Sequential.rows) (prev out : Digest) (sl : Fin 245)
      (hop : operation st sl.val = .absorb r),
      prev = replies L i ⟨parentAt st sl.val, (backwards st sl.val (by intro h0; rw [h0] at hop; cases hop)).trans sl.isLt⟩ →
      squeezeRow t st r (replies L i sl) = some out →
      step t (script log) x claims st prev r = some out := by
    intro r hr prev out sl hop hprev hsq
    obtain ⟨sl', hsl'_m, hop', hfb⟩ := hframe_eq r hr
    have hsl_eq : sl' = sl :=
      Fin.ext ((op_absorb_slot_val st sl'.isLt hop').trans (op_absorb_slot_val st sl.isLt hop).symm)
    subst hsl_eq
    have ha := producerSlots_sub_active st sl' (producerSlotList_isProducer st sl' hsl'_m)
    have hsh := transcript_key_shape pay valid H s i hlive hverd sl' ha
    dsimp only at hsh; rw [hop] at hsh
    obtain ⟨_, tag, n, hsh_r, ek, _⟩ := hsh
    have hsc := (honestRecorded_script_row pay valid H s i hlive hverd hinj r sl' hsl'_m hop).2.1
    have hkey_eq : octets prev ++ ([(0 : UInt8), (160 + r).toUInt8] ++ tag ++ le32 n ++ Online.body req W L i r n) =
        Wire.keyAt L (.inr (i, sl')) := by
      rw [hprev, ek]; simp only [List.append_assoc]; rfl
    exact step_of_parts t (script log) x claims st r prev (replies L i sl') out _
      (hfb tag n hsh_r) (hkey_eq ▸ hsc) (hkey_eq ▸ hlu_slot sl' ha) hsq
  refine parseProof_of_steps t (script log) x claims st (publicBytes pay.data pay.envelope)
    (replies L i) hpub_len hfmt (hinit_key ▸ hcopy0) (hinit_key ▸ hlu_slot ⟨0, by decide⟩ hact0)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- Rows 0..26
    intro m hm27
    refine hstep_gen m (mem_rows_lt27 hm27) _ _ ⟨1 + 3 * m, by omega⟩ (op_lo_absorb st hm27)
      (congrArg (replies L i) (Fin.ext (parent_lo_0 st hm27).symm)) ?_
    exact squeezeRow_triple_abs t st m _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      ⟨_, hlu_readAt ⟨2 + 3 * m, by omega⟩ [1] (op_lo_read1 st hm27) ⟨1 + 3 * m, by omega⟩ (parent_lo_1 st hm27)⟩
      (by simpa only [show 3 + 3 * m = 3 * (m + 1) by omega] using
        hlu_readAt ⟨3 + 3 * m, by omega⟩ [2] (op_lo_read2 st hm27) ⟨1 + 3 * m, by omega⟩ (parent_lo_2 st hm27))
  · -- Row 27
    refine hstep_gen 27 (by unfold Sequential.rows; simp) _ _ ⟨82, by decide⟩ (by unfold operation; simp)
      (congrArg (replies L i) (Fin.ext (by unfold parentAt beginAt; simp))) ?_
    refine squeezeRow_27_abs t st _ (replies L i ⟨131, by decide⟩) _ ?_ ?_ ?_
    · intro k n hn
      have hn16 : n < 16 := Nat.lt_of_le_of_lt hn (st.outside k).isLt
      let sl : Fin 245 := ⟨83 + 16 * k.val + n, by omega⟩
      have hl := hlu_readAt sl [1, k.val.toUInt8, n.toUInt8] (op_ood st (j := ⟨n, hn16⟩) hn)
        ⟨82, by decide⟩ (parent_ood st (by change 83 ≤ 83 + 16 * k.val + n; omega)
          (by change 83 + 16 * k.val + n ≤ 131; have := k.isLt; have := (st.outside k).isLt; omega))
      unfold presentHash; rw [hl]; rfl
    · exact hlu_readAt ⟨131, by decide⟩ (2 :: List.ofFn fun k => (st.outside k).val.toUInt8)
        (by unfold operation; simp) ⟨82, by decide⟩ (by unfold parentAt beginAt; simp)
    · have hact132 : slotActive st ⟨132, by decide⟩ = true := by unfold slotActive operation; simp
      have hsh132 := transcript_key_shape pay valid H s i hlive hverd ⟨132, by decide⟩ hact132
      dsimp only at hsh132; rw [show operation st 132 = .reseedAt from by unfold operation; simp] at hsh132
      obtain ⟨_, hk132, _, _⟩ := hsh132
      rw [show (⟨parentAt st 132, _⟩ : Fin 245) = ⟨131, by decide⟩ from Fin.ext (by unfold parentAt beginAt; simp)] at hk132
      rw [← hk132]
      exact hlu_slot ⟨132, by decide⟩ hact132
  · -- Row 30
    refine hstep_gen 30 (by unfold Sequential.rows; simp) _ _ ⟨133, by decide⟩ (by unfold operation; simp)
      (congrArg (replies L i) (Fin.ext (by unfold parentAt beginAt; simp))) ?_
    refine squeezeRow_30_abs t st _ _ ?_ ?_
    · intro k b
      let sl : Fin 245 := ⟨134 + 2 * k.val + b.val, by omega⟩
      have hl := hlu_readAt sl [1, (k.val + 1).toUInt8, b.val.toUInt8] (op_affine st)
        ⟨133, by decide⟩ (parent_affine st (by change 134 ≤ 134 + 2 * k.val + b.val; omega)
          (by change 134 + 2 * k.val + b.val ≤ 192; have := k.isLt; have := b.isLt; omega))
      unfold presentHash; rw [hl]; rfl
    · exact hlu_readAt ⟨192, by decide⟩ [2] (by unfold operation; simp) ⟨133, by decide⟩ (by unfold parentAt beginAt; simp)
  · -- Row 31
    refine hstep_gen 31 (by unfold Sequential.rows; simp) _ _ ⟨193, by decide⟩ (by unfold operation; simp [tripleAt])
      (congrArg (replies L i) (Fin.ext (by unfold parentAt middleAt; simp))) ?_
    exact squeezeRow_triple_abs t st 31 _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨_, hlu_readAt ⟨194, by decide⟩ [1] (by unfold operation; simp [tripleAt]) ⟨193, by decide⟩ (by unfold parentAt middleAt; simp)⟩
      (hlu_readAt ⟨195, by decide⟩ [2] (by unfold operation; simp [tripleAt]) ⟨193, by decide⟩ (by unfold parentAt middleAt; simp))
  · -- Row 32
    refine hstep_gen 32 (by unfold Sequential.rows; simp) _ _ ⟨196, by decide⟩ (by unfold operation; simp [foldAt])
      (congrArg (replies L i) (Fin.ext (by unfold parentAt middleAt; simp))) ?_
    exact squeezeRow_fold_abs t st 32 _ _ (.inl rfl)
      ⟨_, hlu_readAt ⟨197, by decide⟩ [1, 0] (by unfold operation; simp [foldAt]) ⟨196, by decide⟩ (by unfold parentAt middleAt; simp)⟩
      ⟨_, hlu_readAt ⟨198, by decide⟩ [1, 1] (by unfold operation; simp [foldAt]) ⟨196, by decide⟩ (by unfold parentAt middleAt; simp)⟩
      (hlu_readAt ⟨199, by decide⟩ [2] (by unfold operation; simp [foldAt]) ⟨196, by decide⟩ (by unfold parentAt middleAt; simp))
  · -- Row 33
    refine hstep_gen 33 (by unfold Sequential.rows; simp) _ _ ⟨200, by decide⟩ (by unfold operation; simp [foldAt])
      (congrArg (replies L i) (Fin.ext (by unfold parentAt middleAt; simp))) ?_
    exact squeezeRow_fold_abs t st 33 _ _ (.inr rfl)
      ⟨_, hlu_readAt ⟨201, by decide⟩ [1, 0] (by unfold operation; simp [foldAt]) ⟨200, by decide⟩ (by unfold parentAt middleAt; simp)⟩
      ⟨_, hlu_readAt ⟨202, by decide⟩ [1, 1] (by unfold operation; simp [foldAt]) ⟨200, by decide⟩ (by unfold parentAt middleAt; simp)⟩
      (hlu_readAt ⟨203, by decide⟩ [2] (by unfold operation; simp [foldAt]) ⟨200, by decide⟩ (by unfold parentAt middleAt; simp))
  · -- Row 34
    refine hstep_gen 34 (by unfold Sequential.rows; simp) _ _ ⟨204, by decide⟩ (by unfold operation; simp)
      (congrArg (replies L i) (Fin.ext (by unfold parentAt endAt; simp))) ?_
    refine squeezeRow_34_abs t st (replies L i) ?_ ?_
    · intro base hbase
      have hsc := st.scan.isLt
      exact ⟨_, hlu_readAt ⟨205 + 2 * base, by omega⟩ [1] (op_scan1 st (by omega))
        ⟨204 + 2 * base, by omega⟩ (by rw [parent_scan st (by show 205 ≤ 205 + 2 * base; omega) (by show 205 + 2 * base < 221; omega)]; show 204 + 2 * ((205 + 2 * base - 205) / 2) = 204 + 2 * base; omega)⟩
    · intro base hbase
      have hsc := st.scan.isLt
      exact hlu_readAt ⟨206 + 2 * base, by omega⟩ [2] (op_scan2 st (by omega))
        ⟨204 + 2 * base, by omega⟩ (by rw [parent_scan st (by show 205 ≤ 206 + 2 * base; omega) (by show 206 + 2 * base < 221; omega)]; show 204 + 2 * ((206 + 2 * base - 205) / 2) = 204 + 2 * base; omega)
  · -- Row 35
    refine hstep_gen 35 (by unfold Sequential.rows; simp) _ _ ⟨221, by decide⟩ (by unfold operation; simp [tripleAt])
      (congrArg (replies L i) (Fin.ext (by unfold parentAt endAt; simp))) ?_
    exact squeezeRow_triple_abs t st 35 _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨_, hlu_readAt ⟨222, by decide⟩ [1] (by unfold operation; simp [tripleAt]) ⟨221, by decide⟩ (by unfold parentAt endAt; simp)⟩
      (hlu_readAt ⟨223, by decide⟩ [2] (by unfold operation; simp [tripleAt]) ⟨221, by decide⟩ (by unfold parentAt endAt; simp))
  · -- Rows 49..55
    intro m hm7
    refine hstep_gen (49 + m) (mem_rows_final hm7) _ _ ⟨224 + 3 * m, by omega⟩ (op_final_absorb st m)
      (congrArg (replies L i) (Fin.ext (parent_final_0 st m).symm)) ?_
    exact squeezeRow_triple_abs t st (49 + m) _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      ⟨_, hlu_readAt ⟨225 + 3 * m, by omega⟩ [1] (op_final_read1 st m) ⟨224 + 3 * m, by omega⟩ (parent_final_1 st m)⟩
      (by simpa only [show 226 + 3 * m = 223 + 3 * (m + 1) by omega] using
        hlu_readAt ⟨226 + 3 * m, by omega⟩ [2] (op_final_read2 st m) ⟨224 + 3 * m, by omega⟩ (parent_final_2 st m))

end V2.Complete9.HonestNK
