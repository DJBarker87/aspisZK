import ComposeArithmetic15P
import SerialSampler
import TapeCapacityS5
/- Pass 36 pivot port of lean/ComposeArithmetic17.lean (sha256 ead64b84b6bbc38a): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Sixth-pass sampler attachment. Fixed candidate tapes retain their unread
suffix. The attachment is received_fixed17 for an existing hash and
received_out17 for every arbitrary fixed tape of at most 2^64 answers. The
protocol uses 42690 and 8192 answers, covering exactly m*16 candidate words under the exact-tape ruling.
No candidate rejection or top-bit mismatch was found. material_rejections17
retains the distinct, short-circuit mask/d refusals; eval_read_local17 leaves
unread answers free. This is an item-1 handoff, permitted by the brief.

Next: item 2, decode the retained words into ConcreteSources.A and
LinkModelPivot.BIndependent in the audited layout, then attach aBalanced/bBalanced.
M/G/D keep all 1024 rows as free source cells, with the specification later
overwriting the dependent row. The trace side must sample successfully and
then discard its sixteen dependent draws; H1 samples only 809 free cells.
These decoding and discard obligations are not discharged here. Raw-word
balance (received_balanced17) is not balance for those source decoders.

No seven-parameter arithmetic instance, challengeOf, decodeRecords,
records_value or pass_instance is supplied. No real-shaped valid witness
with passing challenges is asserted. No universal correctness premise is
introduced. Arithmetic/environment terminal classification remains open;
only the two sampler exhaustion outcomes are attached. The four doubtful
composition obligations retain their previous status.
Out of scope: factor split/independence; carriers, leakage, alias;
publication coverage; packing; numeric bounds; Rust; existing-source edits. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace PTOP.ComposeArithmetic17P
variable (pivot : Fin 10 → Bool)
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open PVSim.Prelude PVSim.Causal

/-- The candidate test in the received program, including the discarded top bit. -/
theorem accept_word17 (w : SerialSampler.Word) :
    (SerialSampler.wordAccept w).map Fin.val =
      if w.val % 2^31 < modulus then some (w.val % 2^31) else none := by
  unfold SerialSampler.wordAccept
  rw [SerialSampler.low_bits]
  by_cases h : w.val % 2^31 < SerialSampler.p
  · simp only [dite_eq_left h, Option.map_some, ite_eq_left (show w.val % 2^31 < modulus from h)]
  · simp only [dite_eq_right h, Option.map_none, ite_eq_right (show ¬w.val % 2^31 < modulus from h)]

/-- Current item with r retries left; later items reset to sixteen retries. -/
def resume17 (H : Hash) (source : Bool) (seed : State) :
    Nat → Nat → Cursor → Option (List Nat)
  | 0, _, _ => some []
  | m+1, r, s =>
    let a := sample H source seed r s
    a.value.bind (fun v => (stream H source seed m a.cursor).value.map (v :: ·))

theorem stream_resume17 (H : Hash) (source : Bool) (seed : State)
    (m : Nat) (s : Cursor) :
    (stream H source seed m s).value = resume17 H source seed m 16 s := by
  cases m with
  | zero => rfl
  | succ m =>
    simp only [stream, resume17]
    cases (sample H source seed 16 s).value <;> rfl

theorem resume_step17 (H : Hash) (source : Bool) (seed : State)
    (m r : Nat) (s : Cursor) :
    resume17 H source seed (m+1) (r+1) s =
      if (next H source seed s).1 < modulus then
        (resume17 H source seed m 16 (next H source seed s).2.1).map
          ((next H source seed s).1 :: ·)
      else resume17 H source seed (m+1) r (next H source seed s).2.1 := by
  rw [resume17]
  simp only [sample]
  split
  · simp only [Option.bind_some]
    rw [← stream_resume17]
  · rfl

/-- Candidate-prefix agreement, one actual next operation per fixed-tape cell.
This relation includes the returned cursor, hence partial buffered blocks. -/
def Matches17 (H : Hash) (source : Bool) (seed : State) :
    (N : Nat) → (Fin N → SerialSampler.Word) → Cursor → Prop
  | 0, _, _ => True
  | N+1, t, s =>
    (next H source seed s).1 = (t 0).val % 2^31 ∧
      Matches17 H source seed N (Fin.tail t) (next H source seed s).2.1

/-- Erase only finite-index and field-bound proof data. -/
def listRun17 (N m r : Nat) (t : Fin N → SerialSampler.Word) : Option (List Nat) :=
  (SerialSampler.run SerialSampler.wordAccept 16 N t m r).map
    (fun z => List.ofFn (fun i => (z.1 i).val))

theorem listRun_step17 (N m r : Nat) (t : Fin (N+1) → SerialSampler.Word) :
    listRun17 (N+1) (m+1) (r+1) t =
      if (t 0).val % 2^31 < modulus then
        (listRun17 N m 16 (Fin.tail t)).map ((t 0).val % 2^31 :: ·)
      else listRun17 N (m+1) r (Fin.tail t) := by
  have hw := accept_word17 (t 0)
  by_cases h : (t 0).val % 2^31 < modulus
  · rw [ite_eq_left h]
    rw [ite_eq_left h] at hw
    cases ha : SerialSampler.wordAccept (t 0) with
    | none => simp [ha] at hw
    | some x =>
      have hx : x.val = (t 0).val % 2^31 := by simpa [ha] using hw
      simp only [listRun17, SerialSampler.run, ha,
        Option.map_map, Function.comp_def, List.ofFn_succ,
        Fin.cons_zero, Fin.cons_succ, hx]
  · rw [ite_eq_right h]
    rw [ite_eq_right h] at hw
    have ha : SerialSampler.wordAccept (t 0) = none := by
      cases he : SerialSampler.wordAccept (t 0) <;> simp_all
    simp only [listRun17, SerialSampler.run, ha, Option.map_map, Function.comp_def]

/-- Symbolic correspondence, including retry exhaustion. No concrete stream is
normalised. The bound prevents finite-tape exhaustion before a reached retry. -/
theorem resume_matches17 (H : Hash) (source : Bool) (seed : State)
    (N : Nat) (t : Fin N → SerialSampler.Word) (m r : Nat) (s : Cursor)
    (enough : m ≠ 0 → (m-1)*16+r ≤ N)
    (hmatch : Matches17 H source seed N t s) :
    resume17 H source seed m r s = listRun17 N m r t := by
  induction N generalizing m r s with
  | zero =>
    cases m with
    | zero => simp [resume17, listRun17, SerialSampler.run]
    | succ m =>
      cases r with
      | zero => simp [resume17, sample, listRun17, SerialSampler.run]
      | succ r => have hb := enough (by omega); omega
  | succ N ih =>
    cases m with
    | zero => simp [resume17, listRun17, SerialSampler.run]
    | succ m =>
      cases r with
      | zero => simp [resume17, sample, listRun17, SerialSampler.run]
      | succ r =>
        rcases hmatch with ⟨hc, ht⟩
        rw [resume_step17, listRun_step17, hc]
        split_ifs
        · rw [ih (Fin.tail t) m 16 _ (by
            intro hm
            have hb := enough (by omega)
            cases m with
            | zero => contradiction
            | succ m => simp only [Nat.add_sub_cancel, Nat.add_mul] at *; omega) ht]
        · exact ih (Fin.tail t) (m+1) r _ (by
            intro _
            have hb := enough (by omega)
            simpa using Nat.le_of_succ_le_succ hb) ht

/-- Counter-indexed received blocks; wrap is explicit, as in next. -/
def block17 (H : Hash) (source : Bool) (seed : State) (j : Nat) : State :=
  answer H (.expand source seed (j % 2^64))

/-- Cursor after exactly i candidate reads, including a partial final block. -/
def cursor17 (H : Hash) (source : Bool) (seed : State) (i : Nat) : Cursor :=
  ⟨((i+7)/8) % 2^64,
    if i = 0 then zero else block17 H source seed ((i-1)/8),
    if i % 8 = 0 then 8 else i % 8⟩

theorem cursor_initial17 (H : Hash) (source : Bool) (seed : State) :
    cursor17 H source seed 0 = initial := by rfl

theorem next_cursor17 (H : Hash) (source : Bool) (seed : State) (i : Nat) :
    (next H source seed (cursor17 H source seed i)).1 =
      candidate (block17 H source seed (i/8)) (i%8) ∧
    (next H source seed (cursor17 H source seed i)).2.1 =
      cursor17 H source seed (i+1) := by
  by_cases h0 : i % 8 = 0
  · have ha : (i+7)/8 = i/8 := by omega
    have hb : (i+1+7)/8 = i/8+1 := by omega
    have hc : (i+1-1)/8 = i/8 := by omega
    have hd : (i+1)%8 = 1 := by omega
    simp [cursor17, next, h0, ha, hb, hd, block17, Nat.add_mod]
  · have hi : i ≠ 0 := by omega
    have hw : i%8 ≠ 8 := by omega
    have ha : (i-1)/8 = i/8 := by omega
    by_cases h7 : i%8 = 7
    · have hb : (i+7)/8 = i/8+1 := by omega
      have hc : (i+1+7)/8 = i/8+1 := by omega
      have hd : (i+1)%8 = 0 := by omega
      simp [cursor17, next, hi, ha, h7, hb, hc, hd]
    · have hb : (i+7)/8 = i/8+1 := by omega
      have hc : (i+1+7)/8 = i/8+1 := by omega
      have hd : (i+1)%8 = i%8+1 := by omega
      have he : (i+1)%8 ≠ 0 := by omega
      simp [cursor17, next, h0, hi, hw, ha, hb, hc, hd]

/-- Little-endian word order at the single-answer boundary. -/
theorem answer_word17 (b : SerialSampler.Answer) (w : Fin 8) :
    (SerialSampler.answerWords b w).val = littleWord b w.val := by
  change (SerialSampler.digits 256 4
    (fun j : Fin 4 => b (finProdFinEquiv (w,j)))).val = _
  rw [SerialSampler.digits_little_endian, SerialSampler.digits_little_endian,
    SerialSampler.digits_little_endian, SerialSampler.digits_little_endian]
  have hb (q : Nat) (hq : q < 4) : 4*w.val+q < 32 := by omega
  simp only [Fin.tail, Fin.val_zero, Fin.val_succ, finProdFinEquiv,
    Equiv.coe_fn_mk, littleWord, byteAt]
  simp only [Nat.mod_eq_of_lt (hb 1 (by omega)), Nat.mod_eq_of_lt (hb 2 (by omega)),
    Nat.mod_eq_of_lt (hb 3 (by omega))]
  change (b ⟨0+4*w.val, by omega⟩).val + 256 *
    ((b ⟨1+4*w.val, by omega⟩).val + 256 *
    ((b ⟨2+4*w.val, by omega⟩).val + 256 *
    ((b ⟨3+4*w.val, by omega⟩).val + 256 * 0))) = _
  simp only [Nat.zero_add, Nat.add_comm 1 (4*w.val),
    Nat.add_comm 2 (4*w.val), Nat.add_comm 3 (4*w.val)]
  have hzero : 4*w.val < 32 := by omega
  simp only [Nat.mod_eq_of_lt hzero]
  ring

/-- Every candidate prefix starts at its actual partial-block cursor. -/
theorem matches_cursor17 (H : Hash) (source : Bool) (seed : State)
    (N : Nat) (t : Fin N → SerialSampler.Word) (i : Nat)
    (h : ∀ j : Fin N,
      candidate (block17 H source seed ((i+j.val)/8)) ((i+j.val)%8) =
        (t j).val % 2^31) :
    Matches17 H source seed N t (cursor17 H source seed i) := by
  induction N generalizing i with
  | zero => trivial
  | succ N ih =>
    constructor
    · rw [(next_cursor17 H source seed i).1]
      simpa using h 0
    · rw [(next_cursor17 H source seed i).2]
      apply ih (Fin.tail t) (i+1)
      intro j
      simpa only [Fin.tail, Fin.val_succ, Nat.add_assoc,
        Nat.add_comm 1 j.val] using h j.succ

/-- answerTapeEquiv preserves the order across adjacent answers as well. -/
theorem tape_word17 (n : Nat) (t : Fin n → SerialSampler.Answer)
    (j : Fin (8*n)) :
    (SerialSampler.answerTapeEquiv n t j).val =
      littleWord (t ⟨j.val/8, by omega⟩) (j.val%8) := by
  change (SerialSampler.answerWords (t ⟨j.val/8, by omega⟩)
    ⟨j.val%8, by omega⟩).val = _
  exact answer_word17 _ _

/-- Local agreement with a fixed answer tape. This constrains exactly the
counter-indexed answers, not witnesses, challenges or correctness of a run. -/
def Answers17 (H : Hash) (source : Bool) (seed : State) (n : Nat)
    (t : Fin n → SerialSampler.Answer) : Prop :=
  ∀ j : Fin n, block17 H source seed j.val = t j

theorem fixed_matches17 (H : Hash) (source : Bool) (seed : State)
    (n : Nat) (t : Fin n → SerialSampler.Answer)
    (h : Answers17 H source seed n t) :
    Matches17 H source seed (8*n) (SerialSampler.answerTapeEquiv n t) initial := by
  rw [← cursor_initial17 H source seed]
  apply matches_cursor17
  intro j
  simp only [Nat.zero_add]
  rw [tape_word17]
  exact congrArg (fun b => candidate b (j.val%8)) (h ⟨j.val/8, by omega⟩)

/-- The received sampler's value on a sufficiently long full fixed answer tape.
Both exhaustion and every unread suffix cell are retained by answerOut. -/
theorem received_fixed17 (H : Hash) (source : Bool) (seed : State)
    (m n : Nat) (t : Fin n → SerialSampler.Answer)
    (enough : m*16 ≤ 8*n) (h : Answers17 H source seed n t) :
    (eval H (ComposeArithmetic15P.receivedSampler15 source seed m)).2.value =
      (SerialSampler.answerOut 16 m n t).map
        (fun y => List.ofFn (fun i => (y i).val)) := by
  rw [ComposeArithmetic15P.receivedSampler_eval15, stream_resume17]
  rw [resume_matches17 H source seed (8*n) _ m 16 initial (by
    intro hm
    cases m with
    | zero => contradiction
    | succ m => simpa [Nat.add_mul] using enough) (fixed_matches17 H source seed n t h)]
  simp only [listRun17, SerialSampler.answerOut, SerialSampler.out, Option.map_map,
    Function.comp_def]

theorem received_none17 (H : Hash) (source : Bool) (seed : State)
    (m n : Nat) (t : Fin n → SerialSampler.Answer)
    (enough : m*16 ≤ 8*n) (h : Answers17 H source seed n t) :
    (eval H (ComposeArithmetic15P.receivedSampler15 source seed m)).2.value = none ↔
      SerialSampler.answerOut 16 m n t = none := by
  rw [received_fixed17 H source seed m n t enough h, Option.map_eq_none_iff]

/-- Little-endian counter injectivity below the actual u64 wrap boundary.
The argument is the local CarrierFacts digit argument, with new names. -/
theorem le_succ17 (n k : Nat) : le n (k+1) =
    ⟨n % 256, by omega⟩ :: le (n / 256) k := by
  simp [le, List.range_succ_eq_map, List.map_map, Nat.pow_succ,
    Nat.div_div_eq_div_mul, Nat.mul_comm]

theorem le_injective17 (k n m : Nat) (hn : n < 256^k) (hm : m < 256^k)
    (h : le n k = le m k) : n = m := by
  induction k generalizing n m with
  | zero => simp at hn hm; omega
  | succ k ih =>
    rw [le_succ17, le_succ17] at h
    have hd : n % 256 = m % 256 := congrArg Fin.val (List.cons.inj h).1
    have ht := (List.cons.inj h).2
    have hn' : n / 256 < 256^k := by
      apply (Nat.div_lt_iff_lt_mul (by omega)).2
      simpa [Nat.pow_succ, Nat.mul_comm] using hn
    have hm' : m / 256 < 256^k := by
      apply (Nat.div_lt_iff_lt_mul (by omega)).2
      simpa [Nat.pow_succ, Nat.mul_comm] using hm
    have hq := ih _ _ hn' hm' ht
    have a := Nat.div_add_mod n 256
    have b := Nat.div_add_mod m 256
    omega

theorem expand_injective17 (source : Bool) (seed : State) (n : Nat)
    (bound : n ≤ 2^64) : Function.Injective
      (fun j : Fin n => (ExtraFrame.expand source seed j.val).address) := by
  intro i j h
  apply Fin.ext
  apply le_injective17 8 i.val j.val
    (by have := i.isLt; norm_num at bound ⊢; omega)
    (by have := j.isLt; norm_num at bound ⊢; omega)
  simpa [ExtraFrame.address, List.append_assoc] using h

/-- An arbitrary fixed tape supplies the answers at distinct expansion asks.
The fallback never affects this stream; no input tape is restricted. -/
def tapeOracle17 (source : Bool) (seed : State) (n : Nat)
    (t : Fin n → SerialSampler.Answer) : Hash := fun a =>
  if h : ∃ j : Fin n, (ExtraFrame.expand source seed j.val).address = a
  then t (Classical.choose h) else zero

theorem tapeOracle_answers17 (source : Bool) (seed : State) (n : Nat)
    (t : Fin n → SerialSampler.Answer) (bound : n ≤ 2^64) :
    Answers17 (tapeOracle17 source seed n t) source seed n t := by
  intro j
  have hj : j.val < 2^64 := lt_of_lt_of_le j.isLt bound
  simp only [block17, Nat.mod_eq_of_lt hj, answer, tapeOracle17]
  have hex : ∃ i : Fin n, (ExtraFrame.expand source seed i.val).address =
      (ExtraFrame.expand source seed j.val).address := ⟨j,rfl⟩
  rw [dite_eq_left hex]
  exact congrArg t ((expand_injective17 source seed n bound) (Classical.choose_spec hex))

/-- Received execution for every fixed tape, not a postulated sampler model.
Counters cannot wrap on tapes in this domain. Unread suffix answers are free. -/
def receivedOut17 (source : Bool) (seed : State) (m n : Nat)
    (t : Fin n → SerialSampler.Answer) : Option (List Nat) :=
  (eval (tapeOracle17 source seed n t)
    (ComposeArithmetic15P.receivedSampler15 source seed m)).2.value

theorem received_out17 (source : Bool) (seed : State) (m n : Nat)
    (t : Fin n → SerialSampler.Answer) (enough : m*16 ≤ 8*n)
    (bound : n ≤ 2^64) :
    receivedOut17 source seed m n t =
      (SerialSampler.answerOut 16 m n t).map
        (fun y => List.ofFn (fun i => (y i).val)) :=
  received_fixed17 _ source seed m n t enough (tapeOracle_answers17 source seed n t bound)

/-- Both protocol streams, at their actual retained word counts. -/
theorem protocol_received17 (maskSeed dSeed : State) (nMask nD : Nat)
    (tMask : Fin nMask → SerialSampler.Answer) (tD : Fin nD → SerialSampler.Answer)
    (hMask : 21345*16 ≤ 8*nMask) (hD : 4096*16 ≤ 8*nD)
    (bMask : nMask ≤ 2^64) (bD : nD ≤ 2^64) :
    receivedOut17 false maskSeed 21345 nMask tMask =
      (SerialSampler.answerOut 16 21345 nMask tMask).map
        (fun y => List.ofFn (fun i => (y i).val)) ∧
    receivedOut17 true dSeed 4096 nD tD =
      (SerialSampler.answerOut 16 4096 nD tD).map
        (fun y => List.ofFn (fun i => (y i).val)) :=
  ⟨received_out17 _ _ _ _ _ hMask bMask, received_out17 _ _ _ _ _ hD bD⟩

theorem protocol_received_exhaustion17 (maskSeed dSeed : State) (nMask nD : Nat)
    (tMask : Fin nMask → SerialSampler.Answer) (tD : Fin nD → SerialSampler.Answer)
    (hMask : 21345*16 ≤ 8*nMask) (hD : 4096*16 ≤ 8*nD)
    (bMask : nMask ≤ 2^64) (bD : nD ≤ 2^64) :
    (receivedOut17 false maskSeed 21345 nMask tMask = none ∨
      receivedOut17 true dSeed 4096 nD tD = none) ↔
    SerialSampler.pairSampler (SerialSampler.answerOut 16 21345 nMask)
      (SerialSampler.answerOut 16 4096 nD) (tMask,tD) = none := by
  rw [received_out17 _ _ _ _ _ hMask bMask, received_out17 _ _ _ _ _ hD bD,
    Option.map_eq_none_iff, Option.map_eq_none_iff, SerialSampler.pair_none]

/-- The only representation erasure is injective at a fixed output length. -/
theorem output_injective17 (m : Nat) : Function.Injective
    (fun y : Fin m → SerialSampler.FieldValue => List.ofFn (fun i => (y i).val)) := by
  intro y z h
  funext i
  apply Fin.ext
  have he := congrArg (fun l : List Nat => l[i.val]?) h
  simpa using he

theorem received_some17 (source : Bool) (seed : State) (m n : Nat)
    (t : Fin n → SerialSampler.Answer) (enough : m*16 ≤ 8*n)
    (bound : n ≤ 2^64) (y : Fin m → SerialSampler.FieldValue) :
    receivedOut17 source seed m n t = some (List.ofFn (fun i => (y i).val)) ↔
      SerialSampler.answerOut 16 m n t = some y := by
  rw [received_out17 source seed m n t enough bound]
  cases h : SerialSampler.answerOut 16 m n t with
  | none => simp
  | some z =>
    simp only [Option.map_some, Option.some.injEq]
    exact (output_injective17 m).eq_iff

/-- Raw received-word fibres, before the audited coordinate decoder.
This is not aBalanced or bBalanced for the arithmetic source instance. -/
theorem received_balanced17 (source : Bool) (seed : State) (m n : Nat)
    (enough : m*16 ≤ 8*n) (bound : n ≤ 2^64)
    (y z : Fin m → SerialSampler.FieldValue) :
    Nat.card {t // receivedOut17 source seed m n t = some (List.ofFn (fun i => (y i).val))} =
      Nat.card {t // receivedOut17 source seed m n t = some (List.ofFn (fun i => (z i).val))} := by
  have hc (v : Fin m → SerialSampler.FieldValue) :
      Nat.card {t // receivedOut17 source seed m n t = some (List.ofFn (fun i => (v i).val))} =
        Nat.card {t // SerialSampler.answerOut 16 m n t = some v} := by
    apply Nat.card_congr
    exact { toFun := fun t => ⟨t.val, (received_some17 source seed m n t.val enough bound v).mp t.property⟩
            invFun := fun t => ⟨t.val, (received_some17 source seed m n t.val enough bound v).mpr t.property⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
  rw [hc y, hc z]
  exact SerialSampler.byte_answer_balanced 16 m n y z

def maskSeedOf17 (H : Hash) (c : Context) (s : Secrets) : State :=
  answer H (maskFrame c s.root)
def dSeedOf17 (H : Hash) (c : Context) (s : Secrets) : State :=
  answer H (.dSeed (answer H (bindingFrame c)) (answer H (sourceFrame c s.root)))

/-- Work at arbitrary lists before substituting the large fixed output lengths. -/
theorem material_stream_flags17 (H : Hash) (enc : Encoder) (w : Witness)
    (c : Context) (s : Secrets) (store : Store) :
    ((material H enc w c s store).outcome = .Rejected .maskExhausted ↔
      (stream H false (maskSeedOf17 H c s) 21345 initial).value = none) ∧
    ((material H enc w c s store).outcome = .Rejected .dExhausted ↔
      (stream H false (maskSeedOf17 H c s) 21345 initial).value.isSome ∧
        (stream H true (dSeedOf17 H c s) 4096 initial).value = none) := by
  unfold maskSeedOf17 dSeedOf17
  cases hm : (stream H false (answer H (maskFrame c s.root)) 21345 initial).value with
  | none => simp [material, hm]
  | some ms =>
    cases hd : (stream H true
      (answer H (.dSeed (answer H (bindingFrame c)) (answer H (sourceFrame c s.root))))
      4096 initial).value <;> simp [material, hm, hd]

/-- Refusal classification at the real material prelude. D exhaustion is reached
only after mask success; pairing the two model options retains the unread D tape
on mask failure, without claiming that the program reads it. -/
theorem material_rejections17 (H : Hash) (enc : Encoder) (w : Witness)
    (c : Context) (s : Secrets) (store : Store) (nMask nD : Nat)
    (tMask : Fin nMask → SerialSampler.Answer) (tD : Fin nD → SerialSampler.Answer)
    (hMask : 21345*16 ≤ 8*nMask) (hD : 4096*16 ≤ 8*nD)
    (aMask : Answers17 H false (maskSeedOf17 H c s) nMask tMask)
    (aD : Answers17 H true (dSeedOf17 H c s) nD tD) :
    ((material H enc w c s store).outcome = .Rejected .maskExhausted ↔
      SerialSampler.answerOut 16 21345 nMask tMask = none) ∧
    ((material H enc w c s store).outcome = .Rejected .dExhausted ↔
      (SerialSampler.answerOut 16 21345 nMask tMask).isSome ∧
        SerialSampler.answerOut 16 4096 nD tD = none) := by
  have hm := received_fixed17 H false (maskSeedOf17 H c s) 21345 nMask tMask hMask aMask
  have hd := received_fixed17 H true (dSeedOf17 H c s) 4096 nD tD hD aD
  simp only [ComposeArithmetic15P.receivedSampler_eval15] at hm hd
  simp only [maskSeedOf17, dSeedOf17] at hm hd
  have hf := material_stream_flags17 H enc w c s store
  unfold maskSeedOf17 dSeedOf17 at hf
  rw [hm, hd] at hf
  simpa only [Option.map_eq_none_iff, Option.isSome_map] using hf

/-- Unread oracle answers are unconstrained: agreement on the actual received
trace suffices to preserve both the result and the trace. This is a local read
condition, not an assumed all-oracle run-correctness property. -/
theorem eval_read_local17 {O : Type} (p : Program Bytes State O) (H H' : Hash)
    (agree : ∀ q ∈ (eval H p).1, H' q.1 = q.2) : eval H' p = eval H p := by
  induction p with
  | done o => rfl
  | ask a k ih =>
    have ha : H' a = H a := agree (a,H a) (by simp [eval])
    simp only [eval, ha]
    rw [ih (H a) (by
      intro q hq
      exact agree q (by simp only [eval, List.mem_cons]; exact Or.inr hq))]

/-- Convenient fixed tapes covering the worst-case candidate counts; the mask tape has its exact42690 positions. -/
theorem protocol_tape_sizes17 :
    21345*16 ≤ 8*42690 ∧ 4096*16 = 8*8192 ∧
      42690 ≤ 2^64 ∧ 8192 ≤ 2^64 :=
  ⟨TapeCapacityS5.mask_capacity, TapeCapacityS5.d_capacity, TapeCapacityS5.answer_bounds⟩

#print axioms accept_word17
#print axioms resume_matches17
#print axioms next_cursor17
#print axioms answer_word17
#print axioms received_fixed17
#print axioms tapeOracle_answers17
#print axioms protocol_received17
#print axioms protocol_received_exhaustion17
#print axioms received_balanced17
#print axioms material_stream_flags17
#print axioms material_rejections17
#print axioms protocol_tape_sizes17
#print axioms eval_read_local17
end PTOP.ComposeArithmetic17P
end
