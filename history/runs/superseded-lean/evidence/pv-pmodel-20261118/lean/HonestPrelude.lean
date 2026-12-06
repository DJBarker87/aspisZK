import Provenance

/- Authored mathematical program at aee17fea8c4; not emitted Lean.
   Remaining balancing / encoder arithmetic is the explicit function Encoder.
   No OS, nonce-filesystem, arithmetic or source-refinement theorem is assumed. -/
set_option autoImplicit false
noncomputable section
namespace PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR (Public)
open AspisRR.Repaired AspisRR.Fixed
open PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable
abbrev Hash := Bytes → State
abbrev Byte := Fin 256
abbrev PrivateTape := Fin 16 → State × State
/-- Per ATTEMPT: reserved public nonce, then up to sixteen OS fills of 64 bytes.
    A zero half rejects the entire fill; unused suffix remains in the finite tape.
    The public nonce is an input in PE:382-405, not secret OS entropy there. -/
abbrev Coins := State × PrivateTape
abbrev GeneratedCoins := Fin 16 → State × State × State
/-- Ideal finite uniform atom law; a definition, never a theorem about getrandom.
    Used conditional on a selected nonce for the 64-byte entry point. -/
def coinLaw (_ : PrivateTape) : ℚ := 1 / (Fintype.card PrivateTape : ℚ)
/-- For PE:347-370 each fill is 96 bytes (nonce, root, salt seed). -/
def generatedCoinLaw (_ : GeneratedCoins) : ℚ := 1 / (Fintype.card GeneratedCoins : ℚ)

def nonzero (s : State) : Prop := ∃ i, s i ≠ 0
structure Secrets where
  nonce : State
  root : State
  saltSeed : State
/-- OS errors are an explicit independent boundary: false means fill failed.
    No law is asserted for availability. No fill occurs after first success. -/
def entropy (nonce : State) (t : PrivateTape) (available : Fin 16 → Bool) :
    List (Fin 16) → Except Bool Secrets
  | [] => .error false
  | i :: is => if !available i then .error true else
      if nonzero (t i).1 ∧ nonzero (t i).2 then
        .ok ⟨nonce,(t i).1,(t i).2⟩ else entropy nonce t available is

def getSecrets (c : Coins) (available : Fin 16 → Bool) : Except Bool Secrets :=
  if nonzero c.1 then entropy c.1 c.2 available (List.finRange 16) else .error false

/-- PE:347-370 alternative entry point: all three words redrawn together.
    Exactly one 96-byte fill per visited index; repeated-zero and OS errors differ. -/
def generatedEntropy (t : GeneratedCoins) (available : Fin 16 → Bool) :
    List (Fin 16) → Except Bool Secrets
  | [] => .error false
  | i :: is => if !available i then .error true else
      if nonzero (t i).1 ∧ nonzero (t i).2.1 ∧ nonzero (t i).2.2 then
        .ok ⟨(t i).1,(t i).2.1,(t i).2.2⟩ else generatedEntropy t available is

def generate (t : GeneratedCoins) (available : Fin 16 → Bool) : Except Bool Secrets :=
  generatedEntropy t available (List.finRange 16)

/-- New grammar required by mirrored-file owners. Constructors retain exact
    operands; no arbitrary byte-address callback is supplied by the caller. -/
inductive ExtraFrame where
  | statement (pub : Bytes)
  | precommit (pub : Bytes) (variant : Byte) (digest nonce : State)
  | maskSeed (binding digest nonce root : State)
  | sourceSeed (binding digest nonce root : State)
  | attemptBinding (binding digest nonce : State)
  | dSeed (attemptBinding sourceSeed : State)
  | expand (source : Bool) (seed : State) (counter : Nat)
  | salt (attemptBinding nonce : State) (tag : Byte) (index : Nat) (seed : State)

/-- ASCII domains and fixed little-endian encodings, not abstract separators. -/
def ascii (s : String) : Bytes := s.toUTF8.toList.map (fun b => ⟨b.toNat % 256, Nat.mod_lt _ (by omega)⟩)
def le (n k : Nat) : Bytes := (List.range k).map fun i => ⟨n / 256^i % 256, Nat.mod_lt _ (by omega)⟩
def descriptor : Bytes := ascii "profile=pool-v1-tag73;generators=H26,G27,D28;factorD=0;rows=1024;c1=16;selected=28;theta=29;queries=16;first-cap=203"
def ExtraFrame.address : ExtraFrame → Bytes
  | .statement p => p
  | .precommit p v d n => ascii "UNPROVED:R1:P3:PRIVATE-ATTEMPT" ++ p ++ [v] ++ contextBytes d n
  | .maskSeed b d n r => ascii "aspis:state-only:private-mask-seed:v1" ++ bytes b ++ contextBytes d n ++ bytes r
  | .sourceSeed b d n r => ascii "aspis:state-only:pool-v1:source-seed:v1" ++ bytes b ++ contextBytes d n ++ bytes r
  | .attemptBinding b d n => ascii "aspis:state-only:pool-v1:private-attempt-binding:v1" ++ bytes b ++ contextBytes d n ++ descriptor
  | .dSeed a s => ascii "aspis:state-only:pool-v1:zero-factor-d-seed:v1" ++ bytes a ++ bytes s
  | .expand source s c => ascii (if source then "aspis:state-only:profile21:source-expand:v1" else "aspis:state-only:private-mask-expand:v1") ++ bytes s ++ le c 8
  | .salt a n tag i s => ascii "aspis:state-only:private-leaf-salt:v1" ++ bytes a ++ bytes n ++ [tag] ++ le i 4 ++ bytes s

def answer (H : Hash) (f : ExtraFrame) : State := H f.address
abbrev Trace := List ExtraFrame
/-- Received answers are computed at the read, even when the address repeats. -/
def reads (H : Hash) (fs : Trace) : List (Bytes × State) := fs.map fun f => (f.address, answer H f)
def HashSound (H : Hash) (rs : List (Bytes × State)) : Prop := ∀ av ∈ rs, av.2 = H av.1

theorem reads_hash (H : Hash) (fs : Trace) : HashSound H (reads H fs) := by
  rintro av h
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp h
  rfl

structure Cursor where
  counter : Nat
  block : State
  word : Nat

def initial : Cursor := ⟨0,fun _ => 0,8⟩
def byteAt (b : State) (i : Nat) : Nat := (b ⟨i % 32, Nat.mod_lt _ (by omega)⟩).val
def littleWord (b : State) (w : Nat) : Nat :=
  byteAt b (4*w) + 256 * byteAt b (4*w+1) + 65536 * byteAt b (4*w+2) + 16777216 * byteAt b (4*w+3)
/-- Modulo 2^31 is exactly u32 & 0x7fff_ffff; the top bit is discarded. -/
def candidate (b : State) (w : Nat) : Nat := littleWord b w % 2^31
def modulus : Nat := 2147483647

def next (H : Hash) (source : Bool) (seed : State) (s : Cursor) : Nat × Cursor × Trace :=
  if s.word = 8 then
    let f := ExtraFrame.expand source seed s.counter
    let block := answer H f
    (candidate block 0, ⟨(s.counter+1) % 2^64,block,1⟩,[f])
  else (candidate s.block s.word, {s with word := s.word+1},[])

structure Sample where
  value : Option Nat
  cursor : Cursor
  trace : Trace

def sample (H : Hash) (source : Bool) (seed : State) : Nat → Cursor → Sample
  | 0, s => ⟨none,s,[]⟩
  | k+1, s =>
      let (v,t,es) := next H source seed s
      if v < modulus then ⟨some v,t,es⟩ else
        let r := sample H source seed k t
        ⟨r.value,r.cursor,es ++ r.trace⟩

/-- Independently describes every candidate rejected, including the last one. -/
def AllRejected (H : Hash) (source : Bool) (seed : State) : Nat → Cursor → Prop
  | 0, _ => True
  | k+1, s => let z := next H source seed s
      modulus ≤ z.1 ∧ AllRejected H source seed k z.2.1

theorem sample_exhausts (H : Hash) (source : Bool) (seed : State) (k : Nat) (s : Cursor) :
    (sample H source seed k s).value = none ↔ AllRejected H source seed k s := by
  induction k generalizing s with
  | zero => simp [sample,AllRejected]
  | succ k ih =>
    simp only [sample,AllRejected]
    split <;> simp_all [Nat.not_lt]

theorem sample_bound (H : Hash) (source : Bool) (seed : State) (k : Nat) (s : Cursor)
    (v : Nat) (hv : (sample H source seed k s).value = some v) : v < modulus := by
  induction k generalizing s with
  | zero => simp [sample] at hv
  | succ k ih =>
    simp only [sample] at hv
    split at hv
    · simp_all
    · exact ih _ hv

structure StreamResult where
  value : Option (List Nat)
  cursor : Cursor
  trace : Trace
/-- First failure stops the stream, retaining the final rejected prefix. -/
def stream (H : Hash) (source : Bool) (seed : State) : Nat → Cursor → StreamResult
  | 0,s => ⟨some [],s,[]⟩
  | n+1,s =>
      let a := sample H source seed 16 s
      match a.value with
      | none => ⟨none,a.cursor,a.trace⟩
      | some v =>
          let r := stream H source seed n a.cursor
          ⟨r.value.map (v :: ·),r.cursor,a.trace ++ r.trace⟩

/-- Some required sample exhausts: prior required samples must have succeeded.
    This is a reached-call predicate, not an existential over unused tape. -/
def RequiredExhaustion (H : Hash) (source : Bool) (seed : State) : Nat → Cursor → Prop
  | 0,_ => False
  | n+1,s => AllRejected H source seed 16 s ∨
      (∃ v, (sample H source seed 16 s).value = some v ∧
        RequiredExhaustion H source seed n (sample H source seed 16 s).cursor)

theorem stream_exhausts (H : Hash) (source : Bool) (seed : State) (n : Nat) (s : Cursor) :
    (stream H source seed n s).value = none ↔ RequiredExhaustion H source seed n s := by
  induction n generalizing s with
  | zero => simp [stream,RequiredExhaustion]
  | succ n ih =>
    simp only [stream,RequiredExhaustion]
    cases h : (sample H source seed 16 s).value with
    | none => simp [h, ← sample_exhausts, h]
    | some v => simp [h, ← sample_exhausts, h, ih]

theorem stream_bound (H : Hash) (source : Bool) (seed : State) (n : Nat) (s : Cursor)
    (vs : List Nat) (hv : (stream H source seed n s).value = some vs) :
    vs.length = n ∧ ∀ v ∈ vs, v < modulus := by
  induction n generalizing s vs with
  | zero =>
    have hz : [] = vs := by simpa [stream] using hv
    subst vs
    simp
  | succ n ih =>
    simp only [stream] at hv
    cases h : (sample H source seed 16 s).value with
    | none => simp [h] at hv
    | some v =>
      simp only [h] at hv
      cases ht : (stream H source seed n (sample H source seed 16 s).cursor).value with
      | none => simp [ht] at hv
      | some ws =>
        have eq : v :: ws = vs := by simpa [ht] using hv
        subst vs
        obtain ⟨hl,hb⟩ := ih _ _ ht
        exact ⟨by simp [hl],by simpa using And.intro (sample_bound H source seed 16 s v h) hb⟩

/-- Explicit reservation boundary. None means duplicate refusal. The successful store boundary is atomic.
    The state returned even on later sampling failure retains the reservation.
    This is not a model of filesystem crash durability or its separate SHA. -/
abbrev Store := List (State × State)
def reserve (digest nonce : State) (store : Store) : Option Store :=
  if ∃ old ∈ store, old.2 = nonce then none else some (store ++ [(digest,nonce)])

structure Statement where
  pub : Public
  variant : Byte
abbrev Witness := Bytes
structure MaskWords where
  raw : List Nat
/-- Raw draw order: 3803 trace, 10240 mask-only, 4096 G, 3236 H1 padding.
    The 34 overwritten coordinates remain present in these inputs. -/
def MaskWords.trace (m : MaskWords) := m.raw.take 3803
def MaskWords.columns (m : MaskWords) := (m.raw.drop 3803).take 10240
def MaskWords.g (m : MaskWords) := (m.raw.drop 14043).take 4096
def MaskWords.padding (m : MaskWords) := m.raw.drop 18139
/-- Explicit remaining arithmetic function: balance/trace application, canonical
    column conversion and encoding, in C1 physical order 0..25,D (S:138-150).
    No correctness property of this function is an input hypothesis. -/
abbrev Encoder := Witness → MaskWords → List Nat → (Nat → Bytes)

structure Ready where
  payload : Nat → Bytes
  c1Salt : Nat → State
  c2Salt : Nat → State
  maskWords : List Nat
  dWords : List Nat

inductive Rejection where
  | entropyOS | entropyZero | reservation | maskExhausted | dExhausted
  deriving DecidableEq
inductive Outcome where
  | Rejected (why : Rejection)
  | Accepted (data : Ready)
structure Result where
  outcome : Outcome
  store : Store
  trace : Trace

structure Context where
  digest : State
  binding : State
  nonce : State

def maskFrame (c : Context) (r : State) := ExtraFrame.maskSeed c.binding c.digest c.nonce r
def sourceFrame (c : Context) (r : State) := ExtraFrame.sourceSeed c.binding c.digest c.nonce r
def bindingFrame (c : Context) := ExtraFrame.attemptBinding c.binding c.digest c.nonce

def saltFrame (H : Hash) (c : Context) (s : State) (tag : Byte) (i : Nat) : ExtraFrame :=
  .salt (answer H (bindingFrame c)) c.nonce tag i s
/-- Each iteration includes the redundant attempt-binding digest. -/
def saltTrace (H : Hash) (c : Context) (s : State) (tag : Byte) : Trace :=
  (List.range (2^18)).flatMap fun i => [bindingFrame c,saltFrame H c s tag i]

def material (H : Hash) (enc : Encoder) (w : Witness) (c : Context)
    (s : Secrets) (store : Store) : Result :=
  let mf := maskFrame c s.root
  let m := stream H false (answer H mf) 21375 initial
  match m.value with
  | none => ⟨.Rejected .maskExhausted,store,mf :: m.trace⟩
  | some ms =>
    let sf := sourceFrame c s.root
    let af := bindingFrame c
    let df := ExtraFrame.dSeed (answer H af) (answer H sf)
    let d := stream H true (answer H df) 4096 initial
    let before := mf :: m.trace ++ [sf,af,df] ++ d.trace
    match d.value with
    | none => ⟨.Rejected .dExhausted,store,before⟩
    | some ds =>
      let salts := saltTrace H c s.saltSeed 0x71 ++ saltTrace H c s.saltSeed 0xf1
      ⟨.Accepted ⟨enc w ⟨ms⟩ ds,
        (fun i => answer H (saltFrame H c s.saltSeed 0x71 i)),
        (fun i => answer H (saltFrame H c s.saltSeed 0xf1 i)),ms,ds⟩,
        store,before ++ salts⟩

/-- Exact list equation, retains short-circuit errors and rejected suffix. -/
theorem material_events (H : Hash) (enc : Encoder) (w : Witness) (c : Context)
    (s : Secrets) (store : Store) :
    (material H enc w c s store).trace =
      let mf := maskFrame c s.root
      let m := stream H false (answer H mf) 21375 initial
      mf :: m.trace ++ (match m.value with
      | none => []
      | some _ =>
        let sf := sourceFrame c s.root
        let af := bindingFrame c
        let df := ExtraFrame.dSeed (answer H af) (answer H sf)
        let d := stream H true (answer H df) 4096 initial
        [sf,af,df] ++ d.trace ++ (match d.value with
          | none => []
          | some _ => saltTrace H c s.saltSeed 0x71 ++ saltTrace H c s.saltSeed 0xf1)) := by
  unfold material
  dsimp only
  split
  · simp
  · split <;> simp [List.append_assoc]

/-- Failure predicate refers to actually reached required samples. -/
def MaterialExhaustion (H : Hash) (c : Context) (s : Secrets) : Prop :=
  RequiredExhaustion H false (answer H (maskFrame c s.root)) 21375 initial ∨
  (∃ ms, (stream H false (answer H (maskFrame c s.root)) 21375 initial).value = some ms ∧
    RequiredExhaustion H true
      (answer H (.dSeed (answer H (bindingFrame c)) (answer H (sourceFrame c s.root)))) 4096 initial)

def samplingFailed : Outcome → Prop
  | .Rejected .maskExhausted | .Rejected .dExhausted => True
  | _ => False

theorem material_exhausts (H : Hash) (enc : Encoder) (w : Witness) (c : Context)
    (s : Secrets) (store : Store) :
    samplingFailed (material H enc w c s store).outcome ↔ MaterialExhaustion H c s := by
  simp only [material,MaterialExhaustion, ← stream_exhausts]
  split
  · simp_all [samplingFailed]
  · split <;> simp_all [samplingFailed]

theorem material_bound (H : Hash) (enc : Encoder) (w : Witness) (c : Context)
    (s : Secrets) (store : Store) (r : Ready)
    (hr : (material H enc w c s store).outcome = .Accepted r) :
    (∀ v ∈ r.maskWords, v < modulus) ∧ (∀ v ∈ r.dWords, v < modulus) := by
  unfold material at hr
  dsimp only at hr
  split at hr
  · contradiction
  · rename_i ms hm
    split at hr
    · contradiction
    · rename_i ds hd
      cases hr
      exact ⟨(stream_bound _ _ _ _ _ _ hm).2,(stream_bound _ _ _ _ _ _ hd).2⟩

def prelude (st : Statement) (w : Witness) (c : Coins) (H : Hash) (enc : Encoder)
    (available : Fin 16 → Bool) (store : Store) : Result :=
  match getSecrets c available with
  | .error os => ⟨.Rejected (if os then .entropyOS else .entropyZero),store,[]⟩
  | .ok s =>
    let pf := ExtraFrame.statement st.pub.pubBytes
    let digest := answer H pf
    let bf := ExtraFrame.precommit st.pub.pubBytes st.variant digest s.nonce
    let ctx : Context := ⟨digest,answer H bf,s.nonce⟩
    match reserve digest s.nonce store with
    | none => ⟨.Rejected .reservation,store,[pf,bf]⟩
    | some nextStore =>
      let r := material H enc w ctx s nextStore
      {r with trace := [pf,bf] ++ r.trace}

/-- This is one attempt's prelude only; the final parser-facing honestProof
    and bounded retry loop are slice 7/8 obligations, not aliases of Ready. -/
def RequiredPreludeExhaustion (st : Statement) (c : Coins) (H : Hash)
    (available : Fin 16 → Bool) (store : Store) : Prop :=
  ∃ s, getSecrets c available = .ok s ∧
    ∃ ns, reserve (H st.pub.pubBytes) s.nonce store = some ns ∧
      MaterialExhaustion H
        ⟨H st.pub.pubBytes,answer H (.precommit st.pub.pubBytes st.variant (H st.pub.pubBytes) s.nonce),s.nonce⟩ s

theorem prelude_exhausts (st : Statement) (w : Witness) (c : Coins) (H : Hash)
    (enc : Encoder) (available : Fin 16 → Bool) (store : Store) :
    samplingFailed (prelude st w c H enc available store).outcome ↔
      RequiredPreludeExhaustion st c H available store := by
  unfold prelude RequiredPreludeExhaustion
  cases hs : getSecrets c available with
  | error os => cases os <;> simp [samplingFailed]
  | ok s =>
    simp only [Except.ok.injEq, exists_eq_left]
    cases hn : reserve (answer H (.statement st.pub.pubBytes)) s.nonce store with
    | none =>
      change reserve (H st.pub.pubBytes) s.nonce store = none at hn
      simp [samplingFailed,hn]
    | some ns =>
      change reserve (H st.pub.pubBytes) s.nonce store = some ns at hn
      simpa [answer,ExtraFrame.address,hn] using material_exhausts H enc w
        ⟨H st.pub.pubBytes,answer H (.precommit st.pub.pubBytes st.variant (H st.pub.pubBytes) s.nonce),s.nonce⟩ s ns

theorem prelude_bound (st : Statement) (w : Witness) (c : Coins) (H : Hash)
    (enc : Encoder) (available : Fin 16 → Bool) (store : Store) (r : Ready)
    (hr : (prelude st w c H enc available store).outcome = .Accepted r) :
    (∀ v ∈ r.maskWords, v < modulus) ∧ (∀ v ∈ r.dWords, v < modulus) := by
  unfold prelude at hr
  split at hr
  · contradiction
  · dsimp only at hr
    split at hr
    · contradiction
    · exact material_bound _ _ _ _ _ _ _ hr

/-- Exact reached prefix equation, including failures before reservation. -/
theorem prelude_events (st : Statement) (w : Witness) (c : Coins) (H : Hash)
    (enc : Encoder) (available : Fin 16 → Bool) (store : Store) :
    (prelude st w c H enc available store).trace =
      match getSecrets c available with
      | .error _ => []
      | .ok s =>
        let pf := ExtraFrame.statement st.pub.pubBytes
        let bf := ExtraFrame.precommit st.pub.pubBytes st.variant (answer H pf) s.nonce
        [pf,bf] ++ (match reserve (answer H pf) s.nonce store with
          | none => []
          | some ns => (material H enc w ⟨answer H pf,answer H bf,s.nonce⟩ s ns).trace) := by
  unfold prelude
  split
  · rfl
  · dsimp only
    split <;> simp

#print axioms prelude_bound
#print axioms prelude_events
#print axioms reads_hash
#print axioms sample_exhausts
#print axioms sample_bound
#print axioms stream_exhausts
#print axioms stream_bound
#print axioms material_events
#print axioms material_exhausts
#print axioms material_bound
#print axioms prelude_exhausts
end PVSim.Prelude
end
