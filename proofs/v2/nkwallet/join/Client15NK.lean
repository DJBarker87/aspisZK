import nkwallet.join.Client14NK
noncomputable section
namespace V2.Coupling.NK.Fifteen.Client
open Aeneas Aeneas.Std AspisV2Prover f5w24_prover alloc.vec
open ZK3.Campaign.Seeded
open Sound.RO Sound.RO.Exchange ZK3 ZK3.Campaign.Seeded.Online R3 Fourteen Fourteen.Worker
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

-- The adapter maps the new translation's return types into the pinned prover types.
-- Quantify over the Rust argument type and the type of the successful return.
variable {I A B : Type}
def column (u : InputPair) (c : Fin 27) :=
  if hc : c.val < 24 then u.trace.state.val[c.val]'(by rw [u.trace.state.property]; exact hc)
  else u.trace.aux.val[c.val-24]'(by rw [u.trace.aux.property]; change _ < 3; omega)

def build (call : A → Result B) (args : I → A) (decode : B → Option InputPair)
    (publicData : I → Wire.PublicPayment) (input : I → InputPair)
    (rows : I → R3.Witness.Rows) : Prop :=
  ∀ j, (∃ ret, call (args j) = .ok ret ∧ decode ret = some (input j)) ∧
    (∃ v, (input j).pub.encode_public_bytes = .ok (.Ok v) ∧
      ProverRefine2.bytes v.val = List.ofFn (Wire.statement (publicData j)).bytes.bytes) ∧
    ∀ c, (column (input j) c).val.length = 1024 ∧
      ∀ r : Fin 1024, ∃ x, (column (input j) c).val[r.val]? = some x ∧
        x.val < 2147483647 ∧ (x.val : Sound.M) = rows j c r

def requestsNK {I : Type} (pub : I → Wire.PublicPayment) (arith : I → Online.Arithmetic) (j : I) :
    Online.Request :=
  ⟨(Wire.statement (pub j)).bytes, arith j⟩

theorem digest {call : A → Result B} {args : I → A} {decode : B → Option InputPair}
    {pub input rows} (builder : build call args decode pub input rows)
    (H : MultiRho3.Hash) (req : I → Online.Request)
    (hpub : ∀ j, (req j).publicInput = (Wire.statement (pub j)).bytes) (i : I) :
    ∃ v, (input i).pub.encode_public_bytes = .ok (.Ok v) ∧
      H (ProverRefine2.bytes v.val) = Adaptive.digestAt H req i := by
  obtain ⟨v, h, e⟩ := (builder i).2.1
  exact ⟨v, h, by rw [e, Adaptive.digestAt, hpub i]⟩

-- Instantiate once per phase. The argument encoder fixes the job, salt,
-- coefficient packing and the half-open interval in units.
def ranges (p : Phase) (job : I → Buffer)
    (args : I → ℕ → ℕ → A) (call : A → Result B)
    (unpack : B → Option (Fin (width p) → UInt8)) : Prop :=
  ∀ j, ∀ k : Fin (count p), ∃ b part,
    call (args j (k.val * chunk p) ((k.val+1) * chunk p)) = .ok b ∧
    unpack b = some part ∧ ∀ l i, k.val * chunk p * stride p + l.val = i.val →
      part l = job j i

def sweepOf {p : Phase} {job : I → Buffer} {args : I → ℕ → ℕ → A}
    {call : A → Result B} {unpack} (hr : ranges p job args call unpack) (j : I) : Sweep p :=
  ⟨job j,fun k => (hr j k).choose_spec.choose,
    fun k => (hr j k).choose_spec.choose_spec.2.2⟩

variable (H : MultiRho3.Hash) (u : I → InputPair) (lo hi : SharedLoPoints)
abbrev Disk := List Bytes
abbrev Jobs (I : Type) := I → Digest → Disk → Fin 8 → Session

def parallel (args : I → Digest → Disk → Fin 8 → Plan → A) (call : A → Result B)
    (decode : B → Retry5.NK.Trial) (jobs : Jobs I) : Prop :=
  ∀ j s file i,
    (∀ plan, ∃ b, call (args j s file i plan) = .ok b ∧
      decode b = Worker.run plan (jobs j s file i)) ∧
    serial (jobs j s file i) = trial H (u j).pub (u j).trace s lo hi i

def workers {args : I → Digest → Disk → Fin 8 → Plan → A} {call : A → Result B}
    {decode jobs} (h : parallel H u lo hi args call decode jobs)
    (plans : I → Digest → Disk → PMF (Fin 8 → Plan)) : Adaptive.Pool H u lo hi :=
  ⟨jobs,plans,fun j s file i => (h j s file i).2⟩

def reserve (disk : Disk) (k : Key) : Bool × Disk × List Bytes :=
  if has disk k then (false,disk,[]) else
    (true,disk ++ [record80 H disk.length k],[payload disk.length k])

-- Successful exclusive store access. The boolean distinguishes fresh and
-- duplicate reservations. The final list records inputs to the checksum.
def reservation (args : Disk → Key → A) (call : A → Result B)
    (decode : B → Bool × Disk × List Bytes) (valid : Disk → Prop) : Prop :=
  valid [] ∧ ∀ d, valid d → ∀ k, ∃ b, call (args d k) = .ok b ∧
    decode b = reserve H d k ∧ valid (decode b).2.1

def execute (op : Disk → Key → Result (Bool × Disk × List Bytes)) :
    (n : ℕ) → (Fin n → Step) → Disk → Result Receipt
  | 0,_,d => .ok ⟨exhausted,d,[]⟩
  | n+1,x,d => do
    let info ← op d (x 0).key
    let d' := info.2.1
    let reads := info.2.2
    if info.1 then
      let z ← match Retry5.NK.classify (item (x 0)) with
        | .inl _ => execute op n (Fin.tail x) d'
        | .inr o => Result.ok (Receipt.mk (o.getD exhausted) d' [])
      Result.ok {z with checksums := reads ++ z.checksums}
    else Result.ok ⟨refused,d',reads⟩

theorem reserved {args : Disk → Key → A} {call : A → Result B} {decode valid}
    (h : reservation H args call decode valid) (n : ℕ) (x : Fin n → Step) (d : Disk)
    (ok : valid d) :
    execute (fun file k => Std.bind (call (args file k)) (fun b => .ok (decode b))) n x d =
      .ok (reserveRun H n x d) := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,hb,hv,next⟩ := h.2 d ok (x 0).key
    rw [hv] at next
    rw [execute,hb,bind_ok,hv,reserveRun]
    unfold reserve at next ⊢
    by_cases dup : has d (x 0).key
    · simp only [dup,ite_true,bind_ok]; rfl
    simp only [dup,ite_false,bind_ok] at next ⊢
    cases e : Retry5.NK.classify (item (x 0)) with
    | inl => simp only [ite_true,ih _ _ next,bind_ok]; rfl
    | inr => simp only [bind_ok]; rfl

#print axioms digest
#print axioms sweepOf
#print axioms workers
#print axioms reserved
end V2.Coupling.NK.Fifteen.Client
