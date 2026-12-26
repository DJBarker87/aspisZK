import ByteWord
import Shared

noncomputable section
namespace V2.KeysProof.R13.Identity
open V2.ZK3
open scoped Classical
set_option maxHeartbeats 500000

abbrev modulus := 2147483647
abbrev High := Fin 8 → Fin 2
def groupBytes : B32 ≃ (Fin 8 → Quad) :=
  (Equiv.arrowCongr (finProdFinEquiv (m := 8) (n := 4)).symm (Equiv.refl _)).trans
    (Equiv.curry _ _ _)

def decodeBlock : B32 ≃ High × Row modulus :=
  (groupBytes.trans (Equiv.piCongrRight fun _ => little.trans (unpack modulus))).trans
    (Equiv.arrowProdEquivProdArrow _ _ _)

theorem decodeWord (b : B32) (j : Fin 8) :
    (((decodeBlock b).2 j).map Fin.val).getD modulus =
      ((groupBytes b j 0).val + 256 * ((groupBytes b j 1).val +
        256 * ((groupBytes b j 2).val + 256 * (groupBytes b j 3).val))) % 2147483648 := by
  rw [← littleEndian]
  exact mask modulus (little (groupBytes b j))

abbrev Digests := B32 → Fin 10 → B32
abbrev Upper := B32 → Fin 10 → High

def splitOracle : Digests ≃ Upper × Oracle modulus :=
  let e : (Fin 10 → B32) ≃ (Fin 10 → High) × Stream modulus :=
    (Equiv.piCongrRight fun _ => decodeBlock).trans (Equiv.arrowProdEquivProdArrow _ _ _)
  (Equiv.piCongrRight fun _ => e).trans (Equiv.arrowProdEquivProdArrow _ _ _)

inductive Reader (V : Type) : ℕ → Type
  | stop {k} (out : PMF V) : Reader V k
  | ask {k} (s : B32) (ctr : Fin 10) (more : B32 → Reader V k) : Reader V (k+1)

variable {V : Type} {n q : Nat}

def read (o : Digests) : ∀ {k}, Reader V k → PMF V
  | _, .stop out => out
  | _, .ask s c f => read o (f (o s c))

def compile (h : Upper) : ∀ {k}, Reader V k → Observer modulus V k
  | _, .stop out => .stop out
  | _, .ask s c f => .ask s c fun r => compile h (f (decodeBlock.symm (h s c,r)))

theorem evalRead (o : Digests) (a : Reader V q) :
    eval (splitOracle o).2 (compile (splitOracle o).1 a) = read o a := by
  induction a with
  | stop => rfl
  | ask s c f ih =>
    have e : decodeBlock.symm ((splitOracle o).1 s c,(splitOracle o).2 s c) = o s c :=
      decodeBlock.symm_apply_apply _
    rw [compile, eval, e, ih, read]

def sample (a : Vector modulus n → Reader V q) (fallback : Digests → Seeds n → PMF V)
    (o : Digests) (s : Seeds n) : PMF V :=
  let t : Tape modulus n := (s,fun i => (decodeBlock (o (s i.1) i.2)).2)
  if h : Sufficient t then read o (a (material t h)) else fallback o s

theorem digestIdentity (a : Vector modulus n → Reader V q)
    (fallback : Digests → Seeds n → PMF V) :
    Close ((uniformOfFintype Digests).bind fun o =>
      (uniformOfFintype (Seeds n)).bind (sample a fallback o))
      ((uniformOfFintype Digests).bind fun o =>
        (uniformOfFintype (Vector modulus n)).bind fun x => read o (a x))
      (loss modulus n q) := by
  let u := fun h x => compile h (a x)
  let f := fun h r => fallback (splitOracle.symm (h,r))
  let A := fun z : Upper × Oracle modulus =>
    (uniformOfFintype (Seeds n)).bind (real (u z.1) (f z.1) z.2)
  let B := fun z : Upper × Oracle modulus =>
    (uniformOfFintype (Vector modulus n)).bind fun x => eval z.2 (u z.1 x)
  have left : ∀ o, (uniformOfFintype (Seeds n)).bind (sample a fallback o) = A (splitOracle o) := by
    intro o
    unfold A
    congr 1
    funext s
    simp only [sample,real,u,f,evalRead,Prod.mk.eta,Equiv.symm_apply_apply]
    rfl
  have right : ∀ o, ((uniformOfFintype (Vector modulus n)).bind fun x => read o (a x)) =
      B (splitOracle o) := by
    intro o
    simp only [B,u,evalRead]
  simp_rw [left,right]
  rw [V2.SimSound3.bind_uniform_equiv splitOracle A, V2.SimSound3.bind_uniform_equiv splitOracle B,
    ← V2.SimSound3.uniform_prod_bind A, ← V2.SimSound3.uniform_prod_bind B]
  apply V2.SimSound3.Close.bind_right _ _ _ _ (by unfold loss; positivity)
  exact fun h _ => sharedIdentity (u h) (f h)

def address (x : B32 × Fin 10) :=
  ascii "aspis:v2:identity-nullifier-key:w24:v1" ++ (u32le x.2.val ++ toBytes x.1)

theorem uniqueAddress : Function.Injective address := by
  rintro ⟨s,i⟩ ⟨t,j⟩ h
  have e : u32le i.val ++ toBytes s = u32le j.val ++ toBytes t := List.append_cancel_left h
  have ct : u32le i.val = u32le j.val := by
    have a := congrArg (List.take 4) e
    exact (List.take_left (l₁ := u32le i.val) (l₂ := toBytes s)).symm.trans
      (a.trans (List.take_left (l₁ := u32le j.val) (l₂ := toBytes t)))
  rw [ct] at e
  have seed := List.ofFn_injective (List.append_cancel_left e)
  exact Prod.ext (funext fun k => Fin.ext (congrFun seed k))
    (Fin.ext (u32le_inj (by omega) (by omega) ct))

def route (b : Bytes) : Option (B32 × Fin 10) :=
  @dite _ (∃ x, address x = b) (Classical.propDecidable _) (fun h => some h.choose) (fun _ => none)

def oracle (other : Bytes → B32) (o : Digests) (b : Bytes) : B32 :=
  match route b with
  | some (s,c) => o s c
  | none => other b

theorem lookup (other : Bytes → B32) (o : Digests) (s : B32) (c : Fin 10) :
    oracle other o (address (s,c)) = o s c := by
  have h : ∃ x, address x = address (s,c) := ⟨_,rfl⟩
  have e : route (address (s,c)) = some (s,c) := by
    unfold route
    rw [dite_eq_left h,uniqueAddress h.choose_spec]
  unfold oracle
  rw [e]

inductive Public (V : Type) : ℕ → Type
  | stop {k} (out : PMF V) : Public V k
  | ask {k} (b : Bytes) (more : B32 → Public V k) : Public V (k+1)

def interact (f : Bytes → B32) : ∀ {k}, Public V k → PMF V
  | _, .stop v => v
  | _, .ask b next => interact f (next (f b))

/-- The dummy lookup charges a query for each read outside the ten counters.
Its answer is discarded. -/
def restrict (other : Bytes → B32) : ∀ {k}, Public V k → Reader V k
  | _, .stop v => .stop v
  | _, .ask b next =>
    match route b with
    | some (s,c) => .ask s c fun r => restrict other (next r)
    | none => .ask (fun _ => 0) 0 fun _ => restrict other (next (other b))

theorem publicRead (other : Bytes → B32) (o : Digests) (u : Public V q) :
    read o (restrict other u) = interact (oracle other o) u := by
  induction u with
  | stop => rfl
  | ask b next ih =>
    rw [restrict,interact]
    cases h : route b with
    | none =>
      have e : oracle other o b = other b := by unfold oracle; rw [h]
      rw [e]
      rw [read,ih]
    | some z =>
      rcases z with ⟨s,c⟩
      have e : oracle other o b = o s c := by unfold oracle; rw [h]
      rw [e]
      rw [read,ih]

def wallet (a : Vector modulus n → Public V q)
    (fallback : (Bytes → B32) → Seeds n → PMF V)
    (f : Bytes → B32) (s : Seeds n) : PMF V :=
  let t : Tape modulus n := (s,fun i => (decodeBlock (f (address (s i.1,i.2)))).2)
  if h : Sufficient t then interact f (a (material t h)) else fallback f s

theorem publicIdentity (other : Bytes → B32) (a : Vector modulus n → Public V q)
    (fallback : (Bytes → B32) → Seeds n → PMF V) :
    Close ((uniformOfFintype Digests).bind fun o =>
      (uniformOfFintype (Seeds n)).bind (wallet a fallback (oracle other o)))
      ((uniformOfFintype Digests).bind fun o =>
        (uniformOfFintype (Vector modulus n)).bind fun x => interact (oracle other o) (a x))
      (loss modulus n q) := by
  have e (o : Digests) : wallet a fallback (oracle other o) =
      sample (fun x => restrict other (a x)) (fun d => fallback (oracle other d)) o := by
    funext s
    have eq : (fun i : Fin n × Fin 10 =>
        (decodeBlock (oracle other o (address (s i.1,i.2)))).2) =
        (fun i => (decodeBlock (o (s i.1) i.2)).2) := by simp only [lookup]
    unfold wallet sample
    rw [eq]
    simp only [publicRead]
  simp_rw [e,← publicRead]
  exact digestIdentity _ _

#print axioms publicIdentity
#print axioms lookup
#print axioms uniqueAddress
#print axioms decodeWord
#print axioms digestIdentity
end V2.KeysProof.R13.Identity
