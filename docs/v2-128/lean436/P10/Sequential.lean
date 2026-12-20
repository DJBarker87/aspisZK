import P10.Clock

noncomputable section
namespace V2.Sound.RO.Exchange.Strict.Run.Online
open IOP Sequential
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
variable {Q : ℕ} (e : Fin orderF ≃ F) (D : Geometry M F G)
  (packing : Packing (v2 e) (Game D Record.excluded)) (layout : Layout M F G Bytes)
  (t : Exchange.Trace) {l : List (Fin Q)} (log : Recorded t e l)
local notation "m" => Record.excluded
local notation "b" => script log

def collect {n : ℕ} (v : Fin n → Option Digest) : Option (Fin n → F) :=
  if h : ∀ i, (v i).isSome then some (fun i => reduce e ((v i).get (h i))) else none

theorem collected {n : ℕ} (v : Fin n → Option Digest) (w : Fin n → F)
    (h : collect e v = some w) (i : Fin n) :
    ∃ u, v i = some u ∧ reduce e u = w i := by
  unfold collect at h
  split at h
  · rename_i hv
    obtain rfl := Option.some.inj h
    exact ⟨_,(Option.some_get (hv i)).symm,rfl⟩
  contradiction

def issued (i : Test) : Option (Game D m i).coins :=
  if h : ∃ v, readStream e t (b i 0).pos i v then some (packing i h.choose) else none

def readCoins : (i : Test) → Option (Game D m i).coins
  | .masked => collect e (fun j : Fin 10 => probe e t (b .masked j.val).pos .masked j (0 : Fin 1))
  | .finalRounds => collect e (fun j : Fin 6 =>
      probe e t (b .finalRounds j.val).pos .finalRounds j (0 : Fin 1))
  | i => issued e D packing t log i

variable (success : ∀ i, (readCoins e D packing t log i).isSome) (leaves : Leaves Bytes)
def attempt : Attempt D Q :=
  ⟨script log,fun i => (readCoins e D packing t log i).get (success i),leaves⟩

local notation "r" => attempt e D packing t log success leaves
set_option maxHeartbeats 400000 in
theorem execution : Execution e D (inRounds e D packing) t r := by
  refine ⟨⟨l,ledger log⟩,?_,?_,?_⟩
  · intro i hi hj
    have h : issued e D packing t log i = some ((r).w i) := by
      have eq : readCoins e D packing t log i = issued e D packing t log i := by cases i <;> first | rfl | contradiction
      exact eq.symm.trans (Option.some_get (success i)).symm
    have same : inRounds e D packing i = packing i := by cases i <;> first | rfl | contradiction
    rw [same]
    unfold issued at h
    split at h
    · rename_i hv
      rw [← Option.some.inj h,Equiv.symm_apply_apply]
      exact hv.choose_spec
    contradiction
  · exact collected e (fun j : Fin 10 => probe e t (b .masked j.val).pos .masked j (0 : Fin 1))
      _ (Option.some_get (success .masked)).symm
  · exact collected e (fun j : Fin 6 =>
      probe e t (b .finalRounds j.val).pos .finalRounds j (0 : Fin 1))
      _ (Option.some_get (success .finalRounds)).symm

theorem checked (x claims pub : Bytes) (stops : Stops) (d : Digest)
    (ok : parseProof t b x claims stops pub = some d) :
    Read e D (inRounds e D packing) t (Sequential.claim D layout t r) ∧ ordered t b :=
  read e D _ layout t r (orderSpec e D packing) (execution e D packing t log success leaves)
    x claims pub stops d ok

variable (p : Payment.Public) (env : Envelope) (scan : Scan)
local notation "c" => Sequential.claim D layout t r

def accepted (x claims : Bytes) (stops : Stops) :=
  parseProof t b x claims stops (publicBytes p env) ≠ none ∧
  (∃ perm c₁ c₂ v, Nodes D t r x perm c₁ c₂ v) ∧
  readG claims 0 = secondOut D m (c).messages (r).w ∧
  readG claims 1 = queryClaim D m (c).messages (r).w ∧
  Accept D (Payment.completeAir p.toStatement D) m (fill layout (c).messages leaves) (r).w

def wireFailure (Q : ℕ) (z : Exchange.Trace) :=
  Payment.validate p = some p.toStatement ∧
  ∃ (l : List (Fin Q)) (log : Recorded z e l)
    (success : ∀ i, (readCoins e D packing z log i).isSome)
    (leaves : Leaves Bytes) (x claims : Bytes) (stops : Stops),
    accepted e D packing layout z log success leaves p env x claims stops ∧
    let a := attempt e D packing z log success leaves
    ¬ ∃ y, extract D m (fill layout (Sequential.claim D layout z a).messages
      (allLeaves D layout z (Sequential.claim D layout z a))) a.w scan
      Payment.perm (Payment.relation p.toStatement D) = some y ∧
      Valid (Payment.relation p.toStatement D) y

theorem byteOracle (u : User) (hp : Paths layout) (C₀ : Codes D) (bch : BCH25_Theorem_4_6 G)
    (Q : ℕ) :
    prob (event fun y => wireFailure e D packing layout p env scan Q (byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧ factor - 1 < 1/(2:ℚ)^95 ∧ factor * readLimit < R := by
  obtain ⟨h,y⟩ := Run.byteOracle e D packing layout p env scan u hp C₀ bch Q
  refine ⟨le_trans (prob_mono ?_) h,y⟩
  intro z hz
  obtain ⟨v,l,a,succ,w,x,cl,st,⟨parse,nodes,g,h,acc⟩,miss⟩ := occurs.mp hz
  exact occurs.mpr ⟨v,attempt e D packing _ a succ w,x,cl,st,
    ⟨parse,execution e D packing _ a succ w,nodes,g,h,acc⟩,miss⟩

#print axioms execution
#print axioms checked
#print axioms byteOracle
end V2.Sound.RO.Exchange.Strict.Run.Online
