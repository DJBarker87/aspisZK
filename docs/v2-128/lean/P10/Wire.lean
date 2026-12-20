import P10.Public
import P10.Read
import P10.Merkle

noncomputable section
namespace V2.Sound.RO.Exchange.Strict.Run
open IOP Sequential
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

variable {Q : ℕ} (e : Fin orderF ≃ F) (D : Geometry M F G)
  (packing : Packing (v2 e) (Game D Record.excluded)) (layout : Layout M F G Bytes)
  (t : Exchange.Trace) (a : Attempt D Q)
local notation "b" => a.script
local notation "ix" => index D Record.excluded a.w

def inRounds : Packing (v2 e) (Game D Record.excluded)
  | .masked => Equiv.refl (Fin 10 → F)
  | .finalRounds => Equiv.refl (Fin 6 → F)
  | i => packing i

theorem orderSpec : RoundOrder e D (inRounds e D packing) :=
  ⟨fun _ => rfl,fun _ => rfl⟩

def rowIndex (perm : Fin 21 ≃ Fin 21) (j : Fin 21) := ix (perm.symm j)
def loc (j : Fin 21) := (Exchange.line (ix j)).val
def foldedLoc (j : Fin 21) := (ix j).1.val

structure Nodes (x : Bytes) (perm : Fin 21 ≃ Fin 21) (c₁ c₂ v : Layers) : Prop where
  bytes : ∀ j, let i := ix j
    openingsAt x (perm j) = (a.leaves.first i,a.leaves.second i,a.leaves.folded i.1)
  first : Merge t (loc D a) (fun j => (openingsAt x (perm j)).1) (b .copy 0).root c₁
  second : Merge t (loc D a) (fun j => (openingsAt x (perm j)).2.1) (b .theta 0).root c₂
  fold : Merge t (foldedLoc D a) (fun j => (openingsAt x (perm j)).2.2) (b .fold₁ 0).root v
  roots : octets (b .copy 0).root = slice x 16 32 ∧ octets (b .theta 0).root = slice x 73 32 ∧
    octets (b .fold₁ 0).root = slice x 10120 32
  slots : area x 32440 347 (siblings (loc D a) c₁) ∧
    area x 43544 347 (siblings (loc D a) c₂) ∧
    area x 54648 307 (siblings (foldedLoc D a) v)
  geometry : hints x (rowIndex D a perm)

structure Paths : Prop where
  main : ∀ i, layout.path i = path (Exchange.line i).val 21
  folded : ∀ i, layout.foldedPath i = path i.val 21

theorem openings (hp : Paths layout) {x perm c₁ c₂ v} (h : Nodes D t a x perm c₁ c₂ v) :
    opened D layout t (Sequential.claim D layout t a) := by
  intro j
  have h1 := authenticate h.first j
  have h2 := authenticate h.second j
  have h3 := authenticate h.fold j
  simp only [h.bytes j] at h1 h2 h3
  dsimp only [Sequential.claim]
  rw [hp.main,hp.folded]
  exact ⟨h1,h2,h3⟩

variable (p : Payment.Public) (env : Envelope) (scan : Scan)
local notation "c" => Sequential.claim D layout t a
local notation "m" => Record.excluded

def accepts (x claims : Bytes) (stops : Stops) :=
  parseProof t b x claims stops (publicBytes p env) ≠ none ∧
  Execution e D (inRounds e D packing) t a ∧
  (∃ perm c₁ c₂ v, Nodes D t a x perm c₁ c₂ v) ∧
  readG claims 0 = secondOut D m (c).messages a.w ∧
  readG claims 1 = queryClaim D m (c).messages a.w ∧
  Accept D (Payment.completeAir p.toStatement D) m (fill layout (c).messages a.leaves) a.w

def wireFailure (Q : ℕ) (z : Exchange.Trace) :=
  Payment.validate p = some p.toStatement ∧
  ∃ (r : Attempt D Q) (x claims : Bytes) (stops : Stops),
    accepts e D packing layout z r p env x claims stops ∧
    ¬ ∃ y, extract D m (fill layout (Sequential.claim D layout z r).messages
      (allLeaves D layout z (Sequential.claim D layout z r))) r.w scan
      Payment.perm (Payment.relation p.toStatement D) = some y ∧
      Valid (Payment.relation p.toStatement D) y

theorem byteOracle (u : User) (hp : Paths layout) (C₀ : Codes D) (bch : BCH25_Theorem_4_6 G)
    (Q : ℕ) :
    prob (event fun y => wireFailure e D packing layout p env scan Q (byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q ∧ factor - 1 < 1/(2:ℚ)^95 ∧ factor * readLimit < R := by
  obtain ⟨h,r⟩ := Sequential.paymentBound u e D layout (inRounds e D packing) p scan C₀ bch Q
  refine ⟨le_trans (prob_mono ?_) h,r⟩
  intro y hy
  obtain ⟨valid,a,x,cl,stops,⟨parsed,exec,⟨perm,c₁,c₂,v,nodes⟩,_,_,acc⟩,miss⟩ := occurs.mp hy
  obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp parsed
  exact occurs.mpr ⟨valid,a,read e D _ layout _ a (orderSpec e D packing) exec x cl _ stops z hz,
    openings D layout _ a hp nodes,acc,miss⟩

#print axioms inRounds
#print axioms orderSpec
#print axioms openings
#print axioms byteOracle
end V2.Sound.RO.Exchange.Strict.Run
