import Calls8
noncomputable section
namespace V2.Coupling.R3.Cert
open Sound Sound.RO Sound.RO.Exchange MultiRho3 ZK3 ZK3.Concrete ZK3.Honest
open ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online Wire Wire.Joint ProverRefine2 ProverRefine4
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 550000

local notation "e₀" => Cost2.v2EquivF_comp
variable (H : MultiRho3.Hash) (u : Prefix) (v : Dependence.Y)

def dualAt (s : Prefix) :=
  dualVector (points e₀ (challenges s)) (challenges s) e₀ s
def folded (s : Prefix) (f : Series) (k : ℕ) := reducePairs e₀ s f k
def prefixBytes (s : Prefix) (a : Dependence.Y) (k : ℕ) :=
  (List.range k).flatMap (mix s a)

local notation "O" => (block ∘ H)
local notation "st" => (block (prior u 1))
local notation "run" => (certSumcheckTrace O (foldedMessage v) (dualAt u) st)
attribute [local irreducible] certSumcheckTrace Wire.mixers Concrete.blocks MultiRho3.logOf
  Wire.points Wire.foldedMessage Wire.dualVector

def fold (r : F) (f : Series) : Series :=
  fun m => f (2*m) + (f (2*m+1) - f (2*m)) * algebraMap F G r

theorem step (k : ℕ) (h : k+1 ≤ 6) :
    run (k+1) h =
      let z := run k (by omega)
      let m := msg k z.2.2.1 z.2.2.2
      let d := O (octets (ProverRefine2.value z.1) ++ [0,(160+(50+k)).toUInt8] ++ le32 80 ++ m)
      let r := RO.reduce sampleBasis (ProverRefine2.value (O (octets (ProverRefine2.value d) ++ [1])))
      (O (octets (ProverRefine2.value d) ++ [2]),z.2.1 ++ m,fold r z.2.2.1,fold r z.2.2.2) := by
  rw [certSumcheckTrace_succ]
  generalize run k _ = z
  rcases z with ⟨s,b,f,g⟩
  rfl

theorem rounds (r : reads H u v) (k : ℕ) (h : k ≤ 6) :
    run k h = (block (prior u (k+1)),prefixBytes u v k,folded u (foldedMessage v) k,
      folded u (dualAt u) k) := by
  induction k with
  | zero => rw [certSumcheckTrace_zero]; rfl
  | succ k ih =>
    have key : H (octets (prior u (k+1)) ++ [0,(160+(50+k)).toUInt8] ++ le32 80 ++
        msg k (folded u (foldedMessage v) k) (folded u (dualAt u) k)) = digestAt u (k+1) := by
      rw [show 50+k = 49+(k+1) by omega]
      exact (r (k+1) h).1
    have co : RO.reduce e₀ (coin u (k+1)) = Wire.scalar e₀ u (228+3*k) := by
      rw [coin,show 225+3*(k+1) = 228+3*k by omega]; rfl
    have nxt (f : Series) : folded u f (k+1) = fold (Wire.scalar e₀ u (228+3*k)) (folded u f k) := by
      rw [folded,reducePairs]; rfl
    have bs : prefixBytes u v (k+1) = prefixBytes u v k ++ mix u v k := by
      simp only [prefixBytes,List.range_succ,List.flatMap_append,List.flatMap_cons,
        List.flatMap_nil,List.append_nil]
    rw [step,ih (by omega),bs,nxt,nxt]
    simp only [Function.comp_apply,roundtrip,key,(r (k+1) h).2.1,(r (k+1) h).2.2,draw,co]
    rfl

open Aeneas Aeneas.Std AspisV2Prover aspis_core.field.decic
def vector (a : alloc.vec.Vec Decic) (f : Series) :=
  a.val.length = 64 ∧ ∀ j (hj : j < a.val.length),
    CanonG (a.val[j]'hj) ∧ absG (a.val[j]'hj) = f j

def build (f g : alloc.vec.Vec Decic) :=
  f5w24_one_tx.build_certificate_and_hints_f5_loop4 (pureDigest32 O)
    {start := 0#usize, «end» := 6#usize} f {state := st,hash := ()} g
    (U32.wrapping_shl 1#u32 30#u32)
    (alloc.vec.Vec.with_capacity U8 (UScalar.ofNatCore 480 (usize_lt_pow_big _ (by decide))))

theorem loopBytes (r : reads H u v) (f g : alloc.vec.Vec Decic)
    (hf : vector f (foldedMessage v)) (hg : vector g (dualAt u)) :
    ∃ cert, build H u f g = Result.ok cert ∧ cert.val.length = 480 ∧
      bytes cert.val = prefixBytes u v 6 := by
  obtain ⟨out,eq,len,b⟩ := cert_loop4_refines (pureDigest32 O) () O (pureDigest32_spec _)
    f g hf.1 hg.1 (fun j h => (hf.2 j h).1) (fun j h => (hg.2 j h).1)
    (foldedMessage v) (dualAt u) (fun j h => (hf.2 j (hf.1.symm ▸ h)).2)
    (fun j h => (hg.2 j (hg.1.symm ▸ h)).2) st
  rw [rounds H u v r] at b
  exact ⟨out,eq,len,b⟩

variable (D : IOP.Geometry M F G) (a : PublicPayment) (inp : InputPair)
  (ha : R3.Witness.admissible D a inp) (w : Coins) (i : Fin 8)
local notation "wit" => (R3.Witness.construct D e₀ a inp ha)
local notation "L" => (MultiRho3.logOf e₀ H (Online.request wit) w)
local notation "x" => (replies L i)
def values (a : Online.Input) (t : IOP.Witness M) (w : Coins) (i : Fin 8) (s : Prefix) :=
  observation t (Helper3.rustActOf a.statement t) (w.expansion i) s
local notation "V" => (values (statement a) (Attempted.coeffWitness (wit).2.1.1) w i x)

attribute [local irreducible] Online.next time realArith

theorem published (liveAt : live e₀ w L i)
    (win : verdict e₀ L i = .inr (some (challenges x))) :
    reads H x V ∧ ∀ f g, vector f (foldedMessage V) → vector g (dualAt x) →
      ∃ cert, build H x f g = Result.ok cert ∧ cert.val.length = 480 ∧
        bytes cert.val = Wire.certificate L i := by
  have ok := Helper3.validPayment_of_valid_rustSkipOnPole (statement a) D (wit).2.1
  have hist := Publication7.chronological e₀ (Online.request wit) w H
  have r : reads H x V := schedule (statement a) (Attempted.coeffWitness (wit).2.1.1)
    (Helper3.rustActOf _ (Attempted.coeffWitness (wit).2.1.1)) w H L i ok hist liveAt win
  refine ⟨r,fun f g hf hg => ?_⟩
  obtain ⟨out,eq,len,b⟩ := loopBytes H x V r f g hf hg
  refine ⟨out,eq,len,b.trans ?_⟩
  apply List.flatMap_congr
  intro k hk
  exact (recorded (statement a) (Attempted.coeffWitness (wit).2.1.1)
    (Helper3.rustActOf _ (Attempted.coeffWitness (wit).2.1.1)) w H L i ok hist liveAt win k (List.mem_range.mp hk)).symm

#print axioms step
#print axioms rounds
#print axioms loopBytes
#print axioms published
end V2.Coupling.R3.Cert
