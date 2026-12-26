import Draw7
import SeedDerivation
noncomputable section
namespace V2.Coupling.R3.Context7
open PMF Sound.RO Sound.RO.Exchange MultiRho3 ZK3 ZK3.Honest ZK3.Hybrid.Lazy
open ZK3.Campaign ZK3.Campaign.Deferred ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open Wire SimSound3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000


open Aeneas Aeneas.Std AspisV2Prover ProverRefine2
open aspis_core.state_only_hiding Forest
variable (x : PublicPayment) (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
def pinned : PublicPayment := { x with fingerprints := pinnedFingerprints }

theorem samePublic :
    List.ofFn (statement (pinned x)).bytes.bytes = List.ofFn (statement x).bytes.bytes ∧
    (statement (pinned x)).statement = (statement x).statement := ⟨rfl,rfl⟩

set_option quotPrecheck false
local notation "p₀" => ((statement (pinned x)).bytes)
local notation "d₀" => (H (List.ofFn (p₀).bytes))
local notation "y" => (MultiRho3.row H p₀ d₀ s i)
local notation "a₀" => (Derivation.values p₀ d₀ (oldTape H p₀ d₀ s))

def key (j : Fin 10) :=
  (Derivation.request p₀ d₀ (oldTape H p₀ d₀ s) (i,j)).getD []

local notation "k" => (key x H s i)

theorem returned (j : Fin 10) (ne : j ≠ 0) : H (k j) = y j := by
  have yes : (Derivation.request p₀ d₀ (oldTape H p₀ d₀ s) (i,j)).isSome := by
    fin_cases j <;> first | contradiction | rfl
  obtain ⟨b,h⟩ := Option.isSome_iff_exists.mp yes
  rw [key,rowLaw,h]
  rfl

theorem contextCall :
    ∃ ctx enc,
      StateOnlyHidingContext.pool_v1_pair_forest_v1 (block d₀) (block (y 1)) = .ok ctx ∧
      StateOnlyHidingContext.encode ctx = .ok enc ∧
      bytes enc.val = Forest.context a₀ i ∧
      k 4 = Derivation.pre ++ List.ofFn (p₀).bytes ++ [2] ++ bytes enc.val ∧
      aspis_prover.state_only_entropy.pool_v1_private_attempt_binding_with_digest
        (pureDigest32 (block ∘ H)) () (block (y 4)) ctx = .ok (block (y 5)) := by
  obtain ⟨enc,hctx,henc,hb⟩ := context_encode_refines (block d₀) (block (y 1))
  simp only [roundtrip] at hb
  have eq : bytes enc.val = Forest.context a₀ i := by
    rw [hb,Forest.context,Derivation.values]
    dsimp only
    rw [rowAt]
    rfl
  refine ⟨_,enc,hctx,henc,eq,?_,?_⟩
  · rw [eq]; rfl
  · have h := attempt_binding_refines _ _ _ (pureDigest32_spec (block ∘ H))
      (block (y 4)) (block d₀) (block (y 1))
    simp only [Function.comp_apply,roundtrip] at h
    exact h

theorem fixture (pub dom : Slice U8) (j : Fin 10) (tag : Bytes)
    (hp : bytes pub.val = List.ofFn (p₀).bytes) (hd : bytes dom.val = tag)
    (he : j = 1 ∧ tag = Derivation.nonce ∨ j = 2 ∧ tag = Derivation.entropy ∨
      j = 3 ∧ tag = Derivation.secret) :
    f5w24_prover.prove_f5w24_attempt.fixture_secret (pureDigest32 (block ∘ H)) ()
      (Array.to_slice (block (MultiRho3.attemptSeed H s i))) pub dom = .ok (block (y j)) := by
  rw [fixture_secret_refines _ _ _ (pureDigest32_spec _),Array.val_to_slice,← octets_value,
    roundtrip,hp,hd,List.append_assoc,List.append_assoc]
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl

-- AspisV2Prover/Funs.lean, lines 39759–39824. The statement was already
-- read for reservation. Keep its additional read in the body.
def initial := [List.ofFn (p₀).bytes,k 1,k 4,k 2,k 3]
def slots := [k 1,k 2,k 3,k 4]

theorem sameCalls :
    (initial x H s i).tail.Perm (slots x H s i) ∧
    ((initial x H s i).map H) = [d₀,y 1,y 4,y 2,y 3] := by
  constructor
  · exact List.Perm.cons _ ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _)))
  · simp only [initial,List.map_cons,List.map_nil,returned _ _ _ _ 1 (by decide),
      returned _ _ _ _ 2 (by decide),returned _ _ _ _ 3 (by decide),returned _ _ _ _ 4 (by decide)]

theorem differentOrder : (initial x H s i).tail ≠ slots x H s i := by
  have len : (k 4).length ≠ (k 2).length := by
    change (Derivation.pre ++ List.ofFn (p₀).bytes ++ [2] ++ Forest.context a₀ i).length ≠
      (Derivation.fixture p₀ Derivation.entropy (y 0)).length
    simp only [Derivation.fixture,Forest.context,List.length_append,List.length_ofFn,octets,
      List.length_cons,List.length_nil]
    decide
  intro h
  exact len (congrArg List.length (List.cons.inj (List.cons.inj h).2).1)

#print axioms samePublic
#print axioms contextCall
#print axioms fixture
#print axioms sameCalls
#print axioms differentOrder
end V2.Coupling.R3.Context7
