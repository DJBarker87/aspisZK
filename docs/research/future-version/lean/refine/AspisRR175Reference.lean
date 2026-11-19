import AspisRR175CacheFinding
import AspisRR132StoppedTransport

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round175
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round102.install Round163Core.indexedValue
  Round163Core.indexedLog Round168.Fixed.callCode Round168.Fixed.sample
  Round174.honestPair

/-- The same background gives the same published roots in both witnesses.
Only length separation and the outermost parent equation are needed. -/
theorem staged_parent_zero (tag : Fin 256) (left right : State) :
    complete (Round174.stagedTable coins saltVector (labels tag)) (fun _ => 0)
      (Fixed.nodeAddress left right) = 0 := by
  have plen : (Fixed.nodeAddress left right).length = 65 := by
    simp only [Fixed.nodeAddress,List.length_append,List.length_singleton,bytes_length]
  have leafOut (j : Fin Round174.B) :
      Round174.hiddenAddress saltVector j ≠ Fixed.nodeAddress left right := by
    intro eq
    have h := congrArg List.length eq
    rw [Round174.hiddenAddress,Round166.leafAddress_length,plen] at h
    omega
  have saltOut (i : Fin Round168.Fixed.N) :
      Round168.address coins i ≠ Fixed.nodeAddress left right := by
    intro eq
    have h := congrArg List.length eq
    rw [Round168.derivation_length,plen] at h
    omega
  change complete (Round102.install _ _ (Round102.install _ _ emptyTable)) _ _ = 0
  simp only [complete,Round102.install_outside _ _ _ _ leafOut,
    Round102.install_outside _ _ _ _ saltOut,emptyTable,Option.getD_none]

theorem staged_root_zero (tag : Fin 256) (a : Fin 2) :
    let K := complete (Round174.stagedTable coins saltVector (labels tag)) (fun _ => 0)
    let tape := Round168.expand (Round168.decodeCoins coins)
    Round168.Fixed.indexedValue tape (Round156.base a.val) K 18 0 = 0 := by
  intro K tape
  rw [Round168.Fixed.indexedValue,Round163Core.indexedValue]
  exact staged_parent_zero tag _ _

/-- Equality of the entire public reply pair, before the suffix starts. -/
theorem public_replies_equal (tag : Fin 256) :
    let K := complete (Round174.stagedTable coins saltVector (labels tag)) (fun _ => 0)
    (eval K (Round174.honestPair (Round168.expand (Round168.decodeCoins coins)))).2 =
      (some (Round155.proofInput Round155.fixedPublic 0),
       some (Round155.proofInput Round155.fixedPublic 0)) := by
  intro K
  rw [Round174.honest_pair_eval]
  have replies := Round170.round168_reply_factorization
    (Round168.expand (Round168.decodeCoins coins)) K
  have first := staged_root_zero tag (0 : Fin 2)
  have second := staged_root_zero tag (1 : Fin 2)
  change Round168.Fixed.indexedValue (Round168.expand (Round168.decodeCoins coins))
    (Round156.base 0) K 18 0 = 0 at first
  change Round168.Fixed.indexedValue (Round168.expand (Round168.decodeCoins coins))
    (Round156.base 1) K 18 0 = 0 at second
  rw [replies.1,replies.2,first,second]

/-- A compatible guard must include this actual retained leaf address.
The premise is equality of honest cache data outside the guard. -/
theorem guard_must_cover_target (danger : Bytes → Prop) (H : Bytes → State)
    (agree : ∀ input, ¬ danger input → retained 1 H input = retained 2 H input) :
    danger query := by
  by_contra safe
  have eq := agree query safe
  have one : retained 1 H query = some (labels 1 0) := retained_target (labels 1) H
  have two : retained 2 H query = some (labels 2 0) := retained_target (labels 2) H
  rw [one,two] at eq
  exact labels_different (Option.some.inj eq)

section Generic
variable {I A O : Type} [DecidableEq I]

/-- Exact characterization at the oracle boundary. Quantification is over
all suffix programs; there is no premise on their inputs or submissions. -/
theorem safe_oracle_agreement_iff (danger : I → Prop) (H K : I → A) :
    (∀ input, ¬ danger input → H input = K input) ↔
    (∀ p : Program I A A,
      eval H (Round167.stopBefore danger p) = eval K (Round167.stopBefore danger p)) := by
  constructor
  · intro agree p
    exact Round167.stopBefore_eval_eq danger p H K agree
  · intro runs input safe
    have eq := runs (.ask input fun answer => .done answer)
    simp only [Round167.stopBefore,if_neg safe,eval] at eq
    exact Option.some.inj (congrArg Prod.snd eq)

/-- Structural corrected form: safe table agreement constructs the actual
round132 certificate, retaining hits and updating both tables at every miss. -/
theorem safe_tables_coverage (danger : I → Prop)
    (D : I → I → (A ≃ A) → Prop) (identity : ∀ input, D input input (Equiv.refl A))
    (p : Program I A O) (t u : Table I A)
    (agree : ∀ input, ¬ danger input → t input = u input) :
    Round132.StoppedCoverage D (Round167.stopBefore danger p)
      (Round167.stopBefore danger p) t u := by
  induction p generalizing t u with
  | done out =>
    exact .covered _ _ _ _ (.done _ _ _)
  | ask input next ih =>
    by_cases bad : danger input
    · simp only [Round167.stopBefore,if_pos bad]
      exact .discard _ _ _
    · simp only [Round167.stopBefore,if_neg bad]
      have equal := agree input bad
      cases hit : t input with
      | some answer =>
        exact .retained input answer _ _ t u (identity input) hit (equal.symm.trans hit)
          (ih answer t u agree)
      | none =>
        apply Round132.StoppedCoverage.fresh input input (Equiv.refl A) _ _ t u
          (identity input) hit (equal.symm.trans hit)
        intro answer
        apply ih answer
        intro key safe
        by_cases same : key = input
        · simp only [put,if_pos same,Equiv.refl_apply]
        · simp only [put,if_neg same,agree key safe]

/-- Honest-write address coverage suffices for every continuation. This
explicit structural premise is not asserted for the eligible-label boundary. -/
theorem guarded_cache_coverage (danger : I → Prop)
    (entries : List (I × A)) (base : Table I A)
    (shape : ∀ entry ∈ entries, danger entry.1) (p : Program I A O) :
    Round132.StoppedCoverage (fun i j e => i = j ∧ e = Equiv.refl A)
      (Round167.stopBefore danger p) (Round167.stopBefore danger p)
      (Round167.cacheWrites entries base) base := by
  apply safe_tables_coverage danger _ (fun _ => ⟨rfl,rfl⟩)
  exact Round167.cacheWrites_safe danger entries base shape
end Generic

/-- The tree's full salt/child boundary supplies the corrected certificate
for every suffix, without a raised limit or concrete tree normalization. -/
theorem tree_reference_coverage {O : Type} (σ : Leaf → Nat → State) (b : Leaf)
    (H : Bytes → State) (n i : Nat) (base : Table Bytes State)
    (p : Program Bytes State O) :
    let danger := fun input => ∃ v ∈ Round170.treeGuards σ b H n i,
      Round56.SuppliedLabel input v
    Round132.StoppedCoverage (fun a c e => a = c ∧ e = Equiv.refl State)
      (Round167.stopBefore danger p) (Round167.stopBefore danger p)
      (Round167.cacheWrites (Round163Core.indexedLog σ b H n i) base) base := by
  intro danger
  exact guarded_cache_coverage danger _ base (Round170.tree_write_shape σ b H n i) p

#print axioms staged_parent_zero
#print axioms staged_root_zero
#print axioms public_replies_equal
#print axioms guard_must_cover_target
#print axioms safe_oracle_agreement_iff
#print axioms safe_tables_coverage
#print axioms guarded_cache_coverage
#print axioms tree_reference_coverage
end AspisRR.Round175
end
