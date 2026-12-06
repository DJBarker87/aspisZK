import AspisRR168Operational
import AspisRR168Views
import AspisRR166SaltedAddresses
import AspisRR167Observed
import AspisRR167Staged

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round168
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean Round102.install T campaign Fixed.campaign
  Round104.materialize Round154.mass address Fixed.address Fixed.derive Round166.leafAddress

abbrev leafAddress := Round166.leafAddress

theorem derivation_length (coins : Fin coinCount) (i : Fin Fixed.N) :
    (address coins i).length = 138 := by
  norm_num [address,Fixed.address,Fixed.derive,Round84.privateTag,bytes_length]

theorem derivation_leaf_separate (coins : Fin coinCount) (salt : Fin Fixed.N → State)
    (i j : Fin Fixed.N) : address coins i ≠ leafAddress salt j := by
  intro eq
  have lengths := congrArg List.length eq
  rw [derivation_length,Round166.leafAddress_length] at lengths
  omega

/-- Complete END law for each private tape; the salt law is not assumed. -/
theorem adaptive_law (coins : Fin coinCount) (D : LiteralByteProtocol.Decoder)
    (E : Round56.Observation → Prop) :
    Round154.mass (T coins D) E = mean (fun salt : Fin Fixed.N → State =>
      if Function.Injective salt then mean (fun labels : Fin Fixed.N → State =>
        lazyMean (Round104.materialize (T coins D))
          (Round102.install (leafAddress salt) labels
            (Round102.install (address coins) salt emptyTable))
          (fun r => if E r.2 then (1:ℚ) else 0))
      else lazyMean (Round104.materialize (T coins D))
        (Round102.install (address coins) salt emptyTable)
        (fun r => if E r.2 then (1:ℚ) else 0)) := by
  have distinct : Function.Injective (address coins) := by
    unfold address
    exact Fixed.address_injective (expand (decodeCoins coins))
  have law := Round166.adaptive_event_log_law (T coins D) Fixed.N Fixed.N
    (address coins) leafAddress (fun s => Function.Injective s) distinct
    Round166.leafAddress_injective (fun s _ => derivation_leaf_separate coins s) E
  convert law using 1
  apply mean_congr
  intro salt
  by_cases hs : Function.Injective salt
  · simp only [if_pos hs]
  · simp only [if_neg hs]

/-- The already sampled salts and the honest tape are independent product coordinates. -/
theorem salt_tape_law (D : LiteralByteProtocol.Decoder) (E : Round56.Observation → Prop) :
    mean (fun coins : Fin coinCount => Round154.mass (T coins D) E) =
    mean (fun salt : Fin Fixed.N → State => mean (fun coins : Fin coinCount =>
      if Function.Injective salt then mean (fun labels : Fin Fixed.N → State =>
        lazyMean (Round104.materialize (T coins D))
          (Round102.install (leafAddress salt) labels
            (Round102.install (address coins) salt emptyTable))
          (fun r => if E r.2 then (1:ℚ) else 0))
      else lazyMean (Round104.materialize (T coins D))
        (Round102.install (address coins) salt emptyTable)
        (fun r => if E r.2 then (1:ℚ) else 0))) := by
  simp_rw [adaptive_law]
  exact mean_comm _

/-- One candidate seed is decoded from each input, independently of its leaf position. -/
def seedCandidate (input : Bytes) : Bytes :=
  (input.drop ((Round84.privateTag 6).length+32)).take 32

theorem derive_seed (t : SeedTape) (a i : Nat) :
    seedCandidate (Fixed.derive (expand t) a i) = bytes (expand t a) := by
  have split (pre : Bytes) (seed : State) (tail : Bytes) :
      ((pre ++ bytes seed ++ tail).drop pre.length).take 32 = bytes seed := by
    simp only [List.append_assoc,List.drop_left,List.take_append,bytes_length,
      Nat.sub_self,List.take_zero,List.append_nil]
    rw [← bytes_length seed,List.take_length]
  simpa only [seedCandidate,Fixed.derive,List.length_append,bytes_length,List.append_assoc] using
    split (Round84.privateTag 6 ++ bytes (Round157.salt (Round156.base a) i))
      (expand t a) (bytes Fixed.poolBinding ++
        List.replicate (138-(Round84.privateTag 6).length-96) 0)

theorem derivation_is_seed_guess (t : SeedTape) (a i : Nat) :
    Round167.secretInput t seedCandidate (Fixed.derive (expand t) a i) := by
  refine ⟨⟨a%2,Nat.mod_lt _ (by omega)⟩,?_⟩
  rw [derive_seed]
  simp only [Round123.seedSuffix,bytes_length,Nat.sub_self,List.drop_zero,expand]

/-- In a seed-independent reference suffix, ANY derivation touch is charged
by two per-call seed coordinates, not by the number of saved leaves. -/
theorem reference_derivation_bound {O : Type} (Q : Nat) (p : Program Bytes State O)
    (base : Table Bytes State)
    (budget : ∀ H, (eval (complete base H) p).1.length ≤ Q) :
    mean (fun t : SeedTape => lazyMean p base (fun r =>
      if ∃ a i answer, (Fixed.derive (expand t) a i,answer) ∈ r.1
        then (1:ℚ) else 0)) ≤ (Q:ℚ)*2/(2:ℚ)^256 := by
  apply le_trans _ (Round167.reference_secret_bound 2 Q seedCandidate p base budget)
  apply mean_mono
  intro t
  apply Round164.table_score_mono
  intro H
  by_cases hit : ∃ a i answer,
      (Fixed.derive (expand t) a i,answer) ∈ (eval (complete base H) p).1
  · obtain ⟨a,i,answer,mem⟩ := hit
    have danger : ∃ input value, (input,value) ∈ (eval (complete base H) p).1 ∧
        Round167.secretInput t seedCandidate input :=
      ⟨_,answer,mem,derivation_is_seed_guess t a i⟩
    rw [if_pos danger]
    split <;> norm_num
  · simp only [if_neg hit]; split <;> norm_num

/-- An honest-code-only address condition. It covers every label-bearing
write, including Merkle parents; it says nothing about an adversary's inputs. -/
def HonestWriteShape {B : Nat} (entries : (Fin B → State) → SeedTape → List (Bytes × State)) : Prop :=
  ∀ labels t entry, entry ∈ entries labels t →
    Round167.boundaryDanger labels t seedCandidate entry.1

/-- Conditional corrected boundary blindness. Membership of the concrete
END honest publication/cache in this boundary representation remains open. -/
theorem honest_boundary_blindness {O : Type} (danger : Bytes → Prop)
    (entries : List (Bytes × State)) (base : Table Bytes State)
    (shape : ∀ entry ∈ entries, danger entry.1) (p : Program Bytes State O)
    (score : View Bytes State (Option O) → ℚ) :
    lazyMean (Round167.stopBefore danger p) (Round167.cacheWrites entries base) score =
      lazyMean (Round167.stopBefore danger p) base score := by
  exact Round167.boundary_observation_blindness danger entries base shape p score

#print axioms derivation_length
#print axioms derivation_leaf_separate
#print axioms adaptive_law
#print axioms salt_tape_law
#print axioms derive_seed
#print axioms derivation_is_seed_guess
#print axioms reference_derivation_bound
#print axioms honest_boundary_blindness
end AspisRR.Round168
end
