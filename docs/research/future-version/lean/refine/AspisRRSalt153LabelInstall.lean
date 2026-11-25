import AspisRRSalt153Labels
import AspisRRSalt147Installed
import AspisRRSalt145Attach

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt153
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Round196 AspisRR.RoundSalt17
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt131 AspisRR.RoundSalt144 AspisRR.RoundSalt145 AspisRR.RoundSalt147
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean orderedEnd

/-- The salt derivation table has installed no leaf LABEL cell. This is
disjointness of address grammars, without a seed-injectivity assumption. -/
theorem labels_fresh_after_salts {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (v : Values n) (f : Fin 3) (pay : Nat → Bytes)
    (salts : Fin 262144 → State) (i : Fin 262144) :
    Round102.install (derivAddress (inventoryData D) s) v emptyTable
      (famAddr f.val pay (familySalt salts) i.val) = none := by
  have ne (j : RoundSalt147.Coord n) : derivAddress (inventoryData D) s j ≠
      famAddr f.val pay (familySalt salts) i.val :=
    Ne.symm (RoundSalt128.leaf_ne_derivAddress _ _ j (familyLeaf f pay salts i.val))
  exact Round102.install_outside _ _ emptyTable _ ne

/-- Adaptive two-stage LABEL law on corrected orderedEnd. The selected
payload may depend on the salt vector. The noninjective-salt branch remains
inside the same law; it has not been conditioned away or assigned mass zero.
Identifying pay with an executed oracle-dependent payload is a further
provenance/chronological attachment, not a conclusion of this theorem. -/
theorem ordered_label_law {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (distinct : Function.Injective s)
    (C : CampN n) (dec : LiteralByteProtocol.Decoder)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (pay : Values n → Nat → Bytes)
    (score : Run → ℚ) :
    lazyMean (orderedEnd D s C dec) emptyTable score = mean (fun v : Values n =>
      if Function.Injective (saltsAt v m k f) then
        mean (fun labels : Fin 262144 → State =>
          lazyMean (orderedEnd D s C dec)
            (Round102.install
              (fun i : Fin 262144 => famAddr f.val (pay v) (familySalt (saltsAt v m k f)) i.val)
              labels (Round102.install (derivAddress (inventoryData D) s) v emptyTable)) score)
      else lazyMean (orderedEnd D s C dec)
        (Round102.install (derivAddress (inventoryData D) s) v emptyTable) score) := by
  rw [ordered_end_presampling D s C dec distinct score]
  apply mean_congr
  intro v
  by_cases hv : Function.Injective (saltsAt v m k f)
  · rw [if_pos hv]
    exact salted_label_law f (pay v) (saltsAt v m k f) hv _ _
      (labels_fresh_after_salts D s v f (pay v) (saltsAt v m k f)) score
  · rw [if_neg hv]

#print axioms labels_fresh_after_salts
#print axioms ordered_label_law
end AspisRR.RoundSalt153
end
