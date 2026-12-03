import AspisRR336Prestart
import AspisRR338Routing

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round338
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round318 AspisRR.Round320
open AspisRR.Round324 AspisRR.Round325 AspisRR.Round331
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round196.sampleN Round196.inputsN

/-- The cut is before the owning CALL block, hence before its sampler. Every
read origin in that strict prefix is included. The call index is its actual
index in the ordered block list, not the selected submission index. -/
def PrestartLeafRead (node : NodeAddress) (N : Nat) (bs : List KBlk) : Prop :=
  ∃ (a : Nat) (before after : List KBlk) (S CL : List (Bytes × State))
    (v : Invocation SRun) (position : Fin N) (event : Nat) (t : Tree) (l : Leaf)
    (i : Nat) (answer : State),
    bs = before ++ .call S CL v :: after ∧ a = (before.flatMap KBlk.vis).length ∧
    Round336.OwningLeafRead node (bs.flatMap KBlk.log) v event t l ∧
    l.position = position.val ∧ i < plenK before ∧
    (bs.flatMap KBlk.log)[i]? = some (l.address,answer)

def campaignPrestartLeafRead {Seed : Type} {n k : Nat} (node : NodeAddress) (N : Nat)
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (C : CampNK n k) (H : Bytes → State) : Prop :=
  PrestartLeafRead node N (blocksAt sample code nc pc D decision H C 0 Round168.Fixed.initial)

/-- Between the sampler-start cut and invoke, the only reads belong to this
call's sampler. This statement is independent of the sampler's contents. -/
theorem sampler_interval_origin (before after : List KBlk)
    (S CL : List (Bytes × State)) (v : Invocation SRun) (i : Nat)
    (lower : plenK before ≤ i) (upper : i < plenK before + S.length) :
    ((before ++ .call S CL v :: after).flatMap KBlk.orig)[i]? = some .sampler := by
  change (before.flatMap KBlk.log).length ≤ i at lower
  change i < (before.flatMap KBlk.log).length + S.length at upper
  simp only [List.flatMap_append,List.flatMap_cons,KBlk.orig]
  rw [List.getElem?_append_right (by rw [flat_orig_lengthK]; exact lower)]
  rw [List.getElem?_append_left (by
    rw [List.length_append,List.length_replicate,List.length_replicate,flat_orig_lengthK]
    omega)]
  rw [List.getElem?_append_left (by rw [List.length_replicate,flat_orig_lengthK]; omega)]
  rw [List.getElem?_replicate]
  simp only [flat_orig_lengthK]
  exact ite_eq_left (by omega)

/-- An earlier verifier receipt strictly before invoke must already lie before
this call's sampler. It cannot occur within the sampler interval. -/
theorem verifier_before_sampler {Seed : Type} {n k : Nat}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (C : CampNK n k) (H : Bytes → State)
    (before after : List KBlk) (S CL : List (Bytes × State)) (v : Invocation SRun)
    (split : blocksAt sample code nc pc D decision H C 0 Round168.Fixed.initial =
      before ++ .call S CL v :: after)
    (i : Nat) (prestart : i < v.history.log.length)
    (verifier : ((before ++ .call S CL v :: after).flatMap KBlk.orig)[i]? = some .verifier) :
    i < plenK before := by
  have history := (Round334.blocksAt_call_data sample code nc pc D decision H C 0
    Round168.Fixed.initial before after S CL v split).1
  have length : v.history.log.length = plenK before + S.length := by
    rw [history]
    simp only [Round168.Fixed.initial,List.nil_append,List.length_append,plenK]
  by_contra no
  have own := sampler_interval_origin before after S CL v i (by omega) (by omega)
  rw [verifier] at own
  cases own

/-- The deterministic table at the corrected cut. It contains exactly all
prior reads, including repeated addresses and all read origins. -/
def samplerStartTable (before : List (Bytes × State)) : Table Bytes State :=
  before.foldl (fun tab av => put tab av.1 av.2) emptyTable

/-- No salt-derivation address is cached at the corrected cut unless that very
address has been read in its prefix. This is an exact alternative, not an
independence assumption or a bound on a posterior distribution. -/
theorem derivation_fresh_or_read (tape : Nat → State) (H : Bytes → State)
    (a : Nat) (before : List (Bytes × State))
    (consistent : ∀ av ∈ before, av.2 = H av.1) (p : Fin 262144) :
    samplerStartTable before (Round196.deriveN tape a p.val) = none ∨
      ∃ answer, (Round196.deriveN tape a p.val,answer) ∈ before := by
  have lookup := Round196.foldl_put_val H before emptyTable consistent
    (Round196.deriveN tape a p.val)
  by_cases known : Round196.deriveN tape a p.val ∈ before.map Prod.fst
  · obtain ⟨av,mem,eq⟩ := List.mem_map.mp known
    obtain ⟨addr,value⟩ := av
    dsimp only at eq
    subst addr
    exact Or.inr ⟨value,mem⟩
  · left
    simpa only [samplerStartTable,ite_eq_right known,emptyTable] using lookup

/-- Distinct positions give distinct derivation addresses for any fixed seed.
No distinct-seed premise is needed for one owning call. -/
theorem owning_derivations_injective (tape : Nat → State) (a : Nat) :
    Function.Injective (fun p : Fin 262144 => Round196.deriveN tape a p.val) := by
  intro p q eq
  exact Fin.ext (Round196.deriveN_inj tape a a p.val q.val p.isLt q.isLt eq).1

/-- At an unread sampler-start table, exact product pre-sampling of all owning
salts preserves the actual lazy law of every continuation. All other oracle
answers and all adaptive control flow remain inside that continuation. -/
theorem owning_salt_log_law {O : Type} (tape : Nat → State) (a : Nat)
    (before : List (Bytes × State)) (P : Program Bytes State O)
    (fresh : ∀ p : Fin 262144,
      samplerStartTable before (Round196.deriveN tape a p.val) = none)
    (score : View Bytes State O → ℚ) :
    lazyMean P (samplerStartTable before) score =
      mean (fun salts : Fin 262144 → State =>
        lazyMean P (Round102.install (fun p : Fin 262144 => Round196.deriveN tape a p.val)
          salts (samplerStartTable before)) score) := by
  exact Round102.presample_distinct _ (owning_derivations_injective tape a) P
    (samplerStartTable before) fresh score

#print axioms sampler_interval_origin
#print axioms verifier_before_sampler
#print axioms derivation_fresh_or_read
#print axioms owning_derivations_injective
#print axioms owning_salt_log_law
end AspisRR.Round338
end
