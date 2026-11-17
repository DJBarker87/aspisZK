import AspisRR25OperationalOrigins

/-! Paid first-hit mass for the operational endpoint, with the actual Aspis
classifier and cap. This does not identify extraction failure with a hit,
nor assert that every unpaid hit belongs to S. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.OperationalOrigins
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4
open AspisRR.Operational AspisRR.MarkedMass
open AspisCharge40 AspisPerStep.RowStarts AspisRowStarts40
variable {Seed X M C Y : Type}
attribute [local instance] Classical.propDecidable

/-- Canonical first hits on adversary queries cost Q_H*capMax, with no
Q_P*c scan loss. The structural HashLimit domain is explicit; no equivalence
to the old outcome-only Budget predicate is claimed. -/
theorem operational_paid_hit_mass
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (valid : ∀ i s, ValidSample (sample i s))
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Nat → Seed) (adv : Adversary) (Q_H : Nat) (limit : HashLimit adv Q_H)
    (D : LiteralByteProtocol.Decoder) (d : Decision) :
    let marked := experiment D d (game (fun i s => publicOnly (sample i s)) sim nc pc
      adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    lazyMean (AspisRR.experiment D d (allSimGame sample sim nc pc adv 0 [] [] 0
      ⟨emptyTable,[],[]⟩)) emptyTable
      (fun r => indicator (Hit AspisRows40.FinalStarts.decFinal
        (classifier40 AspisOneTx.decodePairS) marked emptyTable r.1)) ≤
      (Q_H : ℚ)*capMax := by
  dsimp only
  rw [← operational_endpoint sample valid sim nc pc adv D d]
  apply paid_hit_count_mass _ _ capMax capMax_nonneg
  · intro a T own pend g hd
    exact (decFinal_le_charge40 AspisOneTx.decodePairS a T own pend g hd).trans
      (charge40_le_capMax a T)
  · exact experiment_count D d _ Q_H
      (game_count _ sim nc pc adv Q_H limit 0 [] [] 0 ⟨emptyTable,[],[]⟩)

/-- The exact KS scan partition now applies to the actual operational log.
The complementary branch still includes sampler and verifier starts. -/
theorem operational_scan_partition
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (valid : ∀ i s, ValidSample (sample i s))
    (sim : Seed → Public → History → Program Bytes State Reply)
    (nc pc : Nat → Seed) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State) :
    let marked := experiment D d (game (fun i s => publicOnly (sample i s)) sim nc pc
      adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    let log := (eval H (AspisRR.experiment D d (allSimGame sample sim nc pc adv
      0 [] [] 0 ⟨emptyTable,[],[]⟩))).1
    (∃ s ∈ AspisRR.KSSelectedScan.scan AspisRows40.FinalStarts.decFinal 0 emptyTable log,
      AspisRR.KSSelectedScan.siteHit AspisRows40.FinalStarts.decFinal
        (classifier40 AspisOneTx.decodePairS) s) ↔
      Hit AspisRows40.FinalStarts.decFinal (classifier40 AspisOneTx.decodePairS)
        marked emptyTable log ∨
      Hit AspisRows40.FinalStarts.decFinal (classifier40 AspisOneTx.decodePairS)
        (flip marked) emptyTable log := by
  dsimp only
  rw [← operational_endpoint sample valid sim nc pc adv D d]
  exact scan_partition _ _ _ _ H

/-- A sampler read is unpaid and is not a simulator read. This exact trace
identity prevents treating the complementary branch as S-only. It makes no
acceptance, extraction-failure or valid-sample claim. -/
theorem sampler_read_retained
    (a : Bytes) (x : Public) (f : Input) (H : Bytes → State) :
    let marked := game (fun (_ : Nat) (_ : Unit) => .ask a (fun _ => .done x))
      (fun _ _ _ => .done none) (fun _ => ()) (fun _ => ())
      (.prove_h 0 (fun _ => .output f)) 0 [] [] 0 ⟨emptyTable,[],[]⟩
    (eval H (erase marked)).1 = [(a,H a)] ∧ CountBound marked 0 ∧
      (eval H (erase marked)).2.hashCalls = 0 := by
  exact ⟨rfl,fun _ => trivial,rfl⟩

/-- If that sampler read completes a canonical bad chain in the retained
suffix, it is an unpaid hit despite the simulator making no queries. The
Start premise is a conditional interface diagnostic, not a KSFail witness. -/
theorem sampler_start_is_unpaid
    (dec : Dec X M C Bytes State Y)
    (bad : Prefix X M C → M → Table Bytes State → C → Prop)
    (a : Bytes) (x : Public) (f : Input) (H : Bytes → State)
    (start : Start dec bad emptyTable a [(a,H a)]) :
    let marked := game (fun (_ : Nat) (_ : Unit) => .ask a (fun _ => .done x))
      (fun _ _ _ => .done none) (fun _ => ()) (fun _ => ())
      (.prove_h 0 (fun _ => .output f)) 0 [] [] 0 ⟨emptyTable,[],[]⟩
    Hit dec bad (flip marked) emptyTable (eval H (erase marked)).1 := by
  exact Or.inl ⟨rfl,start⟩

#check @operational_paid_hit_mass
#print axioms operational_paid_hit_mass
#check @operational_scan_partition
#print axioms operational_scan_partition
#check @sampler_read_retained
#print axioms sampler_read_retained
#check @sampler_start_is_unpaid
#print axioms sampler_start_is_unpaid
end AspisRR.OperationalOrigins
end
