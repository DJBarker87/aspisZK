import AspisRR98SelectedOwner
import AspisRR86ConsumerRecheck

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round103
open Round98
open FS FS2 AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

theorem simulator_exclusion_at (H : Bytes → State) (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (honest : Round86.HonestCodeWellFormed4' code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := run H T
    (∀ K, firstReads emptyTable (eval K (erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (erase T)) coins →
    ¬ Round56.Collision iv Q z →
    ∀ (d : Nat), d < 8 → ∀ f ∈ Round72.cuts H T [] [],
      f.address = Round77.actualQueryInput D (Round56.oracle z) z.2.1.1.forgery d →
      f.origin ≠ .simulator := by
  intro G T z budget accepted noCollision d hd f cut address sim
  have coveredG := simCovered_game H n c sample code provider nc pc adv 0 [] [] 0
    ⟨emptyTable,[],[]⟩ (by intro a s hit; cases hit)
  have covered : SimCovered H T := by
    apply simCovered_seq H G _ coveredG
    intro a mem
    simp only [simInputs_seq,simInputs_lift,show VisitTrace.Origin.verifier ≠ .simulator by decide,
      ite_false,simInputs,List.append_nil] at mem
    cases mem
  obtain ⟨x,h,call,member,read⟩ := covered f.address (cut_simInput H T [] [] f cut sim)
  obtain ⟨v,vm,data⟩ := List.mem_map.mp member
  have callEq : v.call = call := congrArg (fun w : Public × History × JointCall SRun => w.2.2) data
  rw [← callEq] at read
  obtain ⟨av,mem,addr⟩ := List.mem_map.mp read
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  have pair : av = (f.address,av.2) := Prod.ext addr rfl
  rw [pair,address] at hit
  let J := Round56.oracle z
  have sameRun : run J T = z := Round37.replay_run T H
  have replay : eval J (erase T) = eval H (erase T) := by
    rw [← run_projection J T,← run_projection H T,sameRun]
  have ph := run_projection J T
  rw [sameRun] at ph
  have inputEq : (eval J (erase T)).2.1.forgery = z.2.1.1.forgery :=
    congrArg (fun r => r.2.1.forgery) ph.symm
  have hit' : v.call.log[i]? = some (Round77.actualQueryInput D J (eval J (erase T)).2.1.forgery d,av.2) := by
    rw [inputEq]; exact hit
  have cases' := Round86.queried_or_collision_corrected J iv n c Q sample code provider honest nc pc adv D
    budget (by change (eval J (erase T)).2.2 = true; rw [replay]; exact accepted.1) v
      (by change v ∈ (run J T).2.2.2; rw [sameRun]; exact vm) d hd i av.2 hit'
  rcases cases' with queried | collision
  · change (eval J (erase T)).2.1.forgery.statement ∈ (eval J (erase T)).2.1.queried at queried
    rw [replay] at queried
    exact accepted.2.1 queried
  · apply noCollision
    change BinCombinedMerkleCollision.Coll iv Q (eval J (erase T)) at collision
    have bad := (Round56.collision_actual iv Q T J).mpr collision
    rw [sameRun] at bad
    exact bad

#print axioms simulator_exclusion_at
end AspisRR.Round103
end
