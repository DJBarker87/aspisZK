import AspisRR220Cross

/-! Round 222, item 2 (bridge): two chains of one log that read the same address as the step of
their last phase.  This is `AspisRR.Round220.chain_binding_cross` with the equal-state premise
replaced by equal last addresses (the answers are equal because the log is consistent), in the
form the forged row frames of `genN_forged_rows_chained` and the honest calls' chains
(`joint_log_chained`) need.  The phase bound `n, m <= 64` is that of round 220: the forged rows 32
to 39 sit at phases 73 to 88 and are NOT covered; extending `chain_binding_cross` to phase 88
(the `resume32` case) is the next obligation. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round222
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.Round77

theorem chain_last_binding {O : Type} (iv : State) (Q : Nat)
    (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : FS.firstReads (fun _ => none) v.1 ≤ Q)
    (x y : AspisRR.Public) (c1 c2 : State) (p q : Nat → Bytes) (n m i k : Nat) (s t : State)
    (hn : n ≤ 64) (hm : m ≤ 64)
    (cl : ChainAt x v.1 c1 p n i s) (cr : ChainAt y v.1 c2 q m k t)
    (a : Bytes) (hi : v.1[i]? = some (a, s)) (hk : v.1[k]? = some (a, t)) :
    (n = m ∧ x.pubBytes = y.pubBytes ∧ c1 = c2 ∧ (55 ≤ n → x.tag = y.tag)) ∨
      AspisR1.BinCombinedMerkleCollision.Coll iv Q v ∨ AspisRR.Round220.DomainPrefixAnswer v.1 := by
  have hs : s = H a := consistent (a, s) (List.mem_of_getElem? hi)
  have ht : t = H a := consistent (a, t) (List.mem_of_getElem? hk)
  exact AspisRR.Round220.chain_binding_cross iv Q H v consistent budget x y v.1 v.1
    (fun a h => h) (fun a h => h) rfl rfl c1 c2 p q n m i k s t hn hm cl cr (hs.trans ht.symm)

#print axioms chain_last_binding
end AspisRR.Round222
end
