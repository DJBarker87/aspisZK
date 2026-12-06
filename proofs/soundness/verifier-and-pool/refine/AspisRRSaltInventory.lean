import AspisRR207Terminal

/-! RR-SALT round 1, item 1 (obligation 14): the fresh-salt inventory of the `N`-call consumer.

For every campaign `C : CampN n`, decoder `D` and injective seed vector `t : Fin n → State`,
`Round160.FreshSaltInventory (genN (extTape t) C D) (n * 262144) (addressN t) coordN` holds:

* the address map `addressN t (m, p) = deriveN (extTape t) m p` is injective, from round 196's
  `deriveN_inj` (via `addrFin_inj`) and injectivity of the seed vector; the number of calls
  enters only through the seed-collision term `C(n,2)/2^256` of `seeds_not_injective`, which
  is already charged once by `RR_end_collision_partition_N_average_term`;
* every honest save of every visit of the run is the leaf at position `p` of some call
  `m < n`, its salt is the oracle answer at `deriveN (extTape t) m p` (the history table
  holds the sampler's answers, `canon_table`), and that read is in the log (it is a sampler
  entry of call `m`).

Nothing restricts what the adversary submits or queries. No new charged term.
`RR_end_N_of_fresh_inventory` is round 207's `RR_end_N_of_fresh` with the inventory premise
removed; its remaining premises are the two query budgets and `FreshChainBound`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round191 AspisRR.Round195 AspisRR.Round196 AspisRR.Round203 AspisRR.Round206
attribute [local instance] Classical.propDecidable

/-- The derivation address of the `i`-th (call, position) pair, for the seed vector `t`. -/
def addressN {n : Nat} (t : Fin n → State) : Fin (n * 262144) → Bytes :=
  addrFin (extTape t)

/-- The save coordinate of the `i`-th (call, position) pair. -/
def coordN {n : Nat} (i : Fin (n * 262144)) : CommitmentId × Tree × Nat :=
  ((baseN (finProdFinEquiv.symm i).1).instanceId, Tree.C1, (finProdFinEquiv.symm i).2)

theorem addressN_injective {n : Nat} (t : Fin n → State) (ht : Function.Injective t) :
    Function.Injective (addressN t) :=
  addrFin_inj (extTape t) ((goodTape_extTape t).mpr ht)

theorem addressN_apply {n : Nat} (t : Fin n → State) (m : Fin n) (p : Fin 262144) :
    addressN t (finProdFinEquiv (m, p)) = deriveN (extTape t) m p := by
  simp only [addressN, addrFin, pairAddr, Equiv.symm_apply_apply]

theorem coordN_apply {n : Nat} (m : Fin n) (p : Fin 262144) :
    coordN (finProdFinEquiv (m, p)) = ((baseN m).instanceId, Tree.C1, p.val) := by
  simp only [coordN, Equiv.symm_apply_apply]

theorem fresh_salt_inventoryN {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder)
    (t : Fin n → State) (ht : Function.Injective t) :
    Round160.FreshSaltInventory (genN (extTape t) C D) (n * 262144) (addressN t) coordN := by
  refine ⟨addressN_injective t ht, ?_⟩
  intro K tr l saved
  obtain ⟨m0, h0, lt0, hr0, hl0, hpos0, hid0, htr⟩ := saved_exactN (extTape t) C D K tr l saved
  obtain ⟨V, pre, post, S, CL, v0, lg, og, eqb, lt, hCL, hS, hl, hpos⟩ :=
    saved_block (extTape t) C D K tr l saved
  generalize hm : (pre.filter Blk.isCall).length = m at lt hCL hS hl
  have lpos : l.position < 262144 := by norm_num at hpos; exact hpos
  have hinst : l.instanceId = (baseN m).instanceId := by rw [hl]; rfl
  have mm : m0 = m := by
    have := congrArg CommitmentId.attempt (hid0.symm.trans hinst)
    exact this
  have hderive : (deriveN (extTape t) m l.position, K (deriveN (extTape t) m l.position)) ∈ S := by
    rw [hS, sampleN_eval]
    apply List.mem_append_left
    apply List.mem_map.mpr
    refine ⟨deriveN (extTape t) m l.position, ?_, rfl⟩
    unfold inputsN
    exact List.mem_ofFn.mpr ⟨⟨l.position, lpos⟩, rfl⟩
  have hderive' : deriveN (extTape t) m l.position ∈ S.map Prod.fst :=
    List.mem_map.mpr ⟨_, hderive, rfl⟩
  have hmem : Blk.call S CL v0 ∈ cb (extTape t) K C := by rw [eqb]; simp
  have htab := canon_table (extTape t) K C 0 Round168.Fixed.initial S CL v0 hmem _ hderive'
  have hsalt : l.salt = K (deriveN (extTape t) m l.position) := by
    have ea : (baseN m).instanceId.attempt = m := rfl
    have e1 : l.salt = saltsN (extTape t) v0.history (baseN m) l.position := by
      conv_lhs => rw [hl]
      rfl
    rw [e1]
    simp only [saltsN, ea, htab, Option.getD_some]
  let i : Fin (n * 262144) := finProdFinEquiv (⟨m, lt⟩, ⟨l.position, lpos⟩)
  have hadd : addressN t i = deriveN (extTape t) m l.position :=
    addressN_apply t ⟨m, lt⟩ ⟨l.position, lpos⟩
  refine ⟨i, ?_, ?_, ?_⟩
  · rw [coordN_apply]
    simp only [Round67.coordinate, hinst, htr]
  · rw [hadd]; exact hsalt
  · rw [hadd, lg, eqb]
    apply List.mem_append_left
    simp only [List.flatMap_append, List.flatMap_cons, Blk.log, List.mem_append]
    exact Or.inr (Or.inl (Or.inl hderive))

/-- Round 207's `RR_end_N_of_fresh` with the fresh-salt inventory discharged. -/
theorem RR_end_N_of_fresh_inventory {n : Nat} (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q_H : Nat)
    (coins : HonestIdeal.Coins)
    (Qv : Nat → Nat)
    (viewBudget : ∀ (H' : Bytes → State) (t : Nat → State) (m : Nat), m < n →
      (viewN t H' C m).1.length ≤ Qv m)
    (advBudget : AdvBudgetN C Q_H)
    (eps : ℚ) (fresh : AspisRR.Round207.FreshChainBound C D eps) :
    mean (fun t : Fin n → State => weakMass (erase (genN (extTape t) C D))) ≤
      mean (fun t : Fin n → State => if Function.Injective t then
        lazyMean (erase (genN (extTape t) C D)) emptyTable
          (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (genN (extTape t) C D))))
        else 0) +
      ((Q_H + QSc n + 1111 : Nat) : ℚ) * ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      (eps + ∑ j ∈ Finset.range n,
        ((((Qv j : ℚ) + (Qv j : ℚ) * 262142) / (2 : ℚ)^256 + (Qv j : ℚ) * 262143 / (2 : ℚ)^256) +
        (((Qv j : ℚ) + (Qv j : ℚ) * 262142) / (2 : ℚ)^256 + (Qv j : ℚ) * 2 / (2 : ℚ)^256) +
          (Round160.duplicateEps 262142 + Pal / (2 : ℚ)^256))) +
      Round159.collisionEps (QN n Q_H) +
      ∑ m : Fin n, ((Qv m : ℚ) + (KK : ℚ) * Qv m) / (2 : ℚ)^256 +
      (n.choose 2 : ℚ) / (2 : ℚ)^256 :=
  AspisRR.Round207.RR_end_N_of_fresh C D iv Q_H coins (fun t => addressN t) (fun _ => coordN)
    Qv viewBudget advBudget (fun t ht => fresh_salt_inventoryN C D t ht) eps fresh

#print axioms addressN_injective
#print axioms fresh_salt_inventoryN
#print axioms RR_end_N_of_fresh_inventory
end AspisRR.RoundSalt
end
