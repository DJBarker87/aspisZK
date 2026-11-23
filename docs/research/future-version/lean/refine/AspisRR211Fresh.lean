import AspisRR211Chain

/-! Round 211, item 3 (the fresh-chain bound).

`freshChainBound_of_budget`: `FreshChainBound C D (threeTermN n W Q)` for every campaign `C` and
decoder `D`, under the named query-count premise `RefBudget C D Q W`: on every oracle and for every root
vector the reference run (`refProg`: the adversary's own reads with the published replies as functions of
the roots, the public reads of the published code, and the verifier) makes at most `Q` first reads
and at most `W` distinct label windows.
The proof composes `chain_le_ref` (round 211) for every carrier point, `capped_hit_law`
(round 182) for the cap, and `kernel_XN_dict` (round 210) for the three terms, after separating the
roots (`freshChainBound_of_root_roots`, round 209).
`RefBudget` constrains only how many reads the adversary makes; it is the query-count budget, not a
restriction on what the adversary submits or queries. Its derivation from round 203's `AdvBudgetN` is
not proved here.
No other restriction on the adversary. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round211
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round178 AspisRR.Round179 Round176.HashTree AspisRR.Round186
open AspisRR.Round191 AspisRR.Round195 AspisRR.Round196 AspisRR.Round197
open AspisRR.Round198 AspisRR.Round199 AspisRR.Round201 AspisRR.Round202 AspisRR.Round203
open AspisRR.Round207 AspisRR.Round208 AspisRR.Round209 AspisRR.Round210
attribute [local instance] Classical.propDecidable

/-- The reference run makes at most `Q` first reads and `W` distinct windows, on every oracle and
for every vector of roots. -/
def RefBudget {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder) (Q W : Nat) : Prop :=
  ∀ (ρ : Nat → State) (J : Bytes → State),
    firstReads emptyTable
        (eval J (refProg ρ D n (toR (St.fresh C 0 [] [] 0 Round168.Fixed.initial)))).1 ≤ Q ∧
    Round178.distinctW
        (eval J (refProg ρ D n (toR (St.fresh C 0 [] [] 0 Round168.Fixed.initial)))).1 ≤ W

def rootFn {n : Nat} (ρ : Fin n → State) : Nat → State := fun c => if h : c < n then ρ ⟨c, h⟩ else 0

def tauSalt (n : Nat) : (Fin n → Coord) ≃ (Fin n → State) × SaltN n where
  toFun τ := (fun j => (τ j).1, fun p => (τ p.1).2 p.2)
  invFun p := fun j => (p.1 j, fun i => p.2 (j, i))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The carrier point of a tape-and-salts coordinate vector, labels, root-free children and roots. -/
noncomputable def xOf {n : Nat} (τ : Fin n → Coord) (lab : Fin (Bc n) → State)
    (y : Fin n → RChildren TTl TTr) (ρ : Fin n → State) : XN n TT :=
  ((fun j => (τ j).1), ((fun p => (τ p.1).2 p.2), (lab, (rPackN y ρ : Fin n → FullTree TT))))

theorem ρx_xOf {n : Nat} (τ : Fin n → Coord) (lab : Fin (Bc n) → State)
    (y : Fin n → RChildren TTl TTr) (ρ : Fin n → State) : ρx (xOf τ lab y ρ) = rootFn ρ := by
  funext c
  by_cases h : c < n
  · simp only [ρx, rootFn, dif_pos h]
    rfl
  · simp only [ρx, rootFn, dif_neg h]

theorem exists_mem_pair (L : List (Bytes × State)) (P : Bytes → Prop) :
    (∃ e ∈ L, P e.1) ↔ ∃ input answer, (input, answer) ∈ L ∧ P input :=
  ⟨fun ⟨e, he, hp⟩ => ⟨e.1, e.2, he, hp⟩, fun ⟨i, a, h, hp⟩ => ⟨(i, a), h, hp⟩⟩

theorem chain_pointwise {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder)
    (τ : Fin n → Coord) (lab : Fin (Bc n) → State) (y : Fin n → RChildren TTl TTr)
    (ρ : Fin n → State)
    (hgood : GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2) :
    chainF TT (stagedTau τ lab) 0 (midRY (tapeOf τ)) (addrY (tapeOf τ)) updRY
        (finR (tapeOf τ) D (fbV lab D)) n (rPackN y ρ)
        (St.fresh C 0 [] [] 0 Round168.Fixed.initial, []) (stagedTau τ lab) ≤
      lazyMean (refProg (rootFn ρ) D n (toR (St.fresh C 0 [] [] 0 Round168.Fixed.initial)))
        emptyTable (fun s => if ∃ e ∈ s.1, DangerN TT (xOf τ lab y ρ) e.1 then (1 : ℚ) else 0) := by
  have h := chain_le_ref (xOf τ lab y ρ) D hgood.1 hgood.2 n (xOf τ lab y ρ).2.2.2
    (St.fresh C 0 [] [] 0 Round168.Fixed.initial, []) (stagedTau τ lab) emptyTable []
    ⟨le_refl _, fun i => ⟨by have := i.isLt; omega, congrArg _ (Fin.ext (by simp))⟩,
      show _ ∧ _ ∧ _ from ⟨(initial_inv C).1, (initial_inv C).2, trivial⟩, rfl,
      fun _ _ h => h, fun b hb => staged_agree_empty (xOf τ lab y ρ) b hb,
      InsRel.nil, fun e he => absurd he (by simp)⟩
  rw [ρx_xOf] at h
  simp only [List.nil_append] at h
  exact h


/-- The chain value of round 209, at the carrier coordinates. -/
noncomputable def Ch {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder)
    (τ : Fin n → Coord) (lab : Fin (Bc n) → State) (y : Fin n → RChildren TTl TTr)
    (ρ : Fin n → State) : ℚ :=
  chainF TT (stagedTau τ lab) 0 (midRY (tapeOf τ)) (addrY (tapeOf τ)) updRY
    (finR (tapeOf τ) D (fbV lab D)) n (rPackN y ρ)
    (St.fresh C 0 [] [] 0 Round168.Fixed.initial, []) (stagedTau τ lab)

/-- The danger mass of the reference run, for a good tape-and-salts vector. -/
noncomputable def Rf {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder)
    (τ : Fin n → Coord) (lab : Fin (Bc n) → State) (y : Fin n → RChildren TTl TTr)
    (ρ : Fin n → State) : ℚ :=
  if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 then
    lazyMean (refProg (rootFn ρ) D n (toR (St.fresh C 0 [] [] 0 Round168.Fixed.initial)))
      emptyTable (fun s => if ∃ e ∈ s.1, DangerN TT (xOf τ lab y ρ) e.1 then (1 : ℚ) else 0)
  else 0

theorem mean4_reorder {A B C R : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype R]
    (F : A → B → C → R → ℚ) :
    mean (fun a => mean (fun b => mean (fun c => mean (fun r => F a b c r)))) =
    mean (fun r => mean (fun a => mean (fun b => mean (fun c => F a b c r)))) := by
  have s1 : ∀ a b, mean (fun c => mean (fun r => F a b c r)) =
      mean (fun r => mean (fun c => F a b c r)) := fun a b => mean_comm (fun c r => F a b c r)
  have s2 : ∀ a, mean (fun b => mean (fun r => mean (fun c => F a b c r))) =
      mean (fun r => mean (fun b => mean (fun c => F a b c r))) :=
    fun a => mean_comm (fun b r => mean (fun c => F a b c r))
  have s3 := mean_comm (fun a r => mean (fun b => mean (fun c => F a b c r)))
  calc _ = mean (fun a => mean (fun b => mean (fun r => mean (fun c => F a b c r)))) :=
        mean_congr fun a => mean_congr fun b => s1 a b
    _ = mean (fun a => mean (fun r => mean (fun b => mean (fun c => F a b c r)))) :=
        mean_congr fun a => s2 a
    _ = _ := s3

theorem mean_tau_split {n : Nat} (Φ : (Fin n → Coord) → ℚ) :
    mean Φ = mean (fun a : Fin n → State => mean (fun s : SaltN n => Φ ((tauSalt n).symm (a, s)))) := by
  rw [← mean_equiv (tauSalt n).symm Φ]
  exact mean_prod (fun a s => Φ ((tauSalt n).symm (a, s)))

theorem kernel_ref {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder) (W Q : Nat)
    (hb : RefBudget C D Q W) (ρ0 : Fin n → State) :
    mean (fun τ : Fin n → Coord => mean (fun lab : Fin (Bc n) → State =>
      mean (fun y : Fin n → RChildren TTl TTr => Rf C D τ lab y ρ0))) ≤ threeTermN n W Q := by
  have k := kernel_XN_dict (n := n) (l := TTl) (r := TTr) AspisRR.Round186.perfect18_internal
    (fun x => GoodTape n (tapeOf (tauX x)) ∧ Function.Injective (tauEquiv n (tauX x)).2)
    (fun _ _ _ _ _ _ => Iff.rfl) W Q
    (refProg (rootFn ρ0) D n (toR (St.fresh C 0 [] [] 0 Round168.Fixed.initial))) emptyTable ρ0
  rw [mean_tau_split]
  refine le_trans (le_of_eq ?_) k
  refine mean_congr fun a => mean_congr fun s => mean_congr fun lab => mean_congr fun y => ?_
  unfold Rf
  by_cases hg : GoodTape n (tapeOf ((tauSalt n).symm (a, s))) ∧
      Function.Injective (tauEquiv n ((tauSalt n).symm (a, s))).2
  · rw [if_pos hg]
    have hc := Round182.capped_hit_law
      (refProg (rootFn ρ0) D n (toR (St.fresh C 0 [] [] 0 Round168.Fixed.initial))) emptyTable Q W
      (DangerN TT (xOf ((tauSalt n).symm (a, s)) lab y ρ0)) (fun J => hb (rootFn ρ0) J)
    have hfun : (fun s' : View Bytes State (Outcome × Bool) =>
        if ∃ e ∈ s'.1, DangerN TT (xOf ((tauSalt n).symm (a, s)) lab y ρ0) e.1 then (1 : ℚ) else 0) =
        fun r => if ∃ input answer, (input, answer) ∈ r.1 ∧
          DangerN TT (xOf ((tauSalt n).symm (a, s)) lab y ρ0) input then (1 : ℚ) else 0 :=
      funext fun s' => if_congr (exists_mem_pair _ _) rfl rfl
    rw [hfun, hc]
    congr 1
    funext z
    have hg' : GoodTape n (tapeOf (tauX (T := Round176.HashTree.node TTl TTr)
        (a, s, lab, rPackN y ρ0))) ∧
        Function.Injective (tauEquiv n (tauX (T := Round176.HashTree.node TTl TTr)
          (a, s, lab, rPackN y ρ0))).2 := hg
    simp only [eq_true hg', true_and]
    rfl
  · rw [if_neg hg]
    symm
    convert FS.lazyMean_const (Round182.budgetReference Q W []
      (refProg (rootFn ρ0) D n (toR (St.fresh C 0 [] [] 0 Round168.Fixed.initial)))) emptyTable
      (0 : ℚ) using 2
    funext z
    exact if_neg (fun h => hg h.1)

#print axioms chain_pointwise
#print axioms kernel_ref
#print axioms mean4_reorder
#print axioms mean_tau_split

theorem freshChainBound_of_budget {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder)
    (W Q : Nat) (hb : RefBudget C D Q W) : FreshChainBound C D (threeTermN n W Q) := by
  refine freshChainBound_of_root_roots C D _ ?_
  have step : ∀ τ : Fin n → Coord,
      (if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 then
        mean (fun lab : Fin (Bc n) → State => mean (fun y : Fin n → RChildren TTl TTr =>
          mean (fun ρ : Fin n → State => Ch C D τ lab y ρ))) else 0) ≤
      mean (fun lab : Fin (Bc n) → State => mean (fun y : Fin n → RChildren TTl TTr =>
          mean (fun ρ : Fin n → State => Rf C D τ lab y ρ))) := by
    intro τ
    by_cases hg : GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2
    · rw [if_pos hg]
      refine FS.mean_mono fun lab => FS.mean_mono fun y => FS.mean_mono fun ρ => ?_
      unfold Ch Rf
      rw [if_pos hg]
      exact chain_pointwise C D τ lab y ρ hg
    · rw [if_neg hg]
      have h0 : ∀ lab y ρ, Rf C D τ lab y ρ = 0 := fun lab y ρ => by unfold Rf; rw [if_neg hg]
      simp only [h0, mean_const, le_refl]
  refine le_trans (FS.mean_mono step) ?_
  refine le_trans (le_of_eq (mean4_reorder (fun τ lab y ρ => Rf C D τ lab y ρ))) ?_
  refine le_trans (FS.mean_mono (fun ρ0 => kernel_ref C D W Q hb ρ0)) ?_
  exact le_of_eq (mean_const _)

/-- The N-call END bound of round 207, with `FreshChainBound` discharged at
`eps = threeTermN n W Q` under the query-count premise `RefBudget`. -/
theorem RR_end_N_ref {n : Nat} (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q_H : Nat)
    (coins : HonestIdeal.Coins)
    (address : (Fin n → State) → Fin (n * 262144) → Bytes)
    (coord : (Fin n → State) → Fin (n * 262144) →
      CommitmentId × PVSim.Round23.Provenance.Tree × Nat)
    (Qv : Nat → Nat)
    (viewBudget : ∀ (H' : Bytes → State) (t : Nat → State) (m : Nat), m < n →
      (viewN t H' C m).1.length ≤ Qv m)
    (advBudget : AdvBudgetN C Q_H)
    (inventory : ∀ t : Fin n → State, Function.Injective t →
      Round160.FreshSaltInventory (genN (extTape t) C D) (n * 262144) (address t) (coord t))
    (W Q : Nat) (hb : RefBudget C D Q W) :
    mean (fun t : Fin n → State => weakMass (erase (genN (extTape t) C D))) ≤
      mean (fun t : Fin n → State => if Function.Injective t then
        lazyMean (erase (genN (extTape t) C D)) emptyTable
          (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (genN (extTape t) C D))))
        else 0) +
      ((Q_H + QSc n + 1111 : Nat) : ℚ) * ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      (threeTermN n W Q + ∑ j ∈ Finset.range n,
        ((((Qv j : ℚ) + (Qv j : ℚ) * 262142) / (2 : ℚ)^256 + (Qv j : ℚ) * 262143 / (2 : ℚ)^256) +
        (((Qv j : ℚ) + (Qv j : ℚ) * 262142) / (2 : ℚ)^256 + (Qv j : ℚ) * 2 / (2 : ℚ)^256) +
          (Round160.duplicateEps 262142 + AspisRR.Round206.Pal / (2 : ℚ)^256))) +
      Round159.collisionEps (QN n Q_H) +
      ∑ m : Fin n, ((Qv m : ℚ) + (KK : ℚ) * Qv m) / (2 : ℚ)^256 +
      (n.choose 2 : ℚ) / (2 : ℚ)^256 :=
  RR_end_N_of_fresh C D iv Q_H coins address coord Qv viewBudget advBudget inventory
    (threeTermN n W Q) (freshChainBound_of_budget C D W Q hb)

#print axioms freshChainBound_of_budget
#print axioms RR_end_N_ref
end AspisRR.Round211
end
