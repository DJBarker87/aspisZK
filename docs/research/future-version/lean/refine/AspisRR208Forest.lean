import AspisRR208Root
import AspisRR207Terminal

/-! Round 208, item 1 (instance step): the sampled fresh chain of the `n`-call run on the
carrier `Fin n → FullTree TT` of round 197.

* `chainF` is round 207's `chainD` indexed by a function `f : Fin k → FullTree T`, stage `0`
  using `f 0` and the rest `fun i => f i.succ`; `chainD_eq_chainF` shows `chainD k c =
  chainF k (carEquiv T k c)`.
* `sampH_forest`: for every table, value, program, address function, update and final score,
  `sampH .. k .. = mean_{f : Fin k → FullTree T} chainF .. k f`.
* `fresh_chain_forest`: the instance at the staged oracle of round 203's `staged_fb_le_split`.
* `freshChainBound_of_forest`: `FreshChainBound C D eps` follows from the corresponding bound
  on the average over `(tau, labels, f)`, the carrier of round 197 with the roots still in
  place (the roots are separated by `AspisRR208Root.mean_roots`).
No restriction on the adversary's submissions or queries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round208
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round178 AspisRR.Round179 Round176.HashTree AspisRR.Round186
open AspisRR.Round191 AspisRR.Round195 AspisRR.Round196 AspisRR.Round197 AspisRR.Round198
open AspisRR.Round199 AspisRR.Round201 AspisRR.Round202 AspisRR.Round203 AspisRR.Round207
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

variable {Y Z : Type}

/-- Round 207's chain, the trees given as a function of the stage. -/
def chainF (T : Round176.HashTree) (installed : Table Bytes State) (bad : ℚ)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y) (fin : Y → Table Bytes State → ℚ) :
    (k : Nat) → (Fin k → FullTree T) → Y → Table Bytes State → ℚ
  | 0, _, y, cur => fin y cur
  | k + 1, f, y, cur =>
    lazyMean (mid y) cur (fun m =>
      let u := Round167.cacheWrites m.1 cur
      let s := projS (addr y m.2) installed T (f 0)
      let l := (PartialTree.log (addr y m.2) installed T s, PartialTree.root (addr y m.2) installed T s)
      if PartialFresh installed u l.1 then
        chainF T installed bad mid addr upd fin k (fun i => f i.succ) (upd y m l)
          (Round167.cacheWrites l.1 u)
      else bad)

theorem chainD_eq_chainF (T : Round176.HashTree) (installed : Table Bytes State) (bad : ℚ)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y) (fin : Y → Table Bytes State → ℚ) :
    ∀ (k : Nat) (c : Car T k) (y : Y) (cur : Table Bytes State),
      chainD T installed bad mid addr upd fin k c y cur =
        chainF T installed bad mid addr upd fin k (carEquiv T k c) y cur
  | 0, c, y, cur => rfl
  | k + 1, c, y, cur => by
    obtain ⟨t, c'⟩ := c
    show lazyMean (mid y) cur _ = lazyMean (mid y) cur _
    congr 1
    funext m
    have h0 : carEquiv T (k + 1) (t, c') 0 = t := rfl
    have h1 : (fun i : Fin k => carEquiv T (k + 1) (t, c') i.succ) = carEquiv T k c' :=
      funext fun i => rfl
    simp only [h0, h1]
    exact if_congr Iff.rfl (chainD_eq_chainF T installed bad mid addr upd fin k c' _ _) rfl

theorem sampH_forest (T : Round176.HashTree) (installed : Table Bytes State) (bad : ℚ)
    (mid : Y → Program Bytes State Z) (addr : Y → Z → Nat → Bytes)
    (upd : Y → View Bytes State Z → View Bytes State State → Y) (fin : Y → Table Bytes State → ℚ)
    (k : Nat) (y : Y) (cur : Table Bytes State) :
    sampH T installed bad mid addr upd k y cur fin =
      mean (fun f : Fin k → FullTree T => chainF T installed bad mid addr upd fin k f y cur) := by
  rw [trees_first_gen]
  rw [← mean_car_fun T k (fun f => chainF T installed bad mid addr upd fin k f y cur)]
  exact mean_congr fun c => chainD_eq_chainF T installed bad mid addr upd fin k c y cur

/-- The fresh chain of the `n`-call run at the staged oracle, as an average over the carrier
`Fin n → FullTree TT`. -/
theorem fresh_chain_forest {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder)
    (τ : Fin n → Coord) (labels : Fin (Bc n) → State) :
    sampH TT (stagedTau τ labels) 0 (midY (tapeOf τ)) (addrY (tapeOf τ)) updY n
        (St.fresh C 0 [] [] 0 Round168.Fixed.initial, []) (stagedTau τ labels)
        (finY (tapeOf τ) D (fbV labels D)) =
      mean (fun f : Fin n → FullTree TT =>
        chainF TT (stagedTau τ labels) 0 (midY (tapeOf τ)) (addrY (tapeOf τ)) updY
          (finY (tapeOf τ) D (fbV labels D)) n f
          (St.fresh C 0 [] [] 0 Round168.Fixed.initial, []) (stagedTau τ labels)) :=
  sampH_forest _ _ _ _ _ _ _ _ _ _

/-- `FreshChainBound` from a bound on the average over `(tau, labels, f)`. -/
theorem freshChainBound_of_forest {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder)
    (eps : ℚ)
    (h : mean (fun τ : Fin n → Coord =>
      if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 then
        mean (fun labels : Fin (Bc n) → State =>
          mean (fun f : Fin n → FullTree TT =>
            chainF TT (stagedTau τ labels) 0 (midY (tapeOf τ)) (addrY (tapeOf τ)) updY
              (finY (tapeOf τ) D (fbV labels D)) n f
              (St.fresh C 0 [] [] 0 Round168.Fixed.initial, []) (stagedTau τ labels)))
      else 0) ≤ eps) :
    FreshChainBound C D eps := by
  unfold FreshChainBound
  refine le_trans (le_of_eq ?_) h
  refine mean_congr fun τ => ?_
  by_cases hτ : GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2
  · simp only [hτ, and_self, ite_true]
    exact mean_congr fun labels => fresh_chain_forest C D τ labels
  · simp only [hτ, ite_false]

/-- The two subtrees of the tree `TT` of height 18. -/
abbrev TTl : Round176.HashTree := Round176.HashTree.perfect 17 (2 * 0)
abbrev TTr : Round176.HashTree := Round176.HashTree.perfect 17 (2 * 0 + 1)

theorem TT_node : TT = .node TTl TTr := rfl

/-- `FreshChainBound` from a bound on the average over `(tau, labels)`, the root-free
children of the `n` trees, and independently their `n` roots. -/
theorem freshChainBound_of_roots {n : Nat} (C : CampN n) (D : LiteralByteProtocol.Decoder)
    (eps : ℚ)
    (h : mean (fun τ : Fin n → Coord =>
      if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 then
        mean (fun labels : Fin (Bc n) → State =>
          mean (fun y : Fin n → RChildren TTl TTr =>
            mean (fun ρ : Fin n → State =>
              chainF TT (stagedTau τ labels) 0 (midY (tapeOf τ)) (addrY (tapeOf τ)) updY
                (finY (tapeOf τ) D (fbV labels D)) n (rPackN y ρ)
                (St.fresh C 0 [] [] 0 Round168.Fixed.initial, []) (stagedTau τ labels))))
      else 0) ≤ eps) :
    FreshChainBound C D eps := by
  refine freshChainBound_of_forest C D eps (le_trans (le_of_eq ?_) h)
  refine mean_congr fun τ => ?_
  by_cases hτ : GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2
  · simp only [hτ, and_self, ite_true]
    refine mean_congr fun labels => ?_
    exact mean_roots (l := TTl) (r := TTr) _
  · simp only [hτ, ite_false]

#print axioms freshChainBound_of_roots

#print axioms chainD_eq_chainF
#print axioms sampH_forest
#print axioms fresh_chain_forest
#print axioms freshChainBound_of_forest
end AspisRR.Round208
end
