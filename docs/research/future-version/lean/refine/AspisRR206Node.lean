import AspisRR206Addr
import AspisRR196_193Marginal

/-! Round 206, item 1: `NHe` at the complete-oracle level, with the budget premise.

`NHterm C tau H m labels` is the first summand of round 205's `sfail_le_events` at stage `m`:
the mass over the independent tree cells of "a node address of the tree is a key of the log of
`PRE C (tapeOf tau) m` on the complete staged oracle `Kst tau labels H`".

* `NHm a st vw`: the mass, over the cells of the partial tree at the installed table `st` and
  leaf addresses `a`, of "some address of `vw` is a node address of the tree".
* `NHm_append`: keys of 138 bytes or none (the sampler segment) never change `NHm`.
* `lookup_hidden`, `lookup_none`: the staged table has the label of hidden leaf `(a, p)`,
  `p >= 2`, at `LA ((tau a).2 p)` and no entry at positions `0, 1`.
* `nh_pointwise`: for good tape and injective salts, `NHterm` at the labels of `lb` is at most the
  indicator of `TouchLab` plus `Gf` at the zeroed block of call `m` and the block `lb m`.
* `inner_bound`: for a fixed zeroed block, the mean of `Gf` over the block of call `m` is at most
  `Q * 262143 / 2^256` (round 201's `nodeHit_partial`).
* `nhe_mass`: the bound over the tape-and-salt average and the label average:
  `(Q + Q * 262142) / 2^256` (round 199's `touch_mass`) `+ Q * 262143 / 2^256`.
The budget premise is the one of `touch_mass`: every view before call `m` has at most `Q`
entries. No restriction on what the adversary submits or queries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round206
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round178 AspisRR.Round179 Round176.HashTree
open AspisRR.Round186 AspisRR.Round191 AspisRR.Round195 AspisRR.Round196 AspisRR.Round197
open AspisRR.Round198 AspisRR.Round199
open AspisRR.Round201 AspisRR.Round202 AspisRR.Round204 AspisRR.Round205
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

/-! ### Node addresses have 65 bytes -/

theorem nodeInputsP_len (a : Nat → Bytes) (t : Table Bytes State) :
    ∀ (tree : Round176.HashTree) (s : PartialTree.Samples a t tree),
      ∀ x ∈ nodeInputsP a t tree s, x.length = 65
  | .leaf _, _, x, hx => by simp [nodeInputsP] at hx
  | .node l r, s, x, hx => by
    simp only [nodeInputsP, List.mem_append, List.mem_singleton] at hx
    rcases hx with (h | h) | h
    · exact nodeInputsP_len a t l s.1 x h
    · exact nodeInputsP_len a t r s.2.1 x h
    · subst h
      have hl : (bytes (PartialTree.root a t l s.1)).length = 32 := by simp [bytes]
      have hr : (bytes (PartialTree.root a t r s.2.1)).length = 32 := by simp [bytes]
      simp only [Fixed.nodeAddress, List.length_append, List.length_singleton, hl, hr]

theorem stepP_len (tape : Nat → State) (K : Bytes → State) (a : Nat) :
    ∀ e ∈ (stepP tape K a).1, e.1.length ≠ 65 := by
  intro e he
  unfold stepP at he
  rw [sampleN_eval] at he
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at he
  rcases he with ⟨z, hz, rfl⟩ | rfl
  · unfold inputsN at hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    simp only [deriveN_length]
    omega
  · simp

/-! ### The mass of a node hit -/

def NHm (a : Nat → Bytes) (st : Table Bytes State) (vw : List Bytes) : ℚ :=
  mean (fun s : PartialTree.Samples a st TT =>
    if ∃ x ∈ vw, x ∈ nodeInputsP a st TT s then (1 : ℚ) else 0)

theorem NHm_nonneg (a : Nat → Bytes) (st : Table Bytes State) (vw : List Bytes) :
    0 ≤ NHm a st vw := by
  have h : mean (fun _ : PartialTree.Samples a st TT => (0 : ℚ)) ≤ NHm a st vw :=
    FS.mean_mono (fun s => by split <;> norm_num)
  rwa [mean_const] at h

theorem NHm_le_one (a : Nat → Bytes) (st : Table Bytes State) (vw : List Bytes) :
    NHm a st vw ≤ 1 := by
  have h : NHm a st vw ≤ mean (fun _ : PartialTree.Samples a st TT => (1 : ℚ)) :=
    FS.mean_mono (fun s => by split <;> norm_num)
  rwa [mean_const] at h

theorem NHm_append (a : Nat → Bytes) (st : Table Bytes State) (A B : List Bytes)
    (hB : ∀ y ∈ B, y.length ≠ 65) : NHm a st (A ++ B) = NHm a st A := by
  unfold NHm
  apply mean_congr
  intro s
  have iff : (∃ x ∈ A ++ B, x ∈ nodeInputsP a st TT s) ↔ (∃ x ∈ A, x ∈ nodeInputsP a st TT s) :=
    ⟨fun ⟨x, hx, hn⟩ => ⟨x, (List.mem_append.mp hx).resolve_right
        (fun hb => hB x hb (nodeInputsP_len a st TT s x hn)), hn⟩,
     fun ⟨x, hx, hn⟩ => ⟨x, List.mem_append_left _ hx, hn⟩⟩
  exact if_congr iff rfl rfl

/-! ### The staged table at the leaf addresses of call `a` -/

section Lookup
variable {n : Nat} (τ : Fin n → Coord)

theorem lookup_hidden (inj : Function.Injective (tauEquiv n τ).2) (labels : Fin (Bc n) → State)
    (a : Fin n) (p : Fin KK) (h : 2 ≤ p.val) :
    stagedTau τ labels (LA ((τ a).2 p)) = some (labels (hiddenN n a p h)) := by
  unfold stagedTau stagedT
  have := Round102.install_at (hidAddr n (tauEquiv n τ).2) (hidAddr_injective n _ inj) labels
    (Round102.install (addrFin (tapeOf τ)) (tauEquiv n τ).2 emptyTable) (hiddenN n a p h)
  unfold hidAddr at this
  rw [hcN_hiddenN, vals_eq] at this
  exact this

theorem lookup_none (inj : Function.Injective (tauEquiv n τ).2) (labels : Fin (Bc n) → State)
    (a : Fin n) (p : Fin KK) (h : p.val < 2) :
    stagedTau τ labels (LA ((τ a).2 p)) = none := by
  unfold stagedTau stagedT
  have h1 : ∀ j : Fin (Bc n), hidAddr n (tauEquiv n τ).2 j ≠ LA ((τ a).2 p) := by
    intro j e
    unfold hidAddr at e
    have e2 := LA_injective e
    rw [← vals_eq τ a p] at e2
    have e3 := inj e2
    have v := congrArg Fin.val e3
    rw [hcN_val, finProdFinEquiv_apply_val] at v
    have : j.val < n * 262142 := j.isLt
    have hp : p.val < 262144 := p.isLt
    simp only [KK] at v
    omega
  have h2 : ∀ c : Fin (n * KK), addrFin (tapeOf τ) c ≠ LA ((τ a).2 p) := by
    intro c e
    have l := congrArg List.length e
    rw [addrFin_length, LA_length] at l
    omega
  rw [Round102.install_outside _ _ _ _ h1, Round102.install_outside _ _ _ _ h2]
  rfl

end Lookup

/-! ### The leaf value family -/

def lvB (c : Fin 262142 → State) (p : Nat) (x : State) : State :=
  if h : 2 ≤ p ∧ p < KK then c ⟨p - 2, by have := h.2; simp only [KK] at this; omega⟩ else x

theorem lvB_uni (p : Nat) :
    Uni (fun q : (Fin 262142 → State) × State => lvB q.1 p q.2) := by
  by_cases h : 2 ≤ p ∧ p < KK
  · have e : (fun q : (Fin 262142 → State) × State => lvB q.1 p q.2) =
        (fun s : Fin 262142 → State => s ⟨p - 2, by have := h.2; simp only [KK] at this; omega⟩) ∘
          Prod.fst := by
      funext q
      exact dif_pos h
    rw [e]
    exact uni_comp mp_fst (uni_coord _)
  · have e : (fun q : (Fin 262142 → State) × State => lvB q.1 p q.2) =
        (id : State → State) ∘ Prod.snd := by
      funext q
      exact dif_neg h
    rw [e]
    exact uni_comp mp_snd uni_id

/-! ### The quantities -/

section Node
variable {n : Nat} (C : CampN n) (τ : Fin n → Coord) (H : Bytes → State) (m : Fin n)

/-- The block of call `m` set to zero. -/
def Zb : Fin 262142 → State := fun _ => 0

/-- The leaf address function of the chain at the label blocks `lb`. -/
def aOf (lb : Fin n → Fin 262142 → State) : Nat → Bytes :=
  addrY (tapeOf τ) (eval (Kl τ H lb) (PRE C (tapeOf τ) m.val)).2.1
    (eval (Kl τ H lb) (PRE C (tapeOf τ) m.val)).2.2

/-- The mass of a node hit by the keys of the view before call `m`, the leaf block of call `m`
being `c`. -/
def Gf (lb0 : Fin n → Fin 262142 → State) (c : Fin 262142 → State) : ℚ :=
  NHm (aOf C τ H m lb0) (stagedTau τ (labsOf (Function.update lb0 m c)))
    ((viewN (tapeOf τ) (Kl τ H lb0) C m.val).1.map Prod.fst)

theorem Gf_nonneg (lb0 : Fin n → Fin 262142 → State) (c : Fin 262142 → State) :
    0 ≤ Gf C τ H m lb0 c := NHm_nonneg _ _ _

/-- The node-hit term of the stage failure at stage `m`, on the complete staged oracle. -/
def NHterm (labels : Fin (Bc n) → State) : ℚ :=
  NHm (addrY (tapeOf τ) (eval (Kst τ labels H) (PRE C (tapeOf τ) m.val)).2.1
      (eval (Kst τ labels H) (PRE C (tapeOf τ) m.val)).2.2)
    (stagedTau τ labels) ((eval (Kst τ labels H) (PRE C (tapeOf τ) m.val)).1.map Prod.fst)

/-- `NHterm` is round 205's first summand of `sfail_le_events`. -/
theorem NHterm_eq (labels : Fin (Bc n) → State) :
    NHterm C τ H m labels =
      mean (fun s : PartialTree.Samples
          (addrY (tapeOf τ) (eval (Kst τ labels H) (PRE C (tapeOf τ) m.val)).2.1
            (eval (Kst τ labels H) (PRE C (tapeOf τ) m.val)).2.2) (stagedTau τ labels) TT =>
        if NHe (addrY (tapeOf τ) (eval (Kst τ labels H) (PRE C (tapeOf τ) m.val)).2.1
            (eval (Kst τ labels H) (PRE C (tapeOf τ) m.val)).2.2) (stagedTau τ labels)
            (eval (Kst τ labels H) (PRE C (tapeOf τ) m.val)).1 s then (1 : ℚ) else 0) := by
  unfold NHterm NHm
  apply mean_congr
  intro s
  exact if_congr Iff.rfl rfl rfl

theorem nh_pointwise (hg : GoodTape n (tapeOf τ)) (inj : Function.Injective (tauEquiv n τ).2)
    (lb : Fin n → Fin 262142 → State) :
    NHterm C τ H m (labsOf lb) ≤
      (if TouchLab C τ H m lb then (1 : ℚ) else 0) +
        Gf C τ H m (Function.update lb m Zb) (lb m) := by
  by_cases nt : TouchLab C τ H m lb
  · rw [if_pos nt]
    have h1 : NHterm C τ H m (labsOf lb) ≤ 1 := NHm_le_one _ _ _
    have h2 := Gf_nonneg C τ H m (Function.update lb m Zb) (lb m)
    linarith
  · rw [if_neg nt, zero_add]
    have hr := chain_ref C τ H m hg inj lb Zb nt
    have e1 : eval (Kst τ (labsOf lb) H) (PRE C (tapeOf τ) m.val) =
        eval (Kl τ H (Function.update lb m Zb)) (PRE C (tapeOf τ) m.val) := hr.symm
    have hl : (eval (Kl τ H (Function.update lb m Zb)) (PRE C (tapeOf τ) m.val)).1 =
        (viewN (tapeOf τ) (Kl τ H (Function.update lb m Zb)) C m.val).1 ++
          (stepP (tapeOf τ) (Kl τ H (Function.update lb m Zb)) m.val).1 :=
      chain_prefix_log (tapeOf τ) (Kl τ H (Function.update lb m Zb)) C m.val m.isLt
    have hupd : Function.update (Function.update lb m Zb) m (lb m) = lb := by
      rw [Function.update_idem, Function.update_eq_self]
    unfold NHterm Gf aOf
    rw [e1, hl, hupd, List.map_append]
    apply le_of_eq
    rw [NHm_append]
    intro y hy
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
    exact stepP_len _ _ _ e he

theorem aOf_leaf (hg : GoodTape n (tapeOf τ)) (inj : Function.Injective (tauEquiv n τ).2)
    (lb0 : Fin n → Fin 262142 → State) (p : Fin KK) :
    aOf C τ H m lb0 p.val = LA ((τ m).2 p) :=
  addr_ready C τ hg inj (labsOf lb0) H m p

theorem inner_bound (hg : GoodTape n (tapeOf τ)) (inj : Function.Injective (tauEquiv n τ).2)
    (Q : Nat)
    (budget : ∀ (H' : Bytes → State) (t : Nat → State), (viewN t H' C m.val).1.length ≤ Q)
    (lb0 : Fin n → Fin 262142 → State) :
    mean (fun c : Fin 262142 → State => Gf C τ H m lb0 c) ≤ (Q : ℚ) * 262143 / (2 : ℚ)^256 := by
  have hinst : ∀ c : Fin 262142 → State, ∀ p ∈ TT.leaves, ∀ x : State,
      ((stagedTau τ (labsOf (Function.update lb0 m c))) (aOf C τ H m lb0 p)).getD x = lvB c p x := by
    intro c p hp x
    have hlt : p < 262144 := AspisRR.Round186.perfect18_leaves p hp
    have ha := aOf_leaf C τ H m hg inj lb0 ⟨p, hlt⟩
    simp only at ha
    rw [ha]
    by_cases h2 : 2 ≤ p
    · rw [lookup_hidden τ inj _ m ⟨p, hlt⟩ h2, labsOf_hidden]
      simp only [Option.getD_some, Function.update_self]
      unfold lvB
      rw [dif_pos ⟨h2, hlt⟩]
    · rw [lookup_none τ inj _ m ⟨p, hlt⟩ (by show p < 2; omega)]
      simp only [Option.getD_none]
      unfold lvB
      rw [dif_neg (fun h => h2 h.1)]
  have := nodeHit_partial (L := Fin 262142 → State) lvB lvB_uni (aOf C τ H m lb0)
    (fun c => stagedTau τ (labsOf (Function.update lb0 m c))) TT hinst
    AspisRR.Round186.perfect18_internal
    ((viewN (tapeOf τ) (Kl τ H lb0) C m.val).1.map Prod.fst) Q (by
      rw [List.length_map]; exact budget _ _)
  exact this

theorem lb_bound (hg : GoodTape n (tapeOf τ)) (inj : Function.Injective (tauEquiv n τ).2)
    (Q : Nat)
    (budget : ∀ (H' : Bytes → State) (t : Nat → State), (viewN t H' C m.val).1.length ≤ Q) :
    mean (fun lb : Fin n → Fin 262142 → State =>
      Gf C τ H m (Function.update lb m Zb) (lb m)) ≤ (Q : ℚ) * 262143 / (2 : ℚ)^256 := by
  rw [mean_split_coord m (fun lb : Fin n → Fin 262142 → State => Function.update lb m Zb)
    (fun t s => by rw [Function.update_idem]) (fun lb0 c => Gf C τ H m lb0 c)]
  calc _ ≤ mean (fun _ : Fin n → Fin 262142 → State => (Q : ℚ) * 262143 / (2 : ℚ)^256) :=
        FS.mean_mono (fun lb => inner_bound C τ H m hg inj Q budget _)
    _ = _ := mean_const _

theorem mean_nonneg_ind {X : Type} [Fintype X] [Nonempty X] (P : X → Prop) :
    0 ≤ mean (fun x => if P x then (1 : ℚ) else 0) := by
  have h : mean (fun _ : X => (0 : ℚ)) ≤ mean (fun x => if P x then (1 : ℚ) else 0) :=
    FS.mean_mono (fun s => by split <;> norm_num)
  rwa [mean_const] at h

/-- The tape-and-salt average of the label average of the node-hit term of stage `m`. -/
theorem nhe_mass (D : LiteralByteProtocol.Decoder) (Q : Nat)
    (budget : ∀ (H' : Bytes → State) (t : Nat → State), (viewN t H' C m.val).1.length ≤ Q) :
    mean (fun τ : Fin n → Coord =>
      if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 then
        mean (fun labels : Fin (Bc n) → State => NHterm C τ H m labels) else 0) ≤
      ((Q : ℚ) + (Q : ℚ) * 262142) / (2 : ℚ)^256 + (Q : ℚ) * 262143 / (2 : ℚ)^256 := by
  have pt : ∀ τ : Fin n → Coord,
      (if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 then
        mean (fun labels : Fin (Bc n) → State => NHterm C τ H m labels) else 0) ≤
      mean (fun lb : Fin n → Fin 262142 → State =>
        if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 ∧
          TouchLab C τ H m lb then (1 : ℚ) else 0) + (Q : ℚ) * 262143 / (2 : ℚ)^256 := by
    intro τ
    by_cases gi : GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2
    · rw [if_pos gi]
      rw [← mean_equiv (labEquiv n) (fun labels : Fin (Bc n) → State => NHterm C τ H m labels)]
      have s1 : mean (fun lb : Fin n → Fin 262142 → State => NHterm C τ H m (labEquiv n lb)) ≤
          mean (fun lb : Fin n → Fin 262142 → State =>
            (if TouchLab C τ H m lb then (1 : ℚ) else 0) +
              Gf C τ H m (Function.update lb m Zb) (lb m)) :=
        FS.mean_mono (fun lb => nh_pointwise C τ H m gi.1 gi.2 lb)
      refine le_trans s1 ?_
      rw [mean_add']
      have s2 : mean (fun lb : Fin n → Fin 262142 → State =>
          if TouchLab C τ H m lb then (1 : ℚ) else 0) =
          mean (fun lb : Fin n → Fin 262142 → State =>
            if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 ∧
              TouchLab C τ H m lb then (1 : ℚ) else 0) := by
        apply mean_congr
        intro lb
        exact if_congr ⟨fun h => ⟨gi.1, gi.2, h⟩, fun h => h.2.2⟩ rfl rfl
      rw [s2]
      exact add_le_add le_rfl (lb_bound C τ H m gi.1 gi.2 Q budget)
    · rw [if_neg gi]
      have h1 : 0 ≤ mean (fun lb : Fin n → Fin 262142 → State =>
          if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 ∧
            TouchLab C τ H m lb then (1 : ℚ) else 0) := by
        have h : mean (fun _ : Fin n → Fin 262142 → State => (0 : ℚ)) ≤ mean (fun lb =>
            if GoodTape n (tapeOf τ) ∧ Function.Injective (tauEquiv n τ).2 ∧
              TouchLab C τ H m lb then (1 : ℚ) else 0) :=
          FS.mean_mono (fun s => by split <;> norm_num)
        rwa [mean_const] at h
      have h2 : (0 : ℚ) ≤ (Q : ℚ) * 262143 / (2 : ℚ)^256 := by positivity
      linarith
  refine le_trans (FS.mean_mono pt) ?_
  rw [mean_add', mean_const]
  exact add_le_add (touch_mass C D H m Q budget) le_rfl

#print axioms nodeInputsP_len
#print axioms stepP_len
#print axioms NHm_append
#print axioms lookup_hidden
#print axioms lookup_none
#print axioms lvB_uni
#print axioms NHterm_eq
#print axioms nh_pointwise
#print axioms inner_bound
#print axioms lb_bound
#print axioms nhe_mass
end Node
end AspisRR.Round206
end
