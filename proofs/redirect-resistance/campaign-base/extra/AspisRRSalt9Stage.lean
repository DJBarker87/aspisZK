import AspisRRSalt9View
import AspisRR166AdaptiveLaw
import AspisRR198Stage

/-! RR-SALT round 9, item 2 (second link): the staged oracle `Kst3` over a shape.

For a shape `S : CampaignShape3 n` whose payload table is a function of the call's seed only
(`ShapeOK`, below), round 198's two-stage pre-sampling is restated over the index
`Ix S = Fin n x Fin nAtt x Fin nFam x Fin 262144` (call, attempt, family, leaf):

* `DA S t c`: the derivation address of coordinate `c` on the tape `t` (`S.deriveF`).
* `HA S t vals c`: the leaf address `0x10 || tag || payload || salt` of coordinate `c`, when the
  salt of every coordinate is the vector `vals` (`famAddr`).
* `stagedT3`, `Kst3`: the table that answers `vals c` at `DA S t c`, then `labels c` at
  `HA S t vals c`, and the background oracle `H` everywhere else (`complete`). The salts and the
  labels are flat vectors indexed by `Fin (NF S)` through `ixE`.
* `Kst3_DA`, `Kst3_HA`, `Kst3_off`: the answers at the two kinds of address and off them, for an
  injective tape and injective salts (`DA_inj`, `HA_inj`: the first from the shape's
  `deriveF_inj`, the second from `famAddr_suffix`); `DA_ne_HA`: the two kinds are disjoint.
* `hidAddr_staged`: on the staged oracle the shape's leaf address `S.hidAddr` is `HA`.
* `shape_stage_law`: the pre-sampling law. For a tape with injective seeds, the mass of any event
  of the shape's experiment is the mean over the salts of: the mean over the labels of the lazy
  mean on the staged table, if the salts are injective, else the lazy mean on the derivation
  table (the non-injective branch is the salt coincidence of round 199, charged to round 170's
  Collision term, not treated here). It is round 166's `adaptive_event_log_law` at the two
  address maps `DAf` and `HAf`.

`ShapeOK S` lists three facts about the shape's address and payload tables: `deriveF` reads the
tape only through the call's slot, the payload does not depend on the oracle, and it reads the tape
only through the call's slot. They are facts about the honest prover's tables (not about what the
adversary submits or queries); `shapeN3_ok` proves them for `genN`'s shape and `shapeR3_ok` for
`genR2`'s shape and every payload table `W` with the same two properties (`WOK`). For payload
tables that depend on the oracle (the challenge-dependent words of the real prover's second and
folded commitments) `ShapeOK` does not hold: the leaf address of such a table depends on answers
of the oracle, and the two-stage law above does not apply; that case belongs to the lazy chain
(round 201's `chain_law`), not to this module. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt9
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt4 AspisRR.RoundSalt6
open AspisRR.RoundSalt7 AspisRR.RoundSalt8
attribute [local instance] Classical.propDecidable

/-- Facts about the address and payload tables of a shape, used by the staged oracle. -/
structure ShapeOK {n : Nat} (S : CampaignShape3 n) : Prop where
  deriveF_local : ∀ t t' a, S.slot t a = S.slot t' a →
    ∀ k f p, S.deriveF t a k f p = S.deriveF t' a k f p
  pay_static : ∀ t H H' m f u, S.pay t H m f u = S.pay t H' m f u
  pay_local : ∀ t t' m, S.slot t m = S.slot t' m → ∀ H f u, S.pay t H m f u = S.pay t' H m f u

/-- The index of a salt: call, attempt, family, leaf. -/
abbrev Ix {n : Nat} (S : CampaignShape3 n) : Type := Fin n × Fin S.nAtt × Fin S.nFam × Fin 262144

section Stage
variable {n : Nat} (S : CampaignShape3 n)

def NF : Nat := n * S.nAtt * S.nFam * 262144

theorem card_Ix : Fintype.card (Ix S) = NF S := by
  simp only [Fintype.card_prod, Fintype.card_fin, NF]
  ring

/-- The flat index of a coordinate. -/
def ixE : Ix S ≃ Fin (NF S) := Fintype.equivFinOfCardEq (card_Ix S)

/-- The derivation address of coordinate `c`. -/
def DA (t : S.Tape) (c : Ix S) : Bytes :=
  S.deriveF t c.1.val c.2.1.val c.2.2.1.val c.2.2.2.val

/-- The salt vector of attempt `k` and family `f` of call `a` read off the salts `vals`. -/
def saltV (vals : Ix S → State) (a : Fin n) (k : Fin S.nAtt) (f : Fin S.nFam) : Nat → State :=
  fun u => if h : u < 262144 then vals (a, k, f, ⟨u, h⟩) else 0

/-- The leaf address of coordinate `c` when the salts are `vals` (payload independent of the
oracle). -/
def HA (t : S.Tape) (vals : Ix S → State) (c : Ix S) : Bytes :=
  famAddr c.2.2.1.val (S.pay t (fun _ => 0) c.1.val c.2.2.1.val)
    (saltV S vals c.1 c.2.1 c.2.2.1) c.2.2.2.val

/-- The salts of a flat vector. -/
def valsOf (vf : Fin (NF S) → State) : Ix S → State := fun c => vf (ixE S c)

def DAf (t : S.Tape) : Fin (NF S) → Bytes := fun j => DA S t ((ixE S).symm j)

def HAf (t : S.Tape) (vals : Ix S → State) : Fin (NF S) → Bytes :=
  fun j => HA S t vals ((ixE S).symm j)

/-- The staged table: derivation answers, then leaf labels. -/
def stagedT3 (t : S.Tape) (vf lf : Fin (NF S) → State) : Table Bytes State :=
  Round102.install (HAf S t (valsOf S vf)) lf (Round102.install (DAf S t) vf emptyTable)

/-- The staged oracle over the background oracle `H`. -/
def Kst3 (t : S.Tape) (vf lf : Fin (NF S) → State) (H : Bytes → State) : Bytes → State :=
  complete (stagedT3 S t vf lf) H

theorem saltV_at (vals : Ix S → State) (a : Fin n) (k : Fin S.nAtt) (f : Fin S.nFam)
    (p : Fin 262144) : saltV S vals a k f p.val = vals (a, k, f, p) := by
  simp only [saltV, p.isLt, dite_true]

theorem HA_suffix (t : S.Tape) (vals : Ix S → State) (c : Ix S) :
    AspisRR.Round123.seedSuffix (HA S t vals c) = bytes (vals c) := by
  unfold HA
  rw [famAddr_suffix, saltV_at]

theorem DA_head (t : S.Tape) (c : Ix S) : ∃ r, DA S t c = 97 :: r := S.deriveF_head _ _ _ _ _

theorem HA_head (t : S.Tape) (vals : Ix S → State) (c : Ix S) :
    (HA S t vals c).head? = some 16 := famAddr_head _ _ _ _

theorem DA_ne_HA (t : S.Tape) (vals : Ix S → State) (c c' : Ix S) :
    DA S t c ≠ HA S t vals c' := by
  intro e
  obtain ⟨r, hr⟩ := DA_head S t c
  have h := congrArg List.head? e
  rw [hr, HA_head] at h
  simp at h

theorem seedFun_tape (t : S.Tape) (a k : Nat) (ha : a < n) (hk : k < S.nAtt) :
    seedFun S.tapeEquiv S.carDefault t (S.seedCoord a k) =
      S.tapeEquiv t ⟨S.seedCoord a k, S.seedCoord_lt a k ha hk⟩ := by
  simp only [seedFun, S.seedCoord_lt a k ha hk, dite_true]

/-- Derivation addresses are injective on a tape whose seed vector is injective. -/
theorem DA_inj (t : S.Tape) (hg : Function.Injective (S.tapeEquiv t)) :
    Function.Injective (DA S t) := by
  intro c c' e
  obtain ⟨m, k, f, p⟩ := c
  obtain ⟨m', k', f', p'⟩ := c'
  obtain ⟨h1, h2, h3⟩ := S.deriveF_inj t m.val k.val f.val p.val m'.val k'.val f'.val p'.val
    m.isLt m'.isLt k.isLt k'.isLt f.isLt f'.isLt p.isLt p'.isLt e
  rw [seedFun_tape S t _ _ m.isLt k.isLt, seedFun_tape S t _ _ m'.isLt k'.isLt] at h3
  have h4 := hg (S.seedVal_inj h3)
  have h5 : S.seedCoord m.val k.val = S.seedCoord m'.val k'.val := congrArg Fin.val h4
  obtain ⟨h6, h7⟩ := S.seedCoord_inj m.val m'.val k.val k'.val m.isLt m'.isLt k.isLt k'.isLt h5
  have hm : m = m' := Fin.ext h6
  have hk : k = k' := Fin.ext h7
  have hf : f = f' := Fin.ext h1
  have hp : p = p' := Fin.ext h2
  rw [hm, hk, hf, hp]

/-- Leaf addresses are injective when the salts are. -/
theorem HA_inj (t : S.Tape) (vals : Ix S → State) (hv : Function.Injective vals) :
    Function.Injective (HA S t vals) := by
  intro c c' e
  have h := congrArg AspisRR.Round123.seedSuffix e
  rw [HA_suffix, HA_suffix] at h
  exact hv (ReadScope.bytes_injective h)

theorem valsOf_inj (vf : Fin (NF S) → State) (hv : Function.Injective vf) :
    Function.Injective (valsOf S vf) := fun _ _ e => (ixE S).injective (hv e)

theorem DAf_inj (t : S.Tape) (hg : Function.Injective (S.tapeEquiv t)) :
    Function.Injective (DAf S t) := fun _ _ e =>
  (ixE S).symm.injective (DA_inj S t hg e)

theorem HAf_inj (t : S.Tape) (vals : Ix S → State) (hv : Function.Injective vals) :
    Function.Injective (HAf S t vals) := fun _ _ e =>
  (ixE S).symm.injective (HA_inj S t vals hv e)

theorem staged_ans (t : S.Tape) (hg : Function.Injective (S.tapeEquiv t))
    (vf lf : Fin (NF S) → State) (hv : Function.Injective vf) (H : Bytes → State) :
    (∀ c, Kst3 S t vf lf H (DA S t c) = vf (ixE S c)) ∧
    (∀ c, Kst3 S t vf lf H (HA S t (valsOf S vf) c) = lf (ixE S c)) := by
  have h := Round166.staged_answers (NF S) (NF S) (DAf S t) (HAf S t (valsOf S vf))
    (DAf_inj S t hg) (HAf_inj S t _ (valsOf_inj S vf hv))
    (fun i j => DA_ne_HA S t _ _ _) vf lf emptyTable H
  constructor
  · intro c
    have := h.1 (ixE S c)
    simpa only [DAf, Kst3, stagedT3, Equiv.symm_apply_apply] using this
  · intro c
    have := h.2 (ixE S c)
    simpa only [HAf, Kst3, stagedT3, Equiv.symm_apply_apply] using this

theorem Kst3_DA (t : S.Tape) (hg : Function.Injective (S.tapeEquiv t))
    (vf lf : Fin (NF S) → State) (hv : Function.Injective vf) (H : Bytes → State) (c : Ix S) :
    Kst3 S t vf lf H (DA S t c) = valsOf S vf c := (staged_ans S t hg vf lf hv H).1 c

theorem Kst3_HA (t : S.Tape) (hg : Function.Injective (S.tapeEquiv t))
    (vf lf : Fin (NF S) → State) (hv : Function.Injective vf) (H : Bytes → State) (c : Ix S) :
    Kst3 S t vf lf H (HA S t (valsOf S vf) c) = lf (ixE S c) :=
  (staged_ans S t hg vf lf hv H).2 c

/-- Off the two kinds of address the staged oracle is the background oracle. -/
theorem Kst3_off (t : S.Tape) (vf lf : Fin (NF S) → State) (H : Bytes → State) (x : Bytes)
    (nd : ∀ c, DA S t c ≠ x) (nh : ∀ c, HA S t (valsOf S vf) c ≠ x) :
    Kst3 S t vf lf H x = H x := by
  unfold Kst3 stagedT3
  have h1 : ∀ j, HAf S t (valsOf S vf) j ≠ x := fun j => nh _
  have h2 : ∀ j, DAf S t j ≠ x := fun j => nd _
  have tt : Round102.install (HAf S t (valsOf S vf)) lf
      (Round102.install (DAf S t) vf emptyTable) x = none :=
    ((Round102.install_outside _ _ _ x h1).trans (Round102.install_outside _ _ _ x h2)).trans rfl
  exact complete_missing _ H x tt

/-! ### The shape's leaf address on the staged oracle -/

theorem hidAddr_staged (hs : ShapeOK S) (t : S.Tape)
    (hg : Function.Injective (S.tapeEquiv t)) (vf lf : Fin (NF S) → State)
    (hv : Function.Injective vf) (H : Bytes → State) (m k f p : Nat) (hm : m < n)
    (hk : k < S.nAtt) (hf : f < S.nFam) (hp : p < 262144) :
    S.hidAddr t (Kst3 S t vf lf H) m k f p =
      HA S t (valsOf S vf) (⟨m, hm⟩, ⟨k, hk⟩, ⟨f, hf⟩, ⟨p, hp⟩) := by
  unfold CampaignShape3.hidAddr HA
  have e1 : S.pay t (Kst3 S t vf lf H) m f = S.pay t (fun _ => 0) m f := by
    funext u
    exact hs.pay_static _ _ _ _ _ _
  have e2 : S.salt t (Kst3 S t vf lf H) m k f =
      saltV S (valsOf S vf) ⟨m, hm⟩ ⟨k, hk⟩ ⟨f, hf⟩ := by
    funext u
    unfold CampaignShape3.salt saltV
    by_cases hu : u < 262144
    · simp only [hu, ite_true, dite_true]
      exact Kst3_DA S t hg vf lf hv H (⟨m, hm⟩, ⟨k, hk⟩, ⟨f, hf⟩, ⟨u, hu⟩)
    · simp only [hu, ite_false, dite_false]
  rw [e1, e2]

/-! ### The pre-sampling law over a shape -/

/-- Round 166's adaptive pre-sampling at the address maps of the shape: for a tape with
injective seeds, the mass of any event of the experiment is the mean over the salts of the mean
over the labels of the lazy mean on the staged table (salts injective), or of the lazy mean on
the derivation table alone (salts not injective). -/
theorem shape_stage_law (t : S.Tape) (hg : Function.Injective (S.tapeEquiv t))
    (C : CampN n) (D : LiteralByteProtocol.Decoder) (E : Round56.Observation → Prop) :
    Round154.mass (S.gen t C D) E =
      mean (fun vf : Fin (NF S) → State =>
        if Function.Injective vf then
          mean (fun lf : Fin (NF S) → State =>
            lazyMean (Round104.materialize (S.gen t C D)) (stagedT3 S t vf lf)
              (fun r => if E r.2 then (1 : ℚ) else 0))
        else lazyMean (Round104.materialize (S.gen t C D))
          (Round102.install (DAf S t) vf emptyTable)
          (fun r => if E r.2 then (1 : ℚ) else 0)) := by
  have h := Round166.adaptive_event_log_law (S.gen t C D) (NF S) (NF S) (DAf S t)
    (fun vf => HAf S t (valsOf S vf)) (fun vf => Function.Injective vf) (DAf_inj S t hg)
    (fun vf hv => HAf_inj S t _ (valsOf_inj S vf hv))
    (fun vf _ i j => DA_ne_HA S t _ _ _) E
  rw [h]
  apply mean_congr
  intro vf
  by_cases hv : Function.Injective vf
  · simp only [if_pos hv, stagedT3]
  · simp only [if_neg hv]

end Stage

#print axioms DA_inj
#print axioms HA_inj
#print axioms staged_ans
#print axioms Kst3_off
#print axioms hidAddr_staged
#print axioms shape_stage_law
end AspisRR.RoundSalt9
end
