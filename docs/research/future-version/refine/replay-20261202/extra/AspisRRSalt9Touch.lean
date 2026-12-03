import AspisRRSalt9Stage

/-! RR-SALT round 9, item 2 (third link): the reference view and `touch_to_ref` over a shape.

For a shape `S : CampaignShape3 n` with `ShapeOK S` and a call `m`:

* `Rrest S m t vf lf H`: the reference oracle. It answers the salt `vf` at the derivation
  addresses and the label `lf` at the leaf addresses of every call OTHER than `m`, and the
  background oracle `H` everywhere else. It is a function of the coordinates outside call `m`
  only (`Rrest_congr`). This is round 199's `Rref`, with the replacement coordinate
  `tauStar` of round 199 (a Hilbert choice) not needed: the oracle is defined from the other
  calls' coordinates directly.
* `Wref S C H m t vf lf`: the reference view, the view before call `m` under `Rrest`. It does not
  depend on the seed or the salts of call `m` (`Wref_congr`): the view before call `m` depends on
  the tape only through the slots of calls `j < m` (`shape_view_congr`), and the oracle `Rrest`
  does not depend on call `m`.
* `Kst3_ref`: off the derivation and leaf addresses of call `m`, the staged oracle `Kst3` is
  `Rrest`.
* `touch_to_ref`: on an injective tape and injective salts, `TouchLab3` on the staged oracle
  (the view before call `m` contains a leaf address of call `m`) implies that the reference view
  contains a derivation or leaf address of call `m`. The proof is the first-deviation argument of
  round 199: if the reference view contained neither, `viewS_ref` would make the two views equal.

Nothing restricts what the adversary submits or queries. -/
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

/-! ### `pick`: the value at some index satisfying a predicate -/

/-- The value of `v` at some index satisfying `P`, and the default `d` if there is none. -/
def pick {ι : Type} (P : ι → Prop) (v : ι → State) (d : State) : State :=
  if h : ∃ c, P c then v (Classical.choose h) else d

theorem pick_some {ι : Type} {P : ι → Prop} {v : ι → State} {d : State} (c0 : ι) (h0 : P c0)
    (uniq : ∀ c, P c → v c = v c0) : pick P v d = v c0 := by
  unfold pick
  rw [dif_pos ⟨c0, h0⟩]
  exact uniq _ (Classical.choose_spec (⟨c0, h0⟩ : ∃ c, P c))

theorem pick_none {ι : Type} {P : ι → Prop} {v : ι → State} {d : State} (h : ¬ ∃ c, P c) :
    pick P v d = d := by
  unfold pick
  rw [dif_neg h]

theorem pick_congr {ι : Type} {P P' : ι → Prop} {v v' : ι → State} {d : State}
    (hP : ∀ c, P c ↔ P' c) (hv : ∀ c, P c → v c = v' c) : pick P v d = pick P' v' d := by
  have e : P = P' := funext fun c => propext (hP c)
  subst e
  unfold pick
  by_cases h : ∃ c, P c
  · rw [dif_pos h, dif_pos h]
    exact hv _ (Classical.choose_spec h)
  · rw [dif_neg h, dif_neg h]

section Ref
variable {n : Nat} (S : CampaignShape3 n)

/-- The reference oracle of call `m`: the answers of every other call's coordinates over the
background oracle. -/
def Rrest (m : Fin n) (t : S.Tape) (vf lf : Fin (NF S) → State) (H : Bytes → State) :
    Bytes → State := fun x =>
  pick (fun c : Ix S => c.1 ≠ m ∧ x = DA S t c) (valsOf S vf)
    (pick (fun c : Ix S => c.1 ≠ m ∧ x = HA S t (valsOf S vf) c) (fun c => lf (ixE S c)) (H x))

/-- The reference view before call `m`. -/
def Wref (C : CampN n) (H : Bytes → State) (m : Fin n) (t : S.Tape)
    (vf lf : Fin (NF S) → State) : List (Bytes × State) × List VisitTrace.Origin :=
  viewS (S.smp t) (S.cd t) (Rrest S m t vf lf H) C m.val

theorem DA_congr (hs : ShapeOK S) (m : Fin n) (t t' : S.Tape)
    (h1 : ∀ a : Fin n, a ≠ m → S.slot t a.val = S.slot t' a.val) (c : Ix S) (hc : c.1 ≠ m) :
    DA S t c = DA S t' c :=
  hs.deriveF_local t t' c.1.val (h1 c.1 hc) _ _ _

theorem HA_congr (hs : ShapeOK S) (m : Fin n) (t t' : S.Tape) (vals vals' : Ix S → State)
    (h1 : ∀ a : Fin n, a ≠ m → S.slot t a.val = S.slot t' a.val)
    (h2 : ∀ c : Ix S, c.1 ≠ m → vals c = vals' c) (c : Ix S) (hc : c.1 ≠ m) :
    HA S t vals c = HA S t' vals' c := by
  unfold HA
  have e1 : S.pay t (fun _ => 0) c.1.val c.2.2.1.val = S.pay t' (fun _ => 0) c.1.val c.2.2.1.val := by
    funext u
    exact hs.pay_local t t' c.1.val (h1 c.1 hc) _ _ _
  have e2 : saltV S vals c.1 c.2.1 c.2.2.1 = saltV S vals' c.1 c.2.1 c.2.2.1 := by
    funext u
    unfold saltV
    by_cases hu : u < 262144
    · simp only [hu, dite_true]
      exact h2 _ hc
    · simp only [hu, dite_false]
  rw [e1, e2]

/-- The reference oracle depends only on the coordinates of the calls other than `m`. -/
theorem Rrest_congr (hs : ShapeOK S) (m : Fin n) (t t' : S.Tape) (vf vf' lf lf' : Fin (NF S) → State)
    (H : Bytes → State)
    (h1 : ∀ a : Fin n, a ≠ m → S.slot t a.val = S.slot t' a.val)
    (h2 : ∀ c : Ix S, c.1 ≠ m → valsOf S vf c = valsOf S vf' c)
    (h3 : ∀ c : Ix S, c.1 ≠ m → lf (ixE S c) = lf' (ixE S c)) :
    Rrest S m t vf lf H = Rrest S m t' vf' lf' H := by
  funext x
  unfold Rrest
  have inner : pick (fun c : Ix S => c.1 ≠ m ∧ x = HA S t (valsOf S vf) c)
      (fun c => lf (ixE S c)) (H x) =
      pick (fun c : Ix S => c.1 ≠ m ∧ x = HA S t' (valsOf S vf') c)
      (fun c => lf' (ixE S c)) (H x) := by
    apply pick_congr
    · intro c
      constructor
      · rintro ⟨hc, e⟩
        exact ⟨hc, by rw [e]; exact HA_congr S hs m t t' _ _ h1 h2 c hc⟩
      · rintro ⟨hc, e⟩
        exact ⟨hc, by rw [e]; exact (HA_congr S hs m t t' _ _ h1 h2 c hc).symm⟩
    · intro c hc
      exact h3 c hc.1
  rw [inner]
  apply pick_congr
  · intro c
    constructor
    · rintro ⟨hc, e⟩
      exact ⟨hc, by rw [e]; exact DA_congr S hs m t t' h1 c hc⟩
    · rintro ⟨hc, e⟩
      exact ⟨hc, by rw [e]; exact (DA_congr S hs m t t' h1 c hc).symm⟩
  · intro c hc
    exact h2 c hc.1

/-- The reference view does not depend on the seed or the salts of call `m`. -/
theorem Wref_congr (hs : ShapeOK S) (C : CampN n) (H : Bytes → State) (m : Fin n)
    (t t' : S.Tape) (vf vf' lf lf' : Fin (NF S) → State)
    (h1 : ∀ a : Fin n, a ≠ m → S.slot t a.val = S.slot t' a.val)
    (h2 : ∀ c : Ix S, c.1 ≠ m → valsOf S vf c = valsOf S vf' c)
    (h3 : ∀ c : Ix S, c.1 ≠ m → lf (ixE S c) = lf' (ixE S c)) :
    Wref S C H m t vf lf = Wref S C H m t' vf' lf' := by
  unfold Wref
  rw [Rrest_congr S hs m t t' vf vf' lf lf' H h1 h2 h3]
  apply shape_view_congr S.toCampaignShape t t' C _ m.val
  intro j hj
  have hjn : j < n := lt_trans hj m.isLt
  have := h1 ⟨j, hjn⟩ (fun e => by
    have := congrArg Fin.val e
    simp only at this
    omega)
  exact this

/-- Off the derivation and leaf addresses of call `m`, the staged oracle is the reference
oracle. -/
theorem Kst3_ref (m : Fin n) (t : S.Tape) (hg : Function.Injective (S.tapeEquiv t))
    (vf lf : Fin (NF S) → State) (hv : Function.Injective vf) (H : Bytes → State) (x : Bytes)
    (nD : ¬ ∃ c : Ix S, c.1 = m ∧ x = DA S t c)
    (nH : ¬ ∃ c : Ix S, c.1 = m ∧ x = HA S t (valsOf S vf) c) :
    Kst3 S t vf lf H x = Rrest S m t vf lf H x := by
  by_cases hd : ∃ c : Ix S, x = DA S t c
  · obtain ⟨c, hc⟩ := hd
    have hcm : c.1 ≠ m := fun h => nD ⟨c, h, hc⟩
    subst hc
    rw [Kst3_DA S t hg vf lf hv H c]
    unfold Rrest
    rw [pick_some (P := fun c' : Ix S => c'.1 ≠ m ∧ DA S t c = DA S t c') c ⟨hcm, rfl⟩]
    intro c' hc'
    rw [DA_inj S t hg hc'.2.symm]
  · by_cases hh : ∃ c : Ix S, x = HA S t (valsOf S vf) c
    · obtain ⟨c, hc⟩ := hh
      have hcm : c.1 ≠ m := fun h => nH ⟨c, h, hc⟩
      subst hc
      rw [Kst3_HA S t hg vf lf hv H c]
      unfold Rrest
      rw [pick_none (P := fun c' : Ix S => c'.1 ≠ m ∧ HA S t (valsOf S vf) c = DA S t c')]
      · rw [pick_some (P := fun c' : Ix S => c'.1 ≠ m ∧ HA S t (valsOf S vf) c =
          HA S t (valsOf S vf) c') c ⟨hcm, rfl⟩]
        intro c' hc'
        rw [HA_inj S t _ (valsOf_inj S vf hv) hc'.2.symm]
      · rintro ⟨c', _, e⟩
        exact DA_ne_HA S t _ c' c e.symm
    · have nd : ∀ c : Ix S, DA S t c ≠ x := fun c e => hd ⟨c, e.symm⟩
      have nh : ∀ c : Ix S, HA S t (valsOf S vf) c ≠ x := fun c e => hh ⟨c, e.symm⟩
      rw [Kst3_off S t vf lf H x nd nh]
      unfold Rrest
      rw [pick_none, pick_none]
      · rintro ⟨c, _, e⟩
        exact hh ⟨c, e⟩
      · rintro ⟨c, _, e⟩
        exact hd ⟨c, e⟩

/-- On an injective tape and injective salts, `TouchLab3` on the staged oracle (the view before
call `m` contains a leaf address of call `m`) forces the reference view to contain a derivation
or leaf address of call `m`. -/
theorem touch_to_ref (hs : ShapeOK S) (C : CampN n) (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (m : Fin n) (t : S.Tape) (hg : Function.Injective (S.tapeEquiv t))
    (vf lf : Fin (NF S) → State) (hv : Function.Injective vf)
    (touch : TouchLab3 S t (Kst3 S t vf lf H) m.val
      (viewS (S.smp t) (S.cd t) (Kst3 S t vf lf H) C m.val).1) :
    ∃ e ∈ (Wref S C H m t vf lf).1,
      (∃ c : Ix S, c.1 = m ∧ e.1 = DA S t c) ∨
      (∃ c : Ix S, c.1 = m ∧ e.1 = HA S t (valsOf S vf) c) := by
  by_contra hn
  push_neg at hn
  have ag : ∀ e ∈ (viewS (S.smp t) (S.cd t) (Rrest S m t vf lf H) C m.val).1,
      Kst3 S t vf lf H e.1 = Rrest S m t vf lf H e.1 := by
    intro e he
    obtain ⟨n1, n2⟩ := hn e he
    exact Kst3_ref S m t hg vf lf hv H e.1 (fun ⟨c, h1, h2⟩ => n1 c h1 h2)
      (fun ⟨c, h1, h2⟩ => n2 c h1 h2)
  have veq := viewS_ref S.toCampaignShape t C D (Rrest S m t vf lf H) (Kst3 S t vf lf H) m.val ag
  obtain ⟨e, he, k, f, p, hk, hf, hp, ex⟩ := touch
  rw [veq] at he
  rw [hidAddr_staged S hs t hg vf lf hv H m.val k f p m.isLt hk hf hp] at ex
  exact (hn e he).2 (m, ⟨k, hk⟩, ⟨f, hf⟩, ⟨p, hp⟩) rfl ex

end Ref

#print axioms pick_congr
#print axioms Rrest_congr
#print axioms Wref_congr
#print axioms Kst3_ref
#print axioms touch_to_ref
end AspisRR.RoundSalt9
end
