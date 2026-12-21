import b3witness.ChainFixture
import front.Fixture

noncomputable section
namespace B3Chain2Probe
open V2Model V2Model.B3 V2Model.B3Witness V2Model.B3Witness.Chain V2Model.B3Witness.ChainFixture
open V2Model.D1Route V2Model.D1Route.Concrete V2Model.Redirect3 V2Model.FG
open V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3 V2.Cost2 V2.Cost2.Security
open V2.Sound.IOP V2.Sound.RO V2.ZK3
open V2.ZK3.Campaign.Seeded.Online.Wire
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Mathematical negation of `chain_pay1_resets_append_tree`:
`pay1` continues `pay0`'s append tree (`appendIndex = 1`, `next = 2`). -/
theorem pay1_does_not_reset (x : Chain.X) :
    (pay1 x).appendIndex ≠ 0 ∧ (pay1 x).next ≠ 1 ∧
    (pay1 x).appendIndex = (pay0 x).next ∧
    (pay1 x).current = (pay0 x).nextRoot ∧
    (pay1 x).frontier = (pay0 x).after :=
  ⟨Nat.one_ne_zero, by change (2 : ℕ) ≠ 1; decide, rfl, rfl, rfl⟩

/-- Mathematical negation of `chain_book_omits_withdrawal` at `keys`:
`chainBook.ledger (keys, sw)` contains both `entry0` and `entry1`. -/
theorem chainBook_contains_entry1 (sw : Live.Tape 2 2) :
    (chainBook.ledger (V2Model.D1Inst.Chain.keys, sw)).spends =
      [entry0 V2Model.D1Inst.Chain.keys, entry1 V2Model.D1Inst.Chain.keys] ∧
    (chainBook.ledger (V2Model.D1Inst.Chain.keys, sw)).spends ≠
      [entry0 V2Model.D1Inst.Chain.keys] := by
  have hb := chainBook_at_keys sw
  refine ⟨by rw [hb]; rfl, ?_⟩
  rw [hb]
  intro h
  have hl := congrArg List.length h
  exact (by decide : 2 ≠ 1) hl

/-- Mathematical negation of `fixture_disabled_off_keys`:
`front.Fixture.NG` (`h = 2`) enables key vectors distinct from `keys2`. -/
theorem ng_enables_off_key :
    ∃ x : Keys 2, x ≠ keys2 ∧ GoodKey NG (fun _ _ => 1000) x :=
  goodKey_off_keys_enabled

/-- Encode `x 0` verbatim inside `.proof` bytes. -/
def leakReply (x : Chain.X) : PMF Result :=
  PMF.pure (.proof 0 ((List.finRange 10).map fun i => UInt8.ofNat (x 0 i).val))

/-- The `r = 2` branching chain game still rejects `leakReply` against `.exhausted`
at the `D 2 2` bound. -/
theorem chain_leaky_refutes_close_r2 (H : Exchange.Bytes → Digest) :
    let act := Live.jointCampaign Chain.law (fun x =>
      execute (fun _ => leakReply x) H (chainGame.wallet x) (plan chainGame x).client)
    let sim := Live.jointCampaign Chain.law (fun x =>
      execute (fun _ => PMF.pure .exhausted) H (chainGame.wallet x) (plan chainGame x).client)
    ¬ Close act sim (D 2 2) := by
  intro act sim hc
  have hEv := hc (fun z => PMF.pure z.2.2.2.1)
  have hAct : V2.ZK.yes (act.bind fun z => PMF.pure z.2.2.2.1) = 1 := by
    have hsub : ∀ x : Chain.X,
        ((execute (fun _ => leakReply x) H (chainGame.wallet x) (plan chainGame x).client).bind
          fun o => PMF.pure o.2.2.1) true = 1 := by
      intro x
      let bs := (List.finRange 10).map fun i => UInt8.ofNat (x 0 i).val
      have hr := (reply_controls_branch x H 0 bs (.proof 0 bs)).1
      have ha : execute (fun _ => leakReply x) H (chainGame.wallet x) (plan chainGame x).client =
          PMF.pure ([(bs, H bs), (bs, H bs)], [1, 0], (true, .proof 0 bs, .proof 0 bs, H bs, H bs)) := by
        convert hr using 2; funext p; split <;> rfl
      rw [ha, PMF.pure_bind, PMF.pure_apply]; simp
    unfold act Live.jointCampaign V2.ZK.yes
    rw [PMF.bind_bind]
    have hinner : ∀ x : Chain.X,
        (((execute (fun _ => leakReply x) H (chainGame.wallet x) (plan chainGame x).client).map
          fun o => (x, o)).bind fun z => PMF.pure z.2.2.2.1) true = 1 := fun x => by
      rw [PMF.bind_map]; exact hsub x
    rw [PMF.bind_apply]
    simp_rw [hinner, mul_one, PMF.tsum_coe]
    simp
  have hSim : V2.ZK.yes (sim.bind fun z => PMF.pure z.2.2.2.1) = 0 := by
    have hsub : ∀ x : Chain.X,
        ((execute (fun _ => PMF.pure .exhausted) H (chainGame.wallet x) (plan chainGame x).client).bind
          fun o => PMF.pure o.2.2.1) true = 0 := by
      intro x
      let bs := (List.finRange 10).map fun i => UInt8.ofNat (x 0 i).val
      have hr := (reply_controls_branch x H 0 bs .exhausted).2
      have hs : execute (fun _ => PMF.pure .exhausted) H (chainGame.wallet x) (plan chainGame x).client =
          PMF.pure ([([], H []), ([], H [])], [0, 0], (false, .exhausted, .exhausted, H [], H [])) := by
        convert hr using 2; funext p; split <;> rfl
      rw [hs, PMF.pure_bind, PMF.pure_apply]; simp
    unfold sim Live.jointCampaign V2.ZK.yes
    rw [PMF.bind_bind]
    have hinner : ∀ x : Chain.X,
        (((execute (fun _ => PMF.pure .exhausted) H (chainGame.wallet x) (plan chainGame x).client).map
          fun o => (x, o)).bind fun z => PMF.pure z.2.2.2.1) true = 0 := fun x => by
      rw [PMF.bind_map]; exact hsub x
    rw [PMF.bind_apply]
    simp_rw [hinner, mul_zero, tsum_zero]
    simp
  change |V2.ZK.yes (act.bind fun z => PMF.pure z.2.2.2.1) -
    V2.ZK.yes (sim.bind fun z => PMF.pure z.2.2.2.1)| ≤ D 2 2 at hEv
  rw [hAct, hSim, sub_zero, abs_one] at hEv
  have h1 : D 2 2 ≤ D (2^20) (2^96) := B3.monotone (by decide) (by decide)
  have h2 : D (2^20) (2^96) < 1 / (2 : ℝ)^130 := B3.enclosure.2.2
  have h3 : (1 : ℝ) / (2 : ℝ)^130 < 1 := by norm_num
  exact not_lt_of_ge hEv ((h1.trans_lt h2).trans h3)

#print axioms pay1_does_not_reset
#print axioms chainBook_contains_entry1
#print axioms ng_enables_off_key
#print axioms chain_leaky_refutes_close_r2
#print axioms V2Model.B3Witness.Chain.positiveCouple
#print axioms V2Model.B3Witness.Chain.proof_format_checked
#print axioms V2Model.B3Witness.Chain.couple_goodKey_nontrivial
#print axioms V2Model.B3Witness.Chain.concrete_settled_valid
#print axioms V2Model.B3Witness.ChainFixture.fixturePool_requires_replay
#print axioms V2Model.B3Witness.ChainFixture.replaySlots_eq_both
#print axioms V2Model.B3Witness.ChainFixture.replaySlots_markers_nodup
#print axioms V2Model.B3Witness.ChainFixture.fakeProof_not_replayed
#print axioms V2Model.B3Witness.ChainFixture.goodKey_off_key_and_rejected
#print axioms V2Model.B3Witness.ChainFixture.fixture_delta_uniform
#print axioms V2Model.B3Witness.ChainFixture.fixtureCouplePositive
#print axioms V2Model.D1Route.Concrete.satisfiable
end B3Chain2Probe
