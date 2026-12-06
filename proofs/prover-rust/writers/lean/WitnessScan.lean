import NestedScan
import ReturnTools
namespace I1
open Aeneas Aeneas.Std Result ProverAspis Aeneas.Std.WP
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.payment_relation
open aspis_statement.pool_v1.pair_tree_profile
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

structure ScanBounds (input : PoolV1PairForestInputNoteWitnessV1)
    (recipient : Option PoolV1OutputNoteWitnessV1) (change : PoolV1OutputNoteWitnessV1)
    (snapshot : PoolV1PairLiveSnapshotV1) (asset : M31) : Prop where
  nullifier_key : CanonDigest input.pair.nullifier_key
  salt : CanonDigest input.pair.salt
  first_commitment : CanonDigest input.pair.pair_leaf.first_commitment
  second_commitment : CanonDigest input.pair.pair_leaf.second_commitment
  occupied : CanonM input.pair.pair_leaf.second_occupied
  inverse : CanonM input.pair.pair_leaf.second_occupancy_inverse
  change_owner : CanonDigest change.owner_key
  change_salt : CanonDigest change.salt
  root : CanonDigest snapshot.current_root
  asset_bound : CanonM asset
  recipient_bound : ∀ note, recipient = some note → CanonDigest note.owner_key ∧ CanonDigest note.salt
  membership : ∀ d ∈ input.pair.membership.siblings.val, CanonDigest d
  super_root : ∀ d ∈ input.super_root_siblings.val, CanonDigest d
  frontier : ∀ d ∈ snapshot.frontier.val, CanonDigest d

theorem tail_scan (platform : PlatformWord64)
    (input : PoolV1PairForestInputNoteWitnessV1) (snapshot : PoolV1PairLiveSnapshotV1)
    (b : Bool) (b0 b1 b2 : Bool)
    (h0 : forest_witness_canonical_loop0 input.pair.membership b 0#usize = ok b0)
    (h1 : forest_witness_canonical_loop1 input.super_root_siblings b0 0#usize = ok b1)
    (h2 : forest_witness_canonical_loop2 snapshot b1 0#usize = ok b2) (ht : b2 = true) :
    b = true ∧ (∀ d ∈ input.pair.membership.siblings.val, CanonDigest d) ∧
      (∀ d ∈ input.super_root_siblings.val, CanonDigest d) ∧
      (∀ d ∈ snapshot.frontier.val, CanonDigest d) := by
  have s0 := nested0_scan platform input.pair.membership b
  have s1 := nested1_scan platform input.super_root_siblings b0
  have s2 := nested2_scan platform snapshot b1
  rw [h0] at s0
  rw [h1] at s1
  rw [h2] at s2
  have t2 := (spec_ok _ |>.mp s2) ht
  have t1 := (spec_ok _ |>.mp s1) t2.1
  have t0 := (spec_ok _ |>.mp s0) t1.1
  exact ⟨t0.1, t0.2, t1.2, t2.2⟩

theorem witness_return_bounds (platform : PlatformWord64)
    (input : PoolV1PairForestInputNoteWitnessV1)
    (recipient : Option PoolV1OutputNoteWitnessV1) (change : PoolV1OutputNoteWitnessV1)
    (snapshot : PoolV1PairLiveSnapshotV1) (asset : M31)
    (h : forest_witness_canonical input recipient change snapshot asset = ok (.Ok ())) :
    ScanBounds input recipient change snapshot asset := by
  unfold forest_witness_canonical at h
  obtain ⟨b, hd, h⟩ := bind_returns _ _ _ h
  obtain ⟨⟨snapshot1, valid⟩, hpre, h⟩ := bind_returns _ _ _ h
  obtain ⟨valid1, hrec, h⟩ := bind_returns _ _ _ h
  obtain ⟨b0, h0, h⟩ := bind_returns _ _ _ h
  obtain ⟨b1, h1, h⟩ := bind_returns _ _ _ h
  obtain ⟨b2, h2, h⟩ := bind_returns _ _ _ h
  have ht : b2 = true := by
    cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h ⊢
  have ht := tail_scan platform input snapshot1 valid1 b0 b1 b2 h0 h1 h2 ht
  clear h h0 h1 h2
  have hr : valid = true ∧ (∀ note, recipient = some note →
      CanonDigest note.owner_key ∧ CanonDigest note.salt) := by
    cases recipient with
    | none =>
      simp only [Result.ok.injEq] at hrec
      exact ⟨hrec.trans ht.1, by simp⟩
    | some note =>
      cases valid
      · simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hrec
        exact False.elim (by simpa [← hrec] using ht.1)
      · refine ⟨rfl, ?_⟩
        simp only [↓reduceIte] at hrec
        obtain ⟨owner, ho, hrec⟩ := bind_returns _ _ _ hrec
        cases owner
        · simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hrec
          exact False.elim (by simpa [← hrec] using ht.1)
        · simp only [↓reduceIte] at hrec
          rw [ht.1] at hrec
          intro n hn
          cases Option.some.inj hn
          exact ⟨digest_return_canonical platform _ ho,
            digest_return_canonical platform _ hrec⟩
  rcases hr with ⟨hv, hr⟩
  subst valid
  rcases ht with ⟨_, hm, hs, hf⟩
  have ht0 : b = true := by
    by_contra hn
    simp only [hn, ↓reduceIte, bind_ok, Result.ok.injEq, Prod.mk.injEq, Bool.false_eq_true, and_false] at hpre
  have hc0 := digest_return_canonical platform input.pair.nullifier_key (by simpa only [ht0] using hd)
  simp only [ht0, ↓reduceIte, bind_ok] at hpre
  obtain ⟨b1, hd1, hpre⟩ := bind_returns _ _ _ hpre
  have ht1 : b1 = true := by
    by_contra hn
    simp only [hn, ↓reduceIte, bind_ok, Result.ok.injEq, Prod.mk.injEq, Bool.false_eq_true, and_false] at hpre
  have hc1 := digest_return_canonical platform input.pair.salt (by simpa only [ht1] using hd1)
  simp only [ht1, ↓reduceIte, bind_ok] at hpre
  obtain ⟨b2, hd2, hpre⟩ := bind_returns _ _ _ hpre
  have ht2 : b2 = true := by
    by_contra hn
    simp only [hn, ↓reduceIte, bind_ok, Result.ok.injEq, Prod.mk.injEq, Bool.false_eq_true, and_false] at hpre
  have hc2 := digest_return_canonical platform input.pair.pair_leaf.first_commitment (by simpa only [ht2] using hd2)
  simp only [ht2, ↓reduceIte, bind_ok] at hpre
  obtain ⟨b3, hd3, hpre⟩ := bind_returns _ _ _ hpre
  have ht3 : b3 = true := by
    by_contra hn
    simp only [hn, ↓reduceIte, bind_ok, Result.ok.injEq, Prod.mk.injEq, Bool.false_eq_true, and_false] at hpre
  have hc3 := digest_return_canonical platform input.pair.pair_leaf.second_commitment (by simpa only [ht3] using hd3)
  simp only [ht3, ↓reduceIte, bind_ok] at hpre
  have hocc : input.pair.pair_leaf.second_occupied < aspis_core.field.P := by
    by_contra hn
    simp only [hn, ↓reduceIte, bind_ok, Result.ok.injEq, Prod.mk.injEq, Bool.false_eq_true, and_false] at hpre
  simp only [hocc, ↓reduceIte] at hpre
  have hinv : input.pair.pair_leaf.second_occupancy_inverse < aspis_core.field.P := by
    by_contra hn
    simp only [hn, ↓reduceIte, bind_ok, Result.ok.injEq, Prod.mk.injEq, Bool.false_eq_true, and_false] at hpre
  simp only [hinv, ↓reduceIte] at hpre
  obtain ⟨b4, hd4, hpre⟩ := bind_returns _ _ _ hpre
  have ht4 : b4 = true := by
    by_contra hn
    simp only [hn, ↓reduceIte, bind_ok, Result.ok.injEq, Prod.mk.injEq, Bool.false_eq_true, and_false] at hpre
  have hc4 := digest_return_canonical platform change.owner_key (by simpa only [ht4] using hd4)
  simp only [ht4, ↓reduceIte, bind_ok] at hpre
  obtain ⟨b5, hd5, hpre⟩ := bind_returns _ _ _ hpre
  have ht5 : b5 = true := by
    by_contra hn
    simp only [hn, ↓reduceIte, bind_ok, Result.ok.injEq, Prod.mk.injEq, Bool.false_eq_true, and_false] at hpre
  have hc5 := digest_return_canonical platform change.salt (by simpa only [ht5] using hd5)
  simp only [ht5, ↓reduceIte, bind_ok] at hpre
  obtain ⟨b6, hd6, hpre⟩ := bind_returns _ _ _ hpre
  have ht6 : b6 = true := by
    by_contra hn
    simp only [hn, ↓reduceIte, bind_ok, Result.ok.injEq, Prod.mk.injEq, Bool.false_eq_true, and_false] at hpre
  have hc6 := digest_return_canonical platform snapshot.current_root (by simpa only [ht6] using hd6)
  simp only [ht6, ↓reduceIte, bind_ok] at hpre
  simp only [Result.ok.injEq, Prod.mk.injEq, decide_eq_true_eq] at hpre
  rcases hpre with ⟨heq, hasset⟩
  subst snapshot1
  constructor <;> (first | assumption |
    (simp only [CanonM, UScalar.lt_equiv, aspis_core.field.P] at *; assumption))
#print axioms witness_return_bounds
end I1

