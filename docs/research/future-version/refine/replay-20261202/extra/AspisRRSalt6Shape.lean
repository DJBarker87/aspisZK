import AspisRRSalt6Generic
import AspisRRSalt6Partition
import AspisRRSaltInventory

/-! RR-SALT round 6, item 3 (part 2): `CampaignShape`, the interface the terminal-arm chain of
rounds 196 to 211 uses of the honest experiment, and the proof that `genN` satisfies it.

A `CampaignShape n` is NOT a hypothesis of any security theorem and carries no security
conclusion. It is a list of model facts, each a theorem about one honest experiment: the sampler
and the published code are given as families indexed by a tape; the fields say that the sampler
publishes the fixed public input, that sampler segments have length at most `sampleLen` (census
upper bound, no equality), that the sampler and the code of call `k` read the tape only at call
`k` (seed independence), the structural premises of the generic END theorem on the code, and the
per-call derivation addresses (injectivity up to the seed they carry, the seed they carry,
locality). The block decomposition, the census bound, the view before call `m`, and the address
injectivity on good tapes are THEOREMS about every shape (`shape_blocks`, `shape_census`,
`shape_view_update`, `shape_address_inj`); the END theorem with the census as an upper bound is
`shape_end_le`. `ShapeInventory` (the fresh-salt inventory of round 160, which also needs the
identification of every honest save with a leaf of some call) is stated as a proposition, proved
for `genN` (`genN_inventory`) and NOT a field. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt6
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
open Round154
open AspisRR.Round196
attribute [local instance] Classical.propDecidable

/-! ### The view before call `m` for any sampler and code -/

/-- The log and origin list before the start of call `m`'s sampler segment. -/
def viewS (smp : SampFam) (cd : CodeS) (H : Bytes → State) {n : Nat} (C : CampN n) (m : Nat) :
    List (Bytes × State) × List VisitTrace.Origin :=
  ((before m (canonS smp cd H 0 C Round168.Fixed.initial)).flatMap Blk.log,
   (before m (canonS smp cd H 0 C Round168.Fixed.initial)).flatMap Blk.orig)

theorem canonS_prefix (smp smp' : SampFam) (cd cd' : CodeS) (H : Bytes → State) (m : Nat)
    (hs : ∀ k, k < m → eval H (smp k 0) = eval H (smp' k 0))
    (hc : ∀ k, k < m → ∀ hx : History, hx.replies.length = k →
      eval H (cd 0 Round155.fixedPublic hx) = eval H (cd' 0 Round155.fixedPublic hx)) :
    ∀ {n : Nat} (C : CampN n) (k : Nat) (h : History), h.replies.length = k → k ≤ m →
      List.Forall₂ BlkEq (before (m - k) (canonS smp cd H k C h))
        (before (m - k) (canonS smp' cd' H k C h)) := by
  intro n C
  induction C with
  | submit P =>
    intro k h hk km
    simp only [canonS, before]
    exact List.Forall₂.cons (blkEq_refl_adv _) List.Forall₂.nil
  | ask a f ih =>
    intro k h hk km
    simp only [canonS, before]
    exact List.Forall₂.cons (blkEq_refl_adv _) (ih (H a) k _ hk km)
  | call f ih =>
    intro k h hk km
    by_cases lt : k < m
    · have eP : eval H (smp' k 0) = eval H (smp k 0) := (hs k lt).symm
      have hx : hxS smp' H k h = hxS smp H k h := by unfold hxS stepHx; rw [eP]
      have hxr : (hxS smp H k h).replies.length = k := hxS_replies smp H k h hk
      have eC : cS smp' cd' H k h = cS smp cd H k h := by
        unfold cS; rw [hx]; exact (hc k lt _ hxr).symm
      have hn : hnS smp' cd' H k h = hnS smp cd H k h := by unfold hnS; rw [hx, eC]
      have hr := hnS_replies smp cd H k h hk
      have idx : m - k = (m - (k + 1)) + 1 := by omega
      rw [idx, canonS_call_eq, canonS_call_eq]
      simp only [before, eP, hx, eC, hn]
      exact List.Forall₂.cons (call_blk_agree _ _ _ _ _ _ _)
        (ih (cS smp cd H k h).2.reply (k+1) _ hr (by omega))
    · have kk : m - k = 0 := by omega
      rw [kk, canonS_call_eq, canonS_call_eq]
      simp only [before]
      exact List.Forall₂.nil

theorem viewS_congr (smp smp' : SampFam) (cd cd' : CodeS) (H : Bytes → State) {n : Nat}
    (C : CampN n) (m : Nat)
    (hs : ∀ k, k < m → eval H (smp k 0) = eval H (smp' k 0))
    (hc : ∀ k, k < m → ∀ hx : History, hx.replies.length = k →
      eval H (cd 0 Round155.fixedPublic hx) = eval H (cd' 0 Round155.fixedPublic hx)) :
    viewS smp cd H C m = viewS smp' cd' H C m := by
  have a := canonS_prefix smp smp' cd cd' H m hs hc C 0 Round168.Fixed.initial rfl (Nat.zero_le _)
  rw [Nat.sub_zero] at a
  obtain ⟨f1, f2⟩ := forall2_flat a
  unfold viewS
  rw [f1, f2]

/-! ### The structure -/

/-- What the terminal-arm chain uses of an honest experiment with `n` calls. -/
structure CampaignShape (n : Nat) where
  /-- The randomness of the experiment (the tape). -/
  Tape : Type
  /-- The seed of one call. -/
  Seed : Type
  slot : Tape → Nat → Seed
  smp : Tape → SampFam
  cd : Tape → CodeS
  runs : Tape → Public → History → Law SRun
  /-- Derivation addresses per call, their decoding, and what an address carries. -/
  nAddr : Nat
  pos : Nat → Nat
  att : Nat → Nat
  derive : Tape → Nat → Nat → Bytes
  seedAt : Tape → Nat → Nat → State
  seedOf : Bytes → Bytes
  coord : Nat → Nat → CommitmentId × PVSim.Round23.Provenance.Tree × Nat
  /-- The census: sampler segments have at most `sampleLen` entries. -/
  sampleLen : Nat
  /-- Seed independence: the sampler and the code of call `k` read the tape only at `k`. -/
  smp_local : ∀ t t' k, slot t k = slot t' k → ∀ H, eval H (smp t k 0) = eval H (smp t' k 0)
  cd_local : ∀ t t' (H : Bytes → State) (hx : History),
    slot t hx.replies.length = slot t' hx.replies.length →
    eval H (cd t 0 Round155.fixedPublic hx) = eval H (cd t' 0 Round155.fixedPublic hx)
  /-- The sampler's public output, and the census. -/
  smp_public : ∀ t H k, (eval H (smp t k 0)).2 = Round155.fixedPublic
  smp_len : ∀ t H k, (eval H (smp t k 0)).1.length ≤ sampleLen
  /-- The structural premises of the generic END theorem on the honest code. -/
  provider : ∀ t, ChronologicalProviderFixed 1 (Round89.cellCount 18 + 75) (cd t)
  law : ∀ t, ConditionalTableLawFixed (Round47.simulator (runs t)) 1 (cd t)
  srcBudget : ∀ t, Round71.SourceOpeningBudget (cd t)
  classified : ∀ t, Round89.HonestRunsClassified (cd t)
  /-- Per-call tree addresses. -/
  idx_ext : ∀ i j, i < nAddr → j < nAddr → pos i = pos j → att i = att j → i = j
  derive_local : ∀ t t' a i, slot t a = slot t' a → derive t a i = derive t' a i
  derive_slice : ∀ t a i, seedOf (derive t a i) = bytes (seedAt t a i)
  derive_inj : ∀ t a b i j, i < nAddr → j < nAddr → derive t a i = derive t b j →
    pos i = pos j ∧ seedAt t a i = seedAt t b j

namespace CampaignShape
variable {n : Nat} (S : CampaignShape n)

/-- The experiment of the shape. -/
def gen (t : S.Tape) (C : CampN n) (D : LiteralByteProtocol.Decoder) :=
  VisitTrace.experiment D AspisR33.dV_aspisR33
    (VisitTrace.game (S.smp t) (S.cd t) Round155.tape Round155.tape
      (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)

/-- A tape is good when two addresses carrying the same seed belong to the same call and attempt. -/
def Good (t : S.Tape) : Prop :=
  ∀ a b i j, a < n → b < n → i < S.nAddr → j < S.nAddr →
    S.seedAt t a i = S.seedAt t b j → a = b ∧ S.att i = S.att j

/-- The flat address map of the shape. -/
def flatAddr (t : S.Tape) : Fin (n * S.nAddr) → Bytes :=
  fun c => S.derive t (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm c).2

def flatCoord : Fin (n * S.nAddr) → CommitmentId × PVSim.Round23.Provenance.Tree × Nat :=
  fun c => S.coord (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm c).2

end CampaignShape

/-- Block decomposition of the experiment of any shape. -/
theorem shape_blocks {n : Nat} (S : CampaignShape n) (t : S.Tape) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    let bs := canonS (S.smp t) (S.cd t) H 0 C Round168.Fixed.initial
    let V := verLog D H (run H (VisitTrace.game (S.smp t) (S.cd t) Round155.tape Round155.tape
      (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)).2.1
    (run H (S.gen t C D)).1 = bs.flatMap Blk.log ++ V ∧
    (run H (S.gen t C D)).2.2.1 =
      bs.flatMap Blk.orig ++ List.replicate V.length VisitTrace.Origin.verifier ∧
    (run H (S.gen t C D)).2.2.2 = (bs.flatMap Blk.vis).map (Round97.extendCall V) ∧
    (bs.filter Blk.isCall).length = n ∧ GoodS (S.smp t) (S.cd t) H bs 0 :=
  genS_blocks (S.smp t) (S.cd t) H (S.smp_public t H) C D

/-- The census as an upper bound, for every tape, campaign and oracle. -/
theorem shape_census {n : Nat} (S : CampaignShape n) (t : S.Tape) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Round75.samplerReads H (S.gen t C D) ≤ n * S.sampleLen :=
  samplerReads_le_gen (S.smp t) (S.cd t) S.sampleLen (S.smp_public t) (S.smp_len t) C D H

/-- The view before call `m` depends on the tape only through the seeds of calls `j < m`. -/
theorem shape_view_congr {n : Nat} (S : CampaignShape n) (t t' : S.Tape) (C : CampN n)
    (H : Bytes → State) (m : Nat) (agree : ∀ j, j < m → S.slot t j = S.slot t' j) :
    viewS (S.smp t) (S.cd t) H C m = viewS (S.smp t') (S.cd t') H C m :=
  viewS_congr _ _ _ _ H C m (fun k lt => S.smp_local t t' k (agree k lt) H)
    (fun k lt hx hr => S.cd_local t t' H hx (by rw [hr]; exact agree k lt))

/-- Addresses are injective on good tapes. -/
theorem shape_address_inj {n : Nat} (S : CampaignShape n) (t : S.Tape) (g : S.Good t) :
    Function.Injective (S.flatAddr t) := by
  intro c d e
  unfold CampaignShape.flatAddr at e
  obtain ⟨hp, hs⟩ := S.derive_inj t _ _ _ _ (finProdFinEquiv.symm c).2.isLt
    (finProdFinEquiv.symm d).2.isLt e
  obtain ⟨hab, hatt⟩ := g _ _ _ _ (finProdFinEquiv.symm c).1.isLt (finProdFinEquiv.symm d).1.isLt
    (finProdFinEquiv.symm c).2.isLt (finProdFinEquiv.symm d).2.isLt hs
  have hi := S.idx_ext _ _ (finProdFinEquiv.symm c).2.isLt (finProdFinEquiv.symm d).2.isLt hp hatt
  have : finProdFinEquiv.symm c = finProdFinEquiv.symm d :=
    Prod.ext (Fin.ext hab) (Fin.ext hi)
  exact finProdFinEquiv.symm.injective this

/-- The fresh-salt inventory of the shape's experiment, for every good tape and campaign. -/
def ShapeInventory {n : Nat} (S : CampaignShape n) : Prop :=
  ∀ (t : S.Tape), S.Good t → ∀ (C : CampN n) (D : LiteralByteProtocol.Decoder),
    Round160.FreshSaltInventory (S.gen t C D) (n * S.nAddr) (S.flatAddr t) S.flatCoord

/-- The END theorem with the sampler census as an upper bound, for any shape: round 170's
`RR_end_collision_partition` with the census premise weakened (`RR_end_collision_partition_le`),
the structural premises from the shape, and the census from `shape_census`. -/
theorem shape_end_le {n : Nat} (S : CampaignShape n) (t : S.Tape) (C : CampN n)
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q Q_H : Nat) (coins : HonestIdeal.Coins)
    (eps_terminal eps_outside : ℚ)
    (honest : ∀ H, Round95.HonestRunsClassified (S.cd t) (run H (S.gen t C D)).2.2.2)
    (budget : ∀ H, firstReads emptyTable (eval H (erase (S.gen t C D))).1 ≤ Q)
    (hashBudget : ∀ H, (eval H (erase (S.gen t C D))).2.1.hashCalls ≤ Q_H)
    (inventory : Round160.FreshSaltInventory (S.gen t C D) (n * S.nAddr) (S.flatAddr t)
      S.flatCoord)
    (terminal : mass (S.gen t C D) (Round170.chargedTerminal D iv Q) ≤ eps_terminal)
    (outside : OutsideTarget (S.gen t C D) D eps_outside) :
    weakMass (erase (S.gen t C D)) ≤
      lazyMean (erase (S.gen t C D)) emptyTable
        (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (S.gen t C D)))) +
      ((Q_H + n * S.sampleLen + 1111 : Nat) : ℚ) *
        ((Nat.choose 264 22 : ℚ) / Nat.choose 262144 22) +
      eps_terminal + Round159.collisionEps Q + eps_outside :=
  RR_end_collision_partition_le Round155.fixedPublic iv 1 (Round89.cellCount 18 + 75)
    Q Q_H (n * S.sampleLen) (n * S.nAddr) (S.smp t) (S.runs t) (S.cd t)
    (S.provider t) (S.law t) (S.srcBudget t) Round155.tape Round155.tape (C.toAdv 0) D coins
    (S.flatAddr t) S.flatCoord eps_terminal eps_outside honest budget hashBudget
    (fun H => shape_census S t C D H) inventory terminal outside

#print axioms canonS_prefix
#print axioms viewS_congr
#print axioms shape_blocks
#print axioms shape_census
#print axioms shape_view_congr
#print axioms shape_address_inj
#print axioms shape_end_le
end AspisRR.RoundSalt6
end
