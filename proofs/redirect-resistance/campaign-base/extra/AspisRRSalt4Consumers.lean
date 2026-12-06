import AspisRRSalt4Code

/-! RR-SALT round 4, item 2: the published use of the three salt families, at the level of
oracle addresses.

What the pinned prover does with the salts of one attempt (5ab5e512c1f; line numbers are those of
the files at that commit, quoted in the round record):
* family 0x71 (C1) and 0xf1 (C2): `derive_private_salts` (prover.rs 321, 411-422) derives the
  `2^18` salts of each tree; they enter the leaf hashes (host_commitment.rs 394, via
  `Commitment::new_salted`, prover.rs 18-30), and the salt of each of the 22 queried fibre
  indices `u` is APPENDED TO THE PROOF (`opening_salt(u)`, prover.rs 594-595; host_commitment.rs
  182-187): leaf index `u` for both trees.
* family 0x72 (folded tree): prover.rs 456-457, 571-585 (leaf hash with salt `u`), and the salt
  of leaf `u/4` for each queried `u` is appended to the proof (prover.rs 598).
* Only the accepted attempt's proof is published (prover.rs 959-966, `retry_attempt`;
  RealR1_publication.rs 38-47, 51-70, 72-93). A rejected attempt returns `Error::Rejected` and its
  result is discarded.
So all three families ARE published, at 22 queried positions each, never at more.

This module models that publication at the level of ADDRESSES, for the three families:
`pubIdx`, `openedAddr`, `publishedAddrs`. It proves: every published salt address is a real
address of the attempt (it is one of the sampler's reads of that attempt, `mem_attemptInputs`),
ends in the attempt's seed (`published_suffix`, so a query of the adversary at a published address
is a seed guess, covered by the touch arm `lazy_touch_arm2` for every family and index), and there
are at most `3 * 22` of them. `saltsF` is the salt of any family read from the table at the
accepted attempt; `saltsF_stop` says it is the oracle answer at the stopping attempt;
`saltsF_locality` says that the accepted attempt, and every salt that is published, depends on
the table only through the answers at the addresses of attempts up to the accepted one
(attempts after it are never consulted; earlier, rejected, attempts matter only through the
acceptance bit). `exhausted_stop` identifies the code's exhaustion decision with the sampler's.

NOT modelled: the value-level use of families 0xf1 and 0x72 (the leaf hashes and node hashes of
the C2 and folded trees, the 22-query openings of all three trees); the model's published code
keeps one tree with two openings, consuming family 0. Also not modelled: the tree-building oracle
queries that a REJECTED attempt may already have made before its rejection (rejection can occur
after the trees are built: prover.rs 465-466 and 468-472, with the error mappings at 400, 407 and 725-728). -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt4
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196
open AspisRR.RoundSalt3
attribute [local instance] Classical.propDecidable

/-! ### Published positions and addresses -/

/-- The leaf index of the salt published for a queried fibre index `u`: `u` for the trees C1 and
C2 (families 0 and 1), `u / 4` for the folded tree (family 2). -/
def pubIdx (f : Fin 3) (u : Fin 262144) : Fin 262144 :=
  if f = 2 then ⟨u.val / 4, by omega⟩ else u

theorem pubIdx_lt (u : Fin 262144) : (pubIdx 2 u).val < 65536 := by
  have := u.isLt
  simp only [pubIdx, if_true]
  omega

/-- The address of the salt published for family `f` and queried index `u`, attempt `k`. -/
def openedAddr (P : PubData) (m : Nat) (s : CallSeeds) (k : Nat) (f : Fin 3) (u : Fin 262144) :
    Bytes :=
  addrR P m s k f (pubIdx f u)

/-- All published salt addresses of attempt `k` for 22 queried indices, family by family. -/
def publishedAddrs (P : PubData) (m : Nat) (s : CallSeeds) (k : Nat) (Q : Fin 22 → Fin 262144) :
    List Bytes :=
  (List.finRange 3).flatMap (fun f => List.ofFn (fun j : Fin 22 => openedAddr P m s k f (Q j)))

theorem publishedAddrs_length (P : PubData) (m : Nat) (s : CallSeeds) (k : Nat)
    (Q : Fin 22 → Fin 262144) : (publishedAddrs P m s k Q).length = 3 * 22 := by
  simp only [publishedAddrs, List.length_flatMap, List.length_ofFn, List.map_const',
    List.sum_replicate, List.length_finRange]
  simp

/-- Every real address of an attempt is one of the sampler's reads of that attempt. -/
theorem mem_attemptInputs (P : PubData) (m : Nat) (s : CallSeeds) (k : Nat) (f : Fin 3)
    (i : Fin 262144) : addrR P m s k f i ∈ attemptInputs P m s k := by
  simp only [attemptInputs, famInputs, List.mem_append, List.mem_ofFn]
  fin_cases f
  · left; left; exact ⟨i, rfl⟩
  · left; right; exact ⟨i, rfl⟩
  · right; exact ⟨i, rfl⟩

theorem published_mem (P : PubData) (m : Nat) (s : CallSeeds) (k : Nat) (Q : Fin 22 → Fin 262144)
    (a : Bytes) (ha : a ∈ publishedAddrs P m s k Q) : a ∈ attemptInputs P m s k := by
  simp only [publishedAddrs, List.mem_flatMap, List.mem_ofFn] at ha
  obtain ⟨f, _, j, rfl⟩ := ha
  exact mem_attemptInputs P m s k f _

/-- Every published salt address ends in the seed of its attempt: a query at it is a guess of
that seed. -/
theorem published_suffix (P : PubData) (m : Nat) (s : CallSeeds) (k : Nat)
    (Q : Fin 22 → Fin 262144) (a : Bytes) (ha : a ∈ publishedAddrs P m s k Q) :
    AspisRR.Round123.seedSuffix a = bytes (s k) := by
  simp only [publishedAddrs, List.mem_flatMap, List.mem_ofFn] at ha
  obtain ⟨f, _, j, rfl⟩ := ha
  exact addrR_suffix P m s k f _

/-- For an attempt among the eight, a published address is a real address in the sense of the
touch arm (`isAddrR`), whatever the family. -/
theorem published_isAddrR (P : PubData) (m : Nat) (s : CallSeeds) (k : Fin 8)
    (Q : Fin 22 → Fin 262144) (a : Bytes) (ha : a ∈ publishedAddrs P m s k Q) :
    ∃ (k' : Fin 8) (f : Fin 3) (i : Fin 262144), a = addrR P m s k' f i := by
  simp only [publishedAddrs, List.mem_flatMap, List.mem_ofFn] at ha
  obtain ⟨f, _, j, rfl⟩ := ha
  exact ⟨k, f, _, rfl⟩

/-! ### The salts of every family at the accepted attempt -/

/-- The salt of family `f` at leaf `i`, read from the table at the accepted attempt. -/
def saltsF (P : PubData) (acc : AccFn) (tape : RTape) (h : History) (m : Nat) (f : Fin 3)
    (i : Fin 262144) : State :=
  (h.table (addrR P m (tape m) (accIdx P acc m (tape m) h) f i)).getD 0

/-- Family 0 is what the model's published code consumes. -/
theorem saltsF_zero (P : PubData) (acc : AccFn) (tape : RTape) (h : History) (m : Nat)
    (i : Fin 262144) :
    saltsF P acc tape h m 0 i = saltsR P acc tape h (baseN m) i.val := by
  simp only [saltsF, saltsR, base_attemptR, dif_pos i.isLt]

theorem table_at_stop (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State) (m : Nat)
    (h : History) (a : Bytes)
    (ha : a ∈ attemptInputs P m (tape m) (stopIdx P acc m (tape m) H)) :
    ((hxR P acc tape H m h).table a).getD 0 = H a := by
  have hcons : ∀ e ∈ (eval H (sampleR P acc tape m 0)).1, e.2 = H e.1 := by
    intro e he
    rw [sampleR_eval] at he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | he
    · exact loopLog_consistent P acc m (tape m) H 7 0 e he
    · subst he; rfl
  have hin : a ∈ ((eval H (sampleR P acc tape m 0)).1).map Prod.fst := by
    rw [sampleR_eval]
    simp only [List.map_append, List.mem_append]
    left
    exact List.mem_map.mpr ⟨(a, H a), loopLog_cover P acc m (tape m) H 7 0
      (stopIdx P acc m (tape m) H) (Nat.zero_le _) le_rfl a ha, rfl⟩
  have : (hxR P acc tape H m h).table = (eval H (sampleR P acc tape m 0)).1.foldl
      (fun tab av => put tab av.1 av.2) h.table := by simp only [hxR, stepHx, stepPR]
  rw [this, foldl_put_val H _ h.table hcons _, if_pos hin]
  rfl

/-- After the sampler segment, the salt of any family and leaf is the oracle answer at the real
address of the attempt where the sampler stopped. -/
theorem saltsF_stop (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State) (m : Nat)
    (h : History) (f : Fin 3) (i : Fin 262144) :
    saltsF P acc tape (hxR P acc tape H m h) m f i =
      H (addrR P m (tape m) (stopIdx P acc m (tape m) H) f i) := by
  unfold saltsF
  rw [accIdx_hxR]
  exact table_at_stop P acc tape H m h _ (mem_attemptInputs P m (tape m) _ f i)

/-- The code's exhaustion decision is the sampler's: the call publishes nothing exactly when the
attempt at which the sampler stopped is rejected. -/
theorem exhausted_stop (P : PubData) (acc : AccFn) (tape : RTape) (H : Bytes → State) (m : Nat)
    (h : History) (hlen : h.replies.length = m) :
    exhaustedR P acc tape (hxR P acc tape H m h) ↔
      acc m (stopIdx P acc m (tape m) H)
        ((attemptInputs P m (tape m) (stopIdx P acc m (tape m) H)).map H) = false := by
  have hr : (hxR P acc tape H m h).replies.length = m := by
    unfold hxR; rw [stepHx_replies]; exact hlen
  unfold exhaustedR acceptedAt
  rw [hr, accIdx_hxR]
  have hmap : (attemptInputs P m (tape m) (stopIdx P acc m (tape m) H)).map
      (fun a => ((hxR P acc tape H m h).table a).getD 0) =
      (attemptInputs P m (tape m) (stopIdx P acc m (tape m) H)).map H := by
    apply List.map_congr_left
    intro a ha
    exact table_at_stop P acc tape H m h a ha
  rw [hmap]

/-- Locality: if two histories agree, as table answers, on every address of every attempt up to
the accepted one, then they accept the same attempt and publish the same salts of every family.
Attempts after the accepted one are never consulted. -/
theorem saltsF_locality (P : PubData) (acc : AccFn) (tape : RTape) (m : Nat) (h h' : History)
    (agree : ∀ i, i ≤ accIdx P acc m (tape m) h → ∀ a ∈ attemptInputs P m (tape m) i,
      (h'.table a).getD 0 = (h.table a).getD 0) :
    accIdx P acc m (tape m) h' = accIdx P acc m (tape m) h ∧
      ∀ f i, saltsF P acc tape h' m f i = saltsF P acc tape h m f i := by
  have e : accIdx P acc m (tape m) h' = accIdx P acc m (tape m) h := by
    unfold accIdx
    apply idxFrom_congr
    intro i _ hile
    have hmap : (attemptInputs P m (tape m) i).map (fun a => (h'.table a).getD 0) =
        (attemptInputs P m (tape m) i).map (fun a => (h.table a).getD 0) :=
      List.map_congr_left (fun a ha => agree i hile a ha)
    simp only [hmap]
  refine ⟨e, fun f i => ?_⟩
  unfold saltsF
  rw [e]
  exact agree _ le_rfl _ (mem_attemptInputs P m (tape m) _ f i)

#print axioms publishedAddrs_length
#print axioms mem_attemptInputs
#print axioms published_mem
#print axioms published_suffix
#print axioms published_isAddrR
#print axioms saltsF_zero
#print axioms saltsF_stop
#print axioms exhausted_stop
#print axioms saltsF_locality
end AspisRR.RoundSalt4
end
