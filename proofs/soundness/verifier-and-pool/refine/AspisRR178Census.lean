import AspisRR178FixedTrees
import AspisRR178FirstBound

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round178
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round163Core.indexedValue Round163Core.indexedLog pairTreeLog

/-- Exactly one touch record per distinct honest tree write address. -/
def touchAddresses (tape : Nat → State) (H : Bytes → State) : Finset Bytes :=
  ((pairTreeLog tape H).map Prod.fst).toFinset

abbrev G : Nat := 1048574
abbrev S : Nat := 2

theorem deduplicated_G (tape : Nat → State)
    (f : OraclePortStoredExperimentC4.Input) (D : LiteralByteProtocol.Decoder)
    (iv : State) (H : Bytes → State)
    (clean : ¬ Round56.Collision iv Round168.Fixed.Q (run H (Round168.Fixed.campaign tape f D))) :
    (touchAddresses tape H).card = G := by
  rw [touchAddresses,List.toFinset_card_of_nodup (campaign_pair_nodup tape f D iv H clean)]
  simp only [List.length_map,pairTreeLog,List.length_append,Round163Core.indexed_log_length]
  rw [Round155.count18]

/-- Distinct derivation addresses: each is counted once even when the
sampler or another honest phase later replays the cached read. -/
theorem deduplicated_derivations (coins : Fin Round168.coinCount) :
    (Finset.univ.image (Round168.address coins)).card = Round168.Fixed.N := by
  have inject : Function.Injective (Round168.address coins) := by
    simpa only [Round168.address] using Round168.Fixed.address_injective
      (Round168.expand (Round168.decodeCoins coins))
  rw [Finset.card_image_of_injective _ inject]
  simp only [Finset.card_univ,Fintype.card_fin]

def seedIndex (i : Fin Round168.Fixed.N) : Fin S :=
  ⟨i.val / Round168.Fixed.L,by have := i.isLt; dsimp [S,Round168.Fixed.N,Round168.Fixed.L] at *; omega⟩

theorem seedIndex_surjective : Function.Surjective seedIndex := by
  intro call
  refine ⟨⟨call.val*Round168.Fixed.L,by
    have := call.isLt; dsimp [S,Round168.Fixed.N,Round168.Fixed.L] at *; omega⟩,?_⟩
  apply Fin.ext
  simp [seedIndex]

/-- The derivation-address inventory has N distinct addresses but only S
seed tests: all positions in one call use the same decoded seed candidate. -/
theorem deduplicated_S : (Finset.univ.image seedIndex).card = S := by
  have all : Finset.univ.image seedIndex = Finset.univ := by
    ext call
    simp only [Finset.mem_image,Finset.mem_univ,true_and,iff_true]
    exact seedIndex_surjective call
  rw [all,Finset.card_univ,Fintype.card_fin]

theorem seed_tests_grouped (seeds : Fin S → State) (input : Bytes) :
    (∃ i : Fin Round168.Fixed.N, bytes (seeds (seedIndex i)) =
      Round123.seedSuffix (Round168.seedCandidate input)) ↔
    (∃ call : Fin S, bytes (seeds call) = Round123.seedSuffix (Round168.seedCandidate input)) := by
  constructor
  · rintro ⟨i,hit⟩; exact ⟨seedIndex i,hit⟩
  · rintro ⟨call,hit⟩
    obtain ⟨i,rfl⟩ := seedIndex_surjective call
    exact ⟨i,hit⟩

/-- Deduplicating address tests only decreases their weighted window count. -/
theorem sum_distinct_le (inputs : List Bytes) (weight : Bytes → Nat) :
    (∑ input ∈ inputs.toFinset, weight input) ≤ (inputs.map weight).sum := by
  induction inputs with
  | nil => simp
  | cons input rest ih =>
    simp only [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases mem : input ∈ rest.toFinset
    · rw [Finset.insert_eq_of_mem mem]
      omega
    · rw [Finset.sum_insert mem]
      omega

theorem distinctW_le_issuedW (log : List (Bytes × State)) :
    distinctW log ≤ Round133.W (Round167.inputReads log) := by
  have bound := sum_distinct_le (log.map Prod.fst) (fun input => input.length-31)
  simpa [distinctW,distinctLog,Round133.W,Round167.inputReads,
    Round133.QueryOrigin,Round80.NonHonest,List.filter_map,List.filter_true,List.map_map,
    Function.comp_def,Finset.sum_map_toList] using bound

theorem distinctW_first_read_cap (log : List (Bytes × State)) (L : Nat)
    (width : ∀ entry ∈ log, entry.1.length ≤ L) :
    distinctW log ≤ firstReads emptyTable log * (L-31) := by
  have all : ∀ entry ∈ distinctLog log, entry.1.length ≤ L := by
    intro entry mem
    obtain ⟨input,mem',eq⟩ := List.mem_map.mp mem
    obtain ⟨old,member,same⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_toList.mp mem'))
    have keyEq : old.1 = entry.1 := same.trans (congrArg Prod.fst eq)
    simpa only [keyEq] using width old member
  have bound := Round153.suffixW_read_lengths (distinctLog log) L all
  rw [Round153.suffixW_consumer _ .adversary (Or.inl (by simp [Round80.NonHonest])),distinct_length] at bound
  exact bound

#print axioms deduplicated_G
#print axioms deduplicated_derivations
#print axioms seedIndex_surjective
#print axioms deduplicated_S
#print axioms seed_tests_grouped
#print axioms sum_distinct_le
#print axioms distinctW_le_issuedW
#print axioms distinctW_first_read_cap
end AspisRR.Round178
end
