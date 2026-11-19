import AspisRR174Continuation

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round175
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round102.install Round163Core.indexedValue
  Round163Core.indexedLog Round168.Fixed.callCode Round168.Fixed.sample
  Round174.honestPair

/-- A fixed suffix query: the ordinary C1 leaf frame with salt zero. -/
def query : Bytes := [16,Round84.treeTag .C1] ++ List.replicate 512 0

def saltVector (i : Fin Round168.Fixed.N) : State :=
  Round157.salt (Round156.base 0)
    ((Equiv.swap (Round174.hiddenCoord 0) (0 : Fin Round168.Fixed.N)) i).val

def labels (tag : Fin 256) (j : Fin Round174.B) : State := fun k =>
  if k.val = 31 then 255 else if k.val = 3 then tag
  else Round157.salt (Round156.base 0) j.val k

def seeds : Round168.SeedTape := fun _ => 1

def coins : Fin Round168.coinCount := Round168.decodeCoins.symm seeds

/-- Every salt coordinate remains distinct on this concrete branch. -/
theorem salts_injective : Function.Injective saltVector := by
  intro i j eq
  apply (Equiv.swap (Round174.hiddenCoord 0) (0 : Fin Round168.Fixed.N)).injective
  apply Fin.ext
  exact Round157.salt_position _ _ _ _ (by
    have := ((Equiv.swap (Round174.hiddenCoord 0) (0 : Fin Round168.Fixed.N)) i).isLt
    dsimp [Round168.Fixed.N,Round168.Fixed.L] at *; omega) (by
    have := ((Equiv.swap (Round174.hiddenCoord 0) (0 : Fin Round168.Fixed.N)) j).isLt
    dsimp [Round168.Fixed.N,Round168.Fixed.L] at *; omega) eq

theorem target_salt : saltVector (Round174.hiddenCoord 0) = 0 := by
  simp only [saltVector,Equiv.swap_apply_left]
  funext k
  simp [Round157.salt,Round156.base]

/-- These witnesses do not use repeated hidden labels. -/
theorem labels_injective (tag : Fin 256) : Function.Injective (labels tag) := by
  intro i j eq
  have h0 := congrArg Fin.val (congrFun eq (0 : Fin 32))
  have h1 := congrArg Fin.val (congrFun eq (1 : Fin 32))
  have h2 := congrArg Fin.val (congrFun eq (2 : Fin 32))
  norm_num [labels,Round157.salt] at h0 h1 h2
  apply Fin.ext
  have := i.isLt
  have := j.isLt
  dsimp [Round174.B] at *
  omega

theorem labels_different : labels 1 0 ≠ labels 2 0 := by
  intro eq
  have h := congrFun eq (3 : Fin 32)
  norm_num [labels] at h

theorem target_address : Round174.hiddenAddress saltVector 0 = query := by
  change [16,Round84.treeTag .C1] ++ List.replicate 480 0 ++
    bytes (saltVector (Round174.hiddenCoord 0)) = _
  rw [target_salt]
  have zero : bytes (0 : State) = List.replicate 32 0 := rfl
  rw [zero,List.append_assoc,← List.replicate_add]
  rfl

/-- No installed hidden label occurs at any offset of this query. -/
theorem no_label_window (tag : Fin 256) (j : Fin Round174.B) :
    ¬ Round56.SuppliedLabel query (labels tag j) := by
  rintro ⟨offset,_,eq⟩
  have marker : (255 : Fin 256) ∈ bytes (labels tag j) := by
    apply List.mem_ofFn.mpr
    exact ⟨31,by simp [labels]⟩
  rw [← eq] at marker
  have present : (255 : Fin 256) ∈ query :=
    List.mem_of_mem_drop (List.mem_of_mem_take marker)
  simp only [query,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_replicate,Round84.treeTag] at present
  norm_num at present

theorem no_seed_match : ¬ Round167.secretInput seeds Round168.seedCandidate query := by
  rintro ⟨j,eq⟩
  have decoded : Round168.seedCandidate query = List.replicate 32 0 := by
    simp only [Round168.seedCandidate,query,Round84.privateTag,List.length_cons,
      List.length_nil,Nat.reduceAdd,List.drop_append,List.drop_replicate,Nat.reduceSub]
    change (List.replicate 445 (0 : Fin 256)).take 32 = List.replicate 32 0
    rw [List.take_replicate]
    rfl
  rw [decoded] at eq
  have h := congrArg (fun l : Bytes => l[0]?) eq
  norm_num [seeds,Round123.seedSuffix,bytes] at h

theorem query_safe (tag : Fin 256) :
    ¬ Round167.boundaryDanger (labels tag) seeds Round168.seedCandidate query := by
  rintro (⟨j,hit⟩ | hit)
  · exact no_label_window tag j hit
  · exact no_seed_match hit

/-- Every staged hidden cell is retained after the actual two-call prefix.
The proof uses symbolic leaf coverage, never expansion of the complete tree. -/
theorem retained_target (sample : Fin Round174.B → State) (H : Bytes → State) :
    let K := complete (Round174.stagedTable coins saltVector sample) H
    let tape := Round168.expand (Round168.decodeCoins coins)
    Round167.cacheWrites (Round174.pairLog tape K) emptyTable query = some (sample 0) := by
  intro K tape
  have address := Round174.actual_hidden_address coins saltVector sample salts_injective H 0
  change Round168.Fixed.indexedAddress tape (Round156.base 0) K 2 =
    Round174.hiddenAddress saltVector 0 at address
  rw [target_address] at address
  have value : K query = sample 0 := by
    rw [← target_address]
    exact (Round174.staged_values coins saltVector sample salts_injective H).2 0
  have seen : (query,K query) ∈ Round174.pairLog tape K := by
    rw [Round174.honest_pair_phases]
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_right
    apply List.mem_append_left
    apply List.mem_append_left
    have mem := Round170.indexed_leaf_issued
      (Round168.Fixed.saltAt tape K (Round156.base 0)) (Round156.base 0) K 18 0 2 (by decide)
    simp only [Nat.mul_zero,Nat.zero_add] at mem
    change (Round168.Fixed.indexedAddress tape (Round156.base 0) K 2,
      K (Round168.Fixed.indexedAddress tape (Round156.base 0) K 2)) ∈ _ at mem
    rw [address] at mem
    exact mem
  have consistent : ∀ entry ∈ Round174.pairLog tape K, entry.2 = K entry.1 := by
    have h := FS.eval_consistent K (Round174.honestPair tape)
    rw [Round174.honest_pair_eval] at h
    exact h
  rw [← value]
  exact Round172.earlier_read_cached K _ emptyTable query consistent seen

/-- The suffix is fixed independently of coins, salts, labels and replies. -/
def suffix : Program Bytes State State := .ask query fun answer => .done answer

def retained (tag : Fin 256) (H : Bytes → State) : Table Bytes State :=
  let K := complete (Round174.stagedTable coins saltVector (labels tag)) H
  Round167.cacheWrites
    (Round174.pairLog (Round168.expand (Round168.decodeCoins coins)) K) emptyTable

/-- The first query is safe, but returns a label-dependent retained answer. -/
theorem retained_safe_read (tag : Fin 256) (H : Bytes → State) :
    eval (complete (retained tag H) H)
      (Round167.stopBefore
        (Round167.boundaryDanger (labels tag) seeds Round168.seedCandidate) suffix) =
      ([(query,labels tag 0)],some (labels tag 0)) := by
  have cached : retained tag H query = some (labels tag 0) := retained_target (labels tag) H
  simp only [suffix,Round167.stopBefore,if_neg (query_safe tag),eval,
    complete_cached _ H _ _ cached]

/-- No single label-independent stopped run can equal both actual runs.
This is pointwise, on an injective salt vector and injective label vectors;
it is not a lower bound for the averaged terminal event. -/
theorem reference_transport_counterexample (H : Bytes → State) :
    Function.Injective saltVector ∧ Function.Injective (labels 1) ∧
    Function.Injective (labels 2) ∧
    (∀ tag : Fin 256,
      ¬ Round167.boundaryDanger (labels tag) seeds Round168.seedCandidate query) ∧
    ¬ ∃ reference : View Bytes State (Option State),
      (∀ tag : Fin 256,
        eval (complete (retained tag H) H)
          (Round167.stopBefore
            (Round167.boundaryDanger (labels tag) seeds Round168.seedCandidate) suffix) =
          reference) := by
  refine ⟨salts_injective,labels_injective 1,labels_injective 2,query_safe,?_⟩
  rintro ⟨reference,same⟩
  have eq := (same 1).trans (same 2).symm
  rw [retained_safe_read,retained_safe_read] at eq
  have out := congrArg Prod.snd eq
  exact labels_different (Option.some.inj out)

#print axioms salts_injective
#print axioms target_salt
#print axioms labels_injective
#print axioms labels_different
#print axioms target_address
#print axioms no_label_window
#print axioms no_seed_match
#print axioms query_safe
#print axioms retained_target
#print axioms retained_safe_read
#print axioms reference_transport_counterexample
end AspisRR.Round175
end
