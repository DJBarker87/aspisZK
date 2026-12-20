import F2AverageBrowserStore

set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Browser
open Classical F2Night F2Morning WitnessHardnessN1
open Aeneas.Std
open IdealKeyRecovery ExtractorCost F2CountExt
open F2WitnessIdeal (run_bind qs_bind)
open R0P (poseidonPermutation)
open AspisV8R15.ExactTowerBase (M31Exact)
attribute [local irreducible] R0P.poseidonPermutation

structure Command where
  task : Task
  resolve : Resolve
  confirmed : Report → Bool

abbrev Policy := List Report → Cache → Option Command

structure Session where
  past : List Report
  cache : Cache
  raw : Tape

def advance (s : Session) (cmd : Command) : Session :=
  let z := step cmd.task cmd.resolve s.cache s.raw
  ⟨z.report :: s.past,commit cmd.task z (cmd.confirmed z.report),z.raw⟩

def runCampaign (policy : Policy) : Nat → Session → Session
  | 0,s => s
  | n+1,s =>
    match policy s.past s.cache with
    | none => s
    | some cmd => runCampaign policy n (advance s cmd)

def allCells (s : Session) := s.past.reverse.flatMap used ++ s.raw

def known (m : Cache) (s : Session) :=
  ∀ i c, s.cache i = some c → m i = some c ∨ ∃ r ∈ s.past, wrote r i c

theorem advance_exact (m : Cache) (s : Session) (cmd : Command) (h : known m s) :
    allCells (advance s cmd) = allCells s ∧ known m (advance s cmd) := by
  constructor
  · simp only [allCells,advance,List.reverse_cons,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.append_assoc,step_exact]
  · intro i c hc
    rcases commit_origin cmd.task cmd.resolve s.cache s.raw _ i c hc with he|he
    · rcases h i c he with hi|⟨r,hr,hw⟩
      · exact .inl hi
      · exact .inr ⟨r,List.mem_cons_of_mem _ hr,hw⟩
    · exact .inr ⟨_,List.mem_cons_self,he⟩

theorem preserved (policy : Policy) (m : Cache) (n : Nat) (s : Session) (h : known m s) :
    allCells (runCampaign policy n s) = allCells s ∧ known m (runCampaign policy n s) := by
  induction n generalizing s with
  | zero => exact ⟨rfl,h⟩
  | succ n ih =>
    rw [runCampaign]
    split
    · exact ⟨rfl,h⟩
    · rename_i cmd _
      obtain ⟨he,hk⟩ := advance_exact _ s cmd h
      exact ⟨(ih _ hk).1.trans he,(ih _ hk).2⟩

structure Sample where
  policy : Policy
  initial : Cache
  raw : Tape

def after (n : Nat) (x : Sample) :=
  runCampaign x.policy n ⟨[],x.initial,x.raw⟩

theorem at_prefix (n : Nat) (x : Sample) :
    allCells (after n x) = x.raw ∧ known x.initial (after n x) :=
  preserved x.policy x.initial n ⟨[],x.initial,x.raw⟩ fun _ _ h => Or.inl h

def unrecorded (n : Nat) (x : Sample) :=
  let s := after n x
  ∃ ns input c, s.cache (index ns input) = some c ∧
    x.initial (index ns input) ≠ some c ∧
    ¬ ∃ r ∈ s.past, wrote r (index ns input) c

theorem zero (n : Nat) (raw : HonestCall.Law Sample) : raw.mass (unrecorded n) = 0 := by
  apply AspisRR.RealHidden.mass_zero
  rintro x ⟨ns,input,c,hc,hn,hw⟩
  exact hw (((at_prefix n x).2 _ _ hc).resolve_left hn)

#print axioms advance_exact
#print axioms preserved
#print axioms at_prefix
#print axioms zero
end AspisE2E.F2Average.Browser
