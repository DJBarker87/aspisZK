import nkwallet.join.Publish13NK
noncomputable section
namespace V2.Coupling.NK.Thirteen
open Aeneas Aeneas.Std AspisV2Prover AspisV2ProverPin8 AspisV2ProverPin8.f5w24_prover alloc.vec AspisV2Prover.f5w24_prover
open aspis_statement.pool_v1.f5w24_types aspis_statement.pool_v1.f5w24_trace
open Sound.RO Sound.RO.Exchange ZK3 ZK3.Hybrid.Lazy ZK3.Honest
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

abbrev Step := U8 × Retry5.NK.Trial

-- Record a diagnostic for every retry. The driver returns only the last result.
def tagged (a : Step × Reason) : Reason ⊕ Option Retry5.NK.Output :=
  match Retry5.NK.classify a.1 with
  | .inl _ => .inl a.2
  | .inr x => .inr x

def retain (rs : List Reason) (last : Option (Option Retry5.NK.Output)) :=
  (Retry5.NK.finish [] last).map (fun y => (rs,y))

theorem eraseTags {n : ℕ} (a : Fin n → Step) (tag : Fin n → Reason)
    (rs : List Reason) (past : List U8) :
    (stop tagged retain n (fun j => (a j,tag j)) rs).map Prod.snd =
      stop Retry5.NK.classify Retry5.NK.finish n a past := by
  induction n generalizing rs past with
  | zero => simp [stop,retain,Retry5.NK.finish,PMF.map_comp,Function.comp_def,show (fun a : Retry5.NK.Output => a) = id from rfl,PMF.map_id]
  | succ n ih =>
    rw [stop,stop]
    simp only [tagged]
    cases h : Retry5.NK.classify (a 0) with
    | inl i => exact ih (Fin.tail a) (Fin.tail tag) _ _
    | inr v => simp [retain,Retry5.NK.finish,PMF.map_comp,Function.comp_def,show (fun a : Retry5.NK.Output => a) = id from rfl,PMF.map_id]

theorem retries (a : Step) :
    (Retry5.NK.classify a).isLeft ↔ a.2 = .ok (.Err .Rejected) := by
  rcases a with ⟨i,x⟩
  rcases Refine.outcome x with rfl|⟨e,rfl⟩|⟨a,rfl⟩
  · simp [Retry5.NK.classify]
  · simp [Retry5.NK.classify]
  cases a with
  | Ok v => cases v; simp [Retry5.NK.classify]
  | Err e => cases e <;> simp [Retry5.NK.classify]

variable (out : Vec U8) (ranks : Array Usize 4#usize) (k : U8)
local notation "result" => (Result.ok (core.result.Result.Ok (E := verifier.Error) (out,ranks,k)))

theorem hit (a : Step) :
    Retry5.NK.classify a = .inr (some result) ↔ a.2 = .ok (.Ok (out,ranks)) ∧ a.1 = k := by
  rcases a with ⟨i,x⟩
  rcases Refine.outcome x with rfl|⟨e,rfl⟩|⟨a,rfl⟩
  · simp [Retry5.NK.classify]
  · simp [Retry5.NK.classify]
  cases a with
  | Ok v => cases v; simp [Retry5.NK.classify,and_assoc]
  | Err e => cases e <;> simp [Retry5.NK.classify]

private theorem pureEq (a b : Retry5.NK.Output) : PMF.pure a = PMF.pure b ↔ a = b :=
  ⟨fun h => (PMF.mem_support_pure_iff _ _).mp (by rw [← h]; simp),fun h => h ▸ rfl⟩

theorem winner {n : ℕ} (a : Fin n → Step) (past : List U8) :
    stop Retry5.NK.classify Retry5.NK.finish n a past = PMF.pure result ↔
    ∃ j, (∀ l < j, (a l).2 = .ok (.Err .Rejected)) ∧
      (a j).2 = .ok (.Ok (out,ranks)) ∧ (a j).1 = k := by
  simp only [← retries,← hit]
  induction n generalizing past with
  | zero => simp [stop,Retry5.NK.finish,pureEq]
  | succ n ih =>
    rw [stop]
    cases h : Retry5.NK.classify (a 0) with
    | inl u =>
      rw [ih]
      constructor
      · rintro ⟨j,prev,ok⟩
        refine ⟨j.succ,?_,ok⟩
        intro l hl
        cases l using Fin.cases with
        | zero => rw [h]; rfl
        | succ l => exact prev l (Fin.succ_lt_succ_iff.mp hl)
      · rintro ⟨j,prev,ok⟩
        cases j using Fin.cases with
        | zero => rw [h] at ok; cases ok
        | succ j => exact ⟨j,fun l hl => prev l.succ (Fin.succ_lt_succ_iff.mpr hl),ok⟩
    | inr u =>
      have last : Retry5.NK.finish past (some u) = PMF.pure result ↔
          Retry5.NK.classify (a 0) = .inr (some result) := by
        rw [h]
        cases u <;> simp [Retry5.NK.finish,pureEq]
      rw [last]
      constructor
      · exact fun ok => ⟨0,fun j hj => (Fin.not_lt_zero j hj).elim,ok⟩
      · rintro ⟨j,prev,ok⟩
        cases j using Fin.cases with
        | zero => exact ok
        | succ j => have bad := prev 0 (Fin.succ_pos j); rw [h] at bad; contradiction

variable (H : MultiRho3.Hash) (pub : PairForestTerminalStatement24) (tr : Trace24)
    (s : Digest) (lo hi : SharedLoPoints)
    (a : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (b : SharedLoPoints.new 256#usize = .ok (.Ok hi))
local notation "T" => trial H pub tr s lo hi
local notation "B" => before H pub tr s lo hi
include a b

theorem observed (tag : Fin 8 → Reason) :
    (stop tagged retain 8 (fun j => ((idx j,T j),tag j)) []).map Prod.snd =
      PMF.pure (driver H pub tr s) :=
  (eraseTags (fun j => (idx j,T j)) tag [] []).trans (running H pub tr s lo hi a b).symm

theorem issued :
    driver H pub tr s = result ↔
    ∃ i, (∀ j < i, B j = .ok (.Err .Rejected) ∨
         ∃ v r, B j = .ok (.Ok (v,r)) ∧ tailCall H pub v = .ok (.Err .Rejected)) ∧
      (∃ v, B i = .ok (.Ok (v,ranks)) ∧ tailCall H pub v = .ok (.Ok out) ∧
       v.val.length = 64472 ∧ ∃ cert hints : List U8, cert.length = 480 ∧
         hints.length = 420 ∧ out.val = v.val ++ cert ++ hints) ∧ idx i = k := by
  rw [← pureEq,running H pub tr s lo hi a b,winner]
  simp only [failure,publication]

#print axioms eraseTags
#print axioms retries
#print axioms hit
#print axioms winner
#print axioms observed
#print axioms issued
end V2.Coupling.NK.Thirteen
