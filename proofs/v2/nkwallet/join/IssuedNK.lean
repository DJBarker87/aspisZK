import nkwallet.join.WalletDriverNK

noncomputable section
namespace V2.Coupling.NK.R3
open Aeneas Aeneas.Std AspisV2Prover AspisV2ProverPin8 AspisV2ProverPin8.f5w24_prover Sound.RO Sound.RO.Exchange AspisV2Prover.f5w24_prover
open ZK3.Hybrid.Lazy ZK3.Campaign.Seeded.Online
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

-- Local version of the private lemma in retry5/Driver.lean.
private theorem result_cases {α : Type} (r : Result α) :
    (∃ x, r = .ok x) ∨ (∃ e, r = .fail e) ∨ r = .div := by
  induction r using Result.cases with
  | ret x => exact .inl ⟨x, rfl⟩
  | div => exact .inr (.inr rfl)
  | vis i k =>
    cases i with
    | fail e =>
      have hk : k = PEmpty.elim := by funext x; exact x.elim
      subst k
      exact .inr (.inl ⟨e, rfl⟩)

def prior {n : ℕ} (x : Fin n → Step) (i : Fin n) : Bool :=
  decide (∀ j < i, (x j).result = .ok (.Err .Rejected))

theorem priorSucc {n : ℕ} (x : Fin (n+1) → Step) (i : Fin n) :
    prior x i.succ = (decide ((x 0).result = .ok (.Err .Rejected)) && prior (Fin.tail x) i) := by
  apply Bool.eq_iff_iff.mpr
  simp only [prior,decide_eq_true_eq,Bool.and_eq_true]
  exact ⟨fun h => ⟨h 0 (Fin.succ_pos i),fun j hj => h j.succ (Fin.succ_lt_succ_iff.mpr hj)⟩,
    fun h j => Fin.cases (fun _ => h.1) (fun k hk => h.2 k (Fin.succ_lt_succ_iff.mp hk)) j⟩

theorem enumerate (n : ℕ) (x : Fin n → Step) :
    reached n x = ((List.finRange n).filter (prior x)).map x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have first : prior x 0 = true := by simp [prior]
    rw [List.finRange_succ,List.filter_cons_of_pos first,List.filter_map,
      List.map_cons,List.map_map,reached]
    have test : prior x ∘ Fin.succ = fun i =>
        decide ((x 0).result = .ok (.Err .Rejected)) && prior (Fin.tail x) i :=
      funext (priorSucc x)
    rw [test]
    by_cases h : (x 0).result = .ok (.Err .Rejected)
    · simp only [h,decide_true,Bool.true_and,item,Retry5.NK.classify,Result.match.ok]
      exact congrArg (List.cons (x 0)) (ih (Fin.tail x))
    · simp only [decide_eq_false h,Bool.false_and,List.filter_false,List.map_nil]
      unfold item Retry5.NK.classify
      rcases result_cases (x 0).result with ⟨r,e⟩|⟨_,e⟩|e
      · rw [e,Result.match.ok]
        cases r with
        | Ok v => cases v; rfl
        | Err err => cases err <;> first | rfl | exact absurd e h
      · rw [e,Result.match.fail]
      · rw [e,Result.match.div]

end V2.Coupling.NK.R3
noncomputable section
namespace V2.Coupling.NK.R3
open AspisV2Prover AspisV2ProverPin8 AspisV2ProverPin8.f5w24_prover Sound.RO Sound.RO.Exchange MultiRho3 ZK3 ZK3.Hybrid.Lazy AspisV2Prover.f5w24_prover
open ZK3.Campaign ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online Wire
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 550000

variable {I V : Type} {n r : ℕ} (input : I → InputPair) (digest : I → Digest)
  (lo hi : SharedLoPoints) (other : Retry5.NK.Output → Wire.Result) (H : Hash)

def actions (j : I) (s : Digest) :=
  schedule H s (digest j) (input j) lo hi (fun _ => [])

def clean : {n r : ℕ} → Client I V n r → (Fin n → Digest) → Ledger → Prop
  | _,_,.done _,_,_ => True
  | _,_,.ask k f,seeds,z => clean (f (H k)) seeds z
  | _,_,.pay j f,seeds,z =>
    let next := inserted (reached 8 (actions input digest lo hi H j (seeds 0))) z
    next.Nodup ∧ clean (f (observe other (driver H (input j).pub (input j).trace (seeds 0))))
      (Fin.tail seeds) next

end V2.Coupling.NK.R3
