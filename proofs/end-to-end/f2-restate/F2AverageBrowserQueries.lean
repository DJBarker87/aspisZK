import F2AverageBrowserStep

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

def probes (n : Note) :=
  qs poseidonPermutation (noteCommitmentQ n.owner n.value.val 77 n.salt)

theorem probes_length (n : Note) : (probes n).length = 3 :=
  (congrArg Prod.snd (eval_noteCommitment poseidonPermutation n.owner n.value.val 77 n.salt)).trans
    (noteCommitmentP_snd _ _ _ _ _)

theorem slot_queries (a : Tuple) (k : Nat) (t : Raw) (s cm : Key)
    (h : (run poseidonPermutation (slot a k t)).1 = .selected s cm) :
    (qs poseidonPermutation (noteCommitmentQ a.owner a.value.val a.asset s)).IsSuffix
      (qs poseidonPermutation (slot a k t)) := by
  induction k generalizing t with
  | zero => cases h
  | succ k ih =>
    rw [slot] at h ⊢
    cases hr : readWords t 8 with
    | mk out r =>
      rw [hr] at h
      cases out with
      | entropyError | exhausted => cases h
      | returned xs =>
        dsimp only at h ⊢
        rw [run_bind] at h
        rw [qs_bind]
        split at h
        · rename_i hn
          rw [ite_eq_left hn]
          exact (ih _ h).trans ⟨_,rfl⟩
        · rename_i hn
          rw [ite_eq_right hn]
          cases h
          simp only [qs,List.append_nil,List.suffix_refl]

def recorded (n : Note) (log : List PState) :=
  n.commitment = R0P.noteCommitment n.owner n.value.val 77 n.salt ∧ (probes n).IsSuffix log

theorem select_queries (key : Option Key) (owner : Key) (v : Fin (2^30)) (t : Raw)
    (n : Note) (h : (select key owner v t).result = .ok n) :
    recorded n (select key owner v t).queries := by
  let a : Tuple := ⟨owner,v,77⟩
  unfold select at h ⊢
  dsimp only at h ⊢
  cases he : (run poseidonPermutation (slot a (t.length+1) t)).1 with
  | selected s cm =>
    have hr := slot_queries _ _ _ _ _ he
    have hc := ((salt_bounds _ _ _).2.2 s cm he).2.1
    dsimp only [a] at he
    rw [he] at h
    cases h
    exact ⟨hc.symm,hr⟩
  | _ => dsimp only [a] at he; rw [he] at h; contradiction

theorem draw_queries (a : Account) (c : CallerNote) (t : Raw) (n : Note)
    (h : (draw a c t).result = .ok n) : recorded n (draw a c t).queries := by
  by_cases hv : c.value < 2^30
  · simp only [draw,dite_eq_left hv] at h ⊢
    cases hm : c.mode with
    | suppliedOwner =>
      rw [hm] at h
      dsimp only at h ⊢
      split at h
      · contradiction
      · rename_i hp
        rw [ite_eq_right hp]
        split at h
        · rename_i hr
          rw [ite_eq_left hr]
          exact select_queries _ _ _ _ _ h
        · rename_i hr
          rw [ite_eq_right hr]
          exact select_queries _ _ _ _ _ h
    | nativeOutputKey =>
      rw [hm] at h
      dsimp only at h ⊢
      cases hr : readWords t 8 with
      | mk out r =>
        rw [hr] at h
        cases out with
        | entropyError | exhausted => contradiction
        | returned xs =>
          obtain ⟨hc,hq⟩ := select_queries _ _ _ _ _ h
          exact ⟨hc,hq.trans ⟨_,rfl⟩⟩
  · rw [draw,dite_eq_right hv] at h
    contradiction

#print axioms probes_length
#print axioms slot_queries
#print axioms select_queries
#print axioms draw_queries
end AspisE2E.F2Average.Browser
