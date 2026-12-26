import StateRows
import Row27
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe.f5w24_verify
noncomputable section
open Observed

theorem returns_digest {H : Bytes → Block} (h : SHA H) {α : Type}
    (s : SolanaDigest) (p : Parts) (f : Block → Plan α) (v : α) (ks : List Bytes) :
    Returns H (askDigest s p >>= f) v ks ↔
      ∃ rest, ks = keyBytes p :: rest ∧ Returns H (f (H (keyBytes p))) v rest := by
  refine ⟨returns_hash h,?_⟩
  rintro ⟨rest,rfl,run⟩
  apply (returns_bind h).mpr
  exact ⟨_,rest,(erase_ask _ _).trans (digest_call h _ _),run,
    by rw [identify_calls (askDigest s p) H [keyBytes p] (.ok (H (keyBytes p))) 0 (fun _ _ => rfl)]
       rfl⟩

theorem retry_calls (H : Bytes → Block) (h : SHA H) (s : SolanaDigest)
    (d : Block) (k c : U8) (buf : Scratch) (old : Block) (pts : Points) (ct : Counters)
    (ready : Ready buf d k) (hk : k.val < 3) (hc : c.val < 16) :
    callsOf (sample_ood_f_simul_loop0_loop0_body s pts ct k buf old c) H =
      [attemptKey d k c.val] := by
  obtain ⟨v,q,ev,rv,eq,key⟩ := retry_input buf d k c ready
  have active : c < OOD_MAX_ATTEMPTS := by rw [OOD_MAX_ATTEMPTS]; exact hc
  obtain ⟨x,ex,cx,_⟩ := ordinary_reduce (H (attemptKey d k c.val))
  obtain ⟨r,er,_,_⟩ := circle_draw option_laws x cx
  suffices ∃ y, Returns H (sample_ood_f_simul_loop0_loop0_body s pts ct k buf old c)
      y [attemptKey d k c.val] from this.choose_spec.2
  cases r <;> simp only [sample_ood_f_simul_loop0_loop0_body,active,↓reduceIte,ev,eq,
    Aeneas.Std.lift,returns_ok,askInto,returns_digest h,key_one,key,ex,er,put_draw _ k hk,
    returns_pure,List.cons.injEq,true_and]
  all_goals exact ⟨_,[],rfl,rfl,rfl⟩

def trialKeys (d : Block) (k : U8) (i j : ℕ) :=
  (List.range' i (j-i)).map (attemptKey d k)

theorem trial_step (d : Block) (k : U8) (i j : ℕ) (lt : i < j) :
    trialKeys d k i j = [attemptKey d k i] ++ trialKeys d k (i+1) j := by
  rw [trialKeys,trialKeys,show j-i = j-(i+1)+1 by omega,List.range'_succ]
  rfl

#print axioms returns_digest
#print axioms retry_calls
#print axioms trial_step
end
end V2.Refine
