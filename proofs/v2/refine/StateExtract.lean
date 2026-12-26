import StateRows
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 450000

theorem state_rows (H : Bytes → Block) (h : SHA H)
    (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (slices : Option f5w24_verify.CanonicalPublicSlices) (b : Slice U8) (s : SolanaDigest)
    (alpha : Samples10) (vals : alloc.vec.Vec Quintic) (last : Block) (ks : List Bytes)
    (run : Returns H (Observed.read_state_f5_with_slices pub slices b s)
      (.Ok (alpha,vals,last)) ks) :
    StateRows H b s alpha vals last ks := by
  unfold Observed.read_state_f5_with_slices at run
  obtain ⟨_,_,run⟩ := (returns_local h).mp run
  split at run
  · simp [returns_pure] at run
  obtain ⟨root,_,run⟩ := (returns_local h).mp run
  cases slices
  case' none =>
    obtain ⟨_,_,run⟩ := (returns_local h).mp run
    obtain ⟨_,_,run⟩ := (returns_local h).mp run
    obtain ⟨_,_,run⟩ := pass_value run (fun _ => rfl)
    simp only [Aeneas.Std.lift,returns_ok] at run
  case' some cps =>
    simp only [Aeneas.Std.lift,returns_ok] at run
    repeat' obtain ⟨_,_,run⟩ := (returns_local h).mp run
  all_goals
    obtain ⟨post,start,run⟩ := returns_hash h run
    obtain ⟨⟨r,w,a⟩,suffix,rows,run,order⟩ := (returns_bind h).mp run
    obtain ⟨⟨pos,z,sum⟩,rfl,run⟩ := pass_value run (fun _ => rfl)
    obtain ⟨tail,ht,run⟩ := (returns_local h).mp run
    obtain ⟨_,hp,run⟩ := (returns_local h).mp run
    obtain ⟨data,ed,run⟩ := pass_value run (fun _ => rfl)
    rw [ed] at hp
    simp only [returns_ok] at run
    obtain ⟨_,hd,run⟩ := (returns_local h).mp run
    obtain ⟨v,ev,run⟩ := pass_value run (fun _ => rfl)
    rw [ev] at hd
    simp only [returns_ok] at run
    obtain ⟨_,_,run⟩ := (returns_local h).mp run
    obtain ⟨⟨_,_⟩,_,run⟩ := (returns_local h).mp run
    obtain ⟨_,_,run⟩ := (returns_local h).mp run
    obtain ⟨_,_,run⟩ := (returns_local h).mp run
    obtain ⟨_,_,run⟩ := pass_value run (fun _ => rfl)
    obtain ⟨_,_,run⟩ := (returns_local h).mp run
    obtain ⟨_,_,run⟩ := (returns_local h).mp run
    obtain ⟨_,_,run⟩ := pass_value run (fun _ => rfl)
    repeat' obtain ⟨_,_,run⟩ := (returns_local h).mp run
    split at run
    · simp [returns_pure] at run
    obtain ⟨eq,rfl⟩ := returns_pure.mp run
    cases eq
    rw [start,order,List.append_nil]
    exact ⟨_,_,_,_,_,_,rfl,rows,ht,hp,hd⟩

#print axioms state_rows
end
end V2.Refine
