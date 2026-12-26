import AbsorbRun
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe.f5w24_verify
noncomputable section

theorem outside_run {H : Bytes → Block} (h : SHA H) (s : SolanaDigest)
    (state : Block) (data : Slice U8) {points seed ks}
    (run : Returns H (Observed.sample_ood_f_simul state data s) (some (points,seed)) ks) :
    let d := H (row27 state data)
    ∃ u v w a b c, First H d 0#u8 0 a u ∧ First H d 1#u8 0 b v ∧ First H d 2#u8 0 c w ∧
      Different u v w ∧ points = triple u v w ∧ seed = H (stateKey d a b c) ∧
      ks = row27 state data :: (retries d a b c ++ [stateKey d a b c]) := by
  intro d
  obtain ⟨buf,old,pts,ct,_,ready,run₀,e₀⟩ := absorb27_run h s state data run
  obtain ⟨u,a,i,j,_,f,r,run₁,e₁⟩ := draw_run h s d 0#u8 buf old pts ct ready (by simp) run₀
  rw [show bump 0#u8 = 1#u8 by decide] at run₁
  obtain ⟨v,b,k,l,_,g,t,run₂,e₂⟩ := draw_run h s d 1#u8 i j _ _ r (by simp) run₁
  rw [show bump 1#u8 = 2#u8 by decide] at run₂
  obtain ⟨w,c,m,n,_,o,p,run₃,e₃⟩ := draw_run h s d 2#u8 k l _ _ t (by simp) run₂
  rw [show bump 2#u8 = 3#u8 by decide,set_three,set_three] at run₃
  obtain ⟨diff,same,eq⟩ := counter_run h s d m n p u v w a b c run₃
  exact ⟨u,v,w,a,b,c,f,g,o,diff,(Prod.mk.inj same).1,(Prod.mk.inj same).2,
    by rw [e₀,e₁,e₂,e₃,eq]; simp only [retries,List.append_assoc]⟩

theorem reseed_run (H : Bytes → Block) (h : SHA H) (s : SolanaDigest) (seed : Block) :
    Returns H (Observed.TranscriptF5_new s seed .S2) ⟨H (seedKey seed),s⟩ [seedKey seed] := by
  simp only [Observed.TranscriptF5_new,aspis_r1_cost_probe.transport.Variant.tag,
    Aeneas.Std.lift,returns_ok,returns_digest h,returns_pure,seedKey,octets_value,
    keyBytes,Array.val_to_slice,Array.make_val,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.append_assoc]
  exact ⟨[],rfl,rfl,rfl⟩

#print axioms outside_run
#print axioms reseed_run
end
end V2.Refine
