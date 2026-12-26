import LevelData
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open V2.Sound.RO.Exchange.Strict.Run

theorem sweep_layer {H : Bytes → Block} {d : Bool} {nodes : Slots} {xs : List Cell}
    {k : ℕ} {keys : List Bytes} {r : Answer} (h : Sweep H d nodes xs k keys r)
    (ord : Sorted xs) (b : Bool) (hb : b → d) : ∀ ys l, r = some (ys,l) →
    ∃ f, FitsLayer xs b f ∧
      (∀ y ∈ ys, joins f y.key.val ∈ keys ∧ lane y b = value (H (joins f y.key.val))) ∧
      (slotBytes nodes b).drop k = gapsAt xs f ++ (slotBytes nodes b).drop l := by
  induction h with
  | finish =>
    intro ys l e
    cases e
    exact ⟨fun _ => 0,by simp [FitsLayer],by simp,by simp [gapsAt,gaps,positions,absent]⟩
  | short => simp
  | @step x xs tail k m a c ks q hop step ih =>
    intro ys l e
    cases q with
    | none => contradiction
    | some z =>
      obtain ⟨us,u⟩ := z
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
      obtain ⟨order,lt,_⟩ := hop_order hop ord
      obtain ⟨f,fit,par,slots⟩ := ih order us u rfl
      obtain ⟨g,good,atx,later,read⟩ := hop_layer hop ord b f fit
      refine ⟨g,good,?_,read _ slots⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|mem
      · rw [show (up H x a c).key = parent x.key from rfl,atx]
        cases b
        · simp [lane,up,calls]; split <;> simp
        · simp [lane,up,calls,hb rfl]
      obtain ⟨w,hw,ew⟩ := (sweep_order step order us u rfl).2 y mem
      rw [later _ (ew.symm ▸ lt w hw)]
      exact ⟨List.mem_append_right _ (par y mem).1,(par y mem).2⟩

theorem active_next {H : Bytes → Block} {d : Bool} {nodes : Slots} {xs ys : List Cell}
    {k l : ℕ} {keys : List Bytes} (h : Sweep H d nodes xs k keys (some (ys,l)))
    (ord : Sorted xs) (u : Locations) (n : ℕ) (p : positions xs = active u n) :
    positions ys = active u (n+1) := by
  ext i
  rw [member_key,active,Finset.mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨x,hx,e⟩ := (sweep_order h ord ys l rfl).2 y hy
    have mem := (member_key _ _).mpr ⟨x,hx,rfl⟩
    rw [p,active,Finset.mem_image] at mem
    obtain ⟨j,hj,eq⟩ := mem
    exact ⟨j,hj,by rw [pow_succ,← Nat.div_div_eq_div_mul,eq,e]⟩
  · rintro ⟨j,hj,rfl⟩
    have mem : u j / 2^n ∈ positions xs := by
      rw [p]; exact Finset.mem_image.mpr ⟨j,hj,rfl⟩
    obtain ⟨x,hx,e⟩ := (member_key _ _).mp mem
    obtain ⟨y,hy,eq,_⟩ := routes h ord ys l rfl x hx
    exact ⟨y,hy,by rw [pow_succ,← Nat.div_div_eq_div_mul,eq,e]⟩

#print axioms sweep_layer
#print axioms active_next
end
end V2.Refine
