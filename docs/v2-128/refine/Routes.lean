import Traversal
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

def lane (x : Cell) (b : Bool) := if b then x.b else x.a

def Routed (H : Bytes → Block) (d : Bool) (ks : List Bytes) (x y : Cell) :=
  y.key.val = x.key.val/2 ∧ ∀ b : Bool, (b → d) → ∃ sib,
    sideKey x.key (lane x b) sib ∈ ks ∧
    lane y b = value (H (sideKey x.key (lane x b) sib))

theorem routed_step (H : Bytes → Block) (d : Bool) {nodes : Slots} {x : Cell}
    {xs ys : List Cell} {k l : ℕ} {a b : Bytes} (hop : Hop nodes x k xs ys l a b)
    (ord : Sorted (x::xs)) (z : Cell) (hz : z ∈ x::xs) :
    Routed H d (calls d a b) z (up H x a b) ∨ z ∈ ys := by
  cases hop with
  | @both y ys eq =>
    obtain ⟨even,odd,_⟩ := paired_keys _ _ ((List.pairwise_cons.mp ord).1 y (by simp)) eq
    rcases List.mem_cons.mp hz with rfl|hz
    · left
      refine ⟨parent_val _,fun b h => ⟨lane y b,?_⟩⟩
      cases b
      · simp [lane,sideKey,even,up,calls]; split <;> simp
      · simp [lane,sideKey,even,up,calls,h rfl]
    rcases List.mem_cons.mp hz with rfl|hz
    · left
      refine ⟨by rw [up,← eq,parent_val],fun b h => ⟨lane x b,?_⟩⟩
      cases b
      · simp [lane,sideKey,odd,up,calls]; split <;> simp
      · simp [lane,sideKey,odd,up,calls,h rfl]
    exact Or.inr hz
  | @single xs a b _ _ _ _ =>
    rcases List.mem_cons.mp hz with rfl|hz
    · left
      refine ⟨parent_val _,fun i h => ⟨if i then b else a,?_⟩⟩
      cases i
      · simp [lane,up,calls]; split <;> simp
      · simp [lane,up,calls,h rfl]
    exact Or.inr hz

theorem routes {H : Bytes → Block} {d : Bool} {nodes : Slots} {xs : List Cell}
    {k : ℕ} {keys : List Bytes} {r : Answer} (h : Sweep H d nodes xs k keys r)
    (ord : Sorted xs) : ∀ ys l, r = some (ys,l) → ∀ x ∈ xs, ∃ y ∈ ys, Routed H d keys x y := by
  induction h with
  | finish => simp
  | short => simp
  | @step x xs tail k m a b ks r hop _ ih =>
    intro ys l e z hz
    cases r with
    | none => contradiction
    | some q =>
      obtain ⟨us,u⟩ := q
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
      rcases routed_step H d hop ord z hz with ⟨eq,f⟩|mem
      · refine ⟨_,List.mem_cons_self,eq,fun i v => ?_⟩
        obtain ⟨s,hit,res⟩ := f i v
        exact ⟨s,List.mem_append_left _ hit,res⟩
      obtain ⟨y,hy,eq,f⟩ := ih (hop_order hop ord).1 us u rfl z mem
      refine ⟨y,List.mem_cons_of_mem _ hy,eq,fun i v => ?_⟩
      obtain ⟨s,hit,res⟩ := f i v
      exact ⟨s,List.mem_append_right _ hit,res⟩

theorem routes_checked {H : Bytes → Block} {d : Bool} {nodes : Slots} {xs : List Cell}
    {depth k : ℕ} {ks : List Bytes} {r : Answer} (h : Traverse H d nodes depth xs k ks r)
    (ord : Sorted xs) (t : Trace) (recorded : ∀ key ∈ ks, event H key ∈ t)
    (idx : ℕ) (data : Bytes) (b : Bool) (valid : b → d) :
    ∀ ys l, r = some (ys,l) → ∀ x ∈ xs, ∀ n, x.key.val = idx / 2^n →
      Checked t (lane x b) (Strict.Run.path idx n) data →
      ∃ y ∈ ys, Checked t (lane y b) (Strict.Run.path idx (n+depth)) data := by
  induction h with
  | endTree =>
    intro ys l eq x hx n _ c
    cases eq
    exact ⟨x,hx,c⟩
  | short => simp
  | @next depth xs k keys ys l ts r step _ ih =>
    intro zs u eq x hx n pos c
    obtain ⟨y,hy,py,f⟩ := routes step ord ys l rfl x hx
    obtain ⟨s,hit,e⟩ := f b valid
    have cy := path_step _ pos (recorded _ (List.mem_append_left ts hit)) c
    rw [← e] at cy
    have p : y.key.val = idx / 2^(n+1) := by rw [py,pos,pow_succ,← Nat.div_div_eq_div_mul]
    rw [show n + (depth+1) = n+1+depth by omega]
    exact ih (sweep_order step ord ys l rfl).1 (fun _ hk => recorded _ (List.mem_append_right keys hk))
      zs u eq y hy (n+1) p cy

#print axioms routed_step
#print axioms routes
#print axioms routes_checked
end
end V2.Refine
