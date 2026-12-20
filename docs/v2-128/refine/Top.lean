import Order
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

theorem sweep_align {H : Bytes → Block} {d : Bool} {nodes : Slots} {xs : List Cell}
    {k : ℕ} {ks : List Bytes} {r : Answer} (h : Sweep H d nodes xs k ks r) (aligned : 32 ∣ k) :
    ∀ ys l, r = some (ys,l) → 32 ∣ l ∧ (xs ≠ [] → ys ≠ []) := by
  induction h with
  | finish => simp [aligned]
  | short => simp
  | @step x xs ys k m a b ks r hop _ ih =>
    have div : 32 ∣ m := by cases hop <;> omega
    intro zs l eq
    cases r with
    | none => contradiction
    | some q =>
      obtain ⟨us,u⟩ := q
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
      exact ⟨(ih div us u rfl).1,by simp⟩

theorem traverse_align {H : Bytes → Block} {d : Bool} {nodes : Slots} {xs : List Cell}
    {depth k : ℕ} {ks : List Bytes} {r : Answer} (h : Traverse H d nodes depth xs k ks r)
    (aligned : 32 ∣ k) (live : xs ≠ []) :
    ∀ ys l, r = some (ys,l) → 32 ∣ l ∧ ys ≠ [] := by
  induction h with
  | endTree =>
    intro ys l e
    cases e
    exact ⟨aligned,live⟩
  | short => simp
  | @next n xs k ks ys l ts r step _ ih =>
    obtain ⟨a,b⟩ := sweep_align step aligned ys l rfl
    exact ih a (b live)

def Bounded (xs : List Cell) := ∀ x ∈ xs, x.key.val < 2^21

theorem at_top {H : Bytes → Block} {d : Bool} {nodes : Slots} {xs ys : List Cell}
    {ks : List Bytes} {l : ℕ} (h : Traverse H d nodes 21 xs 0 ks (some (ys,l)))
    (ord : Sorted xs) (range : Bounded xs) (live : xs ≠ []) :
    32 ∣ l ∧ ∃ y, ys = [y] ∧ y.key = 0#u32 := by
  obtain ⟨div,ne⟩ := traverse_align h (dvd_zero _) live ys l rfl
  obtain ⟨o,m⟩ := traverse_order h ord ys l rfl
  have z (y : Cell) (hy : y ∈ ys) : y.key.val = 0 := by
    obtain ⟨x,hx,e⟩ := m y hy
    rw [e,Nat.div_eq_of_lt (range x hx)]
  refine ⟨div,?_⟩
  match ys with
  | [] => contradiction
  | [y] => exact ⟨y,rfl,UScalar.val_eq_imp _ _ (z y (by simp))⟩
  | y::u::us =>
    have lt := (List.pairwise_cons.mp o).1 u (by simp)
    rw [z u (by simp)] at lt
    omega

theorem top_span {d : Bool} {ix : Keys} {src : Bank} {m : Usize} {y : Cell}
    (sp : Span d ix src m 0#usize [y]) (eq : y.key = 0#u32) :
    m = 1#usize ∧ get21 ix 0#usize = 0#u32 ∧ Holds d src 0#usize y := by
  have h : inc 0#usize = m := sp.2.2.2
  exact ⟨h.symm.trans (UScalar.val_eq_imp _ _ (next_val _ m sp.1)),sp.2.1.trans eq,sp.2.2.1⟩

def Authenticated (H : Bytes → Block) (d : Bool) (xs : List Cell) (ks : List Bytes)
    (root : Cell) := ∀ (history : Trace) (x : Cell), x ∈ xs → ∀ b : Bool, (b → d) →
    ∀ data, leaf data → (data,lane x b) ∈ history →
    Checked ((ks.reverse.map (event H)) ++ history) (lane root b) (Strict.Run.path x.key.val 21) data

theorem all_paths {H : Bytes → Block} {d : Bool} {nodes : Slots} {xs : List Cell}
    {ks : List Bytes} {l : ℕ} {y : Cell} (h : Traverse H d nodes 21 xs 0 ks (some ([y],l)))
    (ord : Sorted xs) : Authenticated H d xs ks y := by
  intro t x hx b valid data hd hit
  obtain ⟨z,hz,c⟩ := routes_checked h ord (ks.reverse.map (event H) ++ t)
    (fun key hk => List.mem_append_left _ (List.mem_map.mpr ⟨key,List.mem_reverse.mpr hk,rfl⟩))
    x.key.val data b valid [y] l rfl x hx 0 (by simp)
    (by rw [Strict.Run.path,Checked]; exact ⟨hd,List.mem_append_right _ hit⟩)
  simpa only [List.mem_singleton.mp hz,Nat.zero_add] using c

#print axioms sweep_align
#print axioms traverse_align
#print axioms at_top
#print axioms top_span
#print axioms all_paths
end
end V2.Refine
