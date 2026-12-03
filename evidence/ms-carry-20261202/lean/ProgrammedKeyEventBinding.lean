import ProgrammedKeyCounting

/-! Bind coordinate KeyClash to finite pair events. Horizon is required on
all reached requests in the two actual logs, not only on endpoint runs.
Initial keys are a retained list, with duplicates conservatively counted. -/
set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators
namespace HonestCall.RevPublic
open HonestCall HonestCall.Rev2
variable {Secrets Public Request Publication Q A Ctx Seed K : Type}
abbrev KeyDraw := Draw Secrets Q A Seed
abbrev KeyLog := Log (Public := Public) (Request := Request) (Publication := Publication)
  (Q := Q) (A := A) (Ctx := Ctx)

theorem mass_mono {T : Type} (L : Law T) (e f : T → Prop)
    (h : ∀ x, e x → f x) : L.mass e ≤ L.mass f := by
  have aux : ∀ l : List (T × ℚ), (∀ z ∈ l, 0 ≤ z.2) →
      (l.map (fun z => if e z.1 then z.2 else 0)).sum ≤
      (l.map (fun z => if f z.1 then z.2 else 0)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons z zs ih =>
      intro hn
      have hz := hn z List.mem_cons_self
      have ht := ih (fun w hw => hn w (List.mem_cons_of_mem _ hw))
      have hp : (if e z.1 then z.2 else 0) ≤ (if f z.1 then z.2 else 0) := by
        by_cases he : e z.1
        · simp [he,h z.1 he]
        · by_cases hf : f z.1 <;> simp [he,hf,hz]
      simpa only [List.map_cons,List.sum_cons] using add_le_add hp ht
  exact aux L.weights L.nonnegative

theorem keyClash_contained (n c k : Nat)
    (coordinate : KeyDraw (Secrets := Secrets) (Q := Q) (A := A) (Seed := Seed) → Nat → Fin c → K)
    (initialKeys : List K) (d : KeyDraw) (log : KeyLog (Public := Public)
      (Request := Request) (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx))
    (horizon : ∀ j r x, Entry.event (.request j r x) ∈ log → j < n)
    (bad : KeyClash (fun d i => List.ofFn (coordinate d i)) (fun _ => initialKeys) k d log) :
    (∃ j ∈ (Finset.range n).erase k, ∃ a b, coordinate d k a = coordinate d j b) ∨
      ∃ a, ∃ b : Fin initialKeys.length, coordinate d k a = initialKeys.get b := by
  rcases bad with ⟨key,hk,hi | ⟨j,r,x,hne,hj,hkey⟩⟩
  · obtain ⟨a,ha⟩ := List.mem_ofFn.mp hk
    obtain ⟨b,hb⟩ := List.mem_iff_get.mp hi
    exact Or.inr ⟨a,b,ha.trans hb.symm⟩
  · obtain ⟨a,ha⟩ := List.mem_ofFn.mp hk
    obtain ⟨b,hb⟩ := List.mem_ofFn.mp hkey
    exact Or.inl ⟨j,Finset.mem_erase.mpr ⟨hne,Finset.mem_range.mpr (horizon j r x hj)⟩,
      a,b,ha.trans hb.symm⟩

/-- Actual two-log event union, with precise coordinate-pair coefficient.
The atom premises are deliberately separate from event containment. -/
theorem keyClash_mass (L : Law (KeyDraw (Secrets := Secrets) (Q := Q) (A := A) (Seed := Seed)))
    (n c k : Nat) (hk : k < n)
    (coordinate : Fin 2 → KeyDraw → Nat → Fin c → K) (initialKeys : List K)
    (logs : Fin 2 → KeyDraw → KeyLog (Public := Public) (Request := Request)
      (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx))
    (horizon : ∀ t d j r x, Entry.event (.request j r x) ∈ logs t d → j < n)
    (atom : ℚ)
    (crossAtom : ∀ t j, j ∈ (Finset.range n).erase k → ∀ a b,
      L.mass (fun d => coordinate t d k a = coordinate t d j b) ≤ atom)
    (initialAtom : ∀ t a (b : Fin initialKeys.length),
      L.mass (fun d => coordinate t d k a = initialKeys.get b) ≤ atom) :
    L.mass (fun d => ∃ t, KeyClash (fun d i => List.ofFn (coordinate t d i))
      (fun _ => initialKeys) k d (logs t d)) ≤
      (2 * (n-1) * c * c + 2 * c * initialKeys.length : Nat) * atom := by
  let J := ↥((Finset.range n).erase k)
  let cross : (Fin 2 × J × Fin c × Fin c) → KeyDraw → Prop :=
    fun z d => coordinate z.1 d k z.2.2.1 = coordinate z.1 d z.2.1.val z.2.2.2
  let initial : (Fin 2 × Fin c × Fin initialKeys.length) → KeyDraw → Prop :=
    fun z d => coordinate z.1 d k z.2.1 = initialKeys.get z.2.2
  have contained : ∀ d, (∃ t, KeyClash (fun d i => List.ofFn (coordinate t d i))
      (fun _ => initialKeys) k d (logs t d)) → (∃ z, cross z d) ∨ ∃ z, initial z d := by
    rintro d ⟨t,hbad⟩
    rcases keyClash_contained n c k (coordinate t) initialKeys d (logs t d)
      (horizon t d) hbad with ⟨j,hj,a,b,eq⟩ | ⟨a,b,eq⟩
    · exact Or.inl ⟨(t,⟨j,hj⟩,a,b),eq⟩
    · exact Or.inr ⟨(t,a,b),eq⟩
  have mono : L.mass (fun d => ∃ t, KeyClash (fun d i => List.ofFn (coordinate t d i))
      (fun _ => initialKeys) k d (logs t d)) ≤
      L.mass (fun d => (∃ z, cross z d) ∨ ∃ z, initial z d) := by
    exact mass_mono L _ _ contained
  have hc := mass_exists_finset L Finset.univ cross
  have hi := mass_exists_finset L Finset.univ initial
  have bc : (∑ z, L.mass (cross z)) ≤ ∑ _z : Fin 2 × J × Fin c × Fin c, atom :=
    Finset.sum_le_sum (fun z _ => crossAtom z.1 z.2.1.val z.2.1.property z.2.2.1 z.2.2.2)
  have bi : (∑ z, L.mass (initial z)) ≤ ∑ _z : Fin 2 × Fin c × Fin initialKeys.length, atom :=
    Finset.sum_le_sum (fun z _ => initialAtom z.1 z.2.1 z.2.2)
  have hu := mass_union L (fun d => ∃ z, cross z d) (fun d => ∃ z, initial z d)
  have cardJ : Fintype.card J = n-1 := by
    simp [J,Finset.card_erase_of_mem (Finset.mem_range.mpr hk)]
  simp only [Finset.mem_univ,true_and,Finset.sum_const,Finset.card_univ,
    Fintype.card_prod,Fintype.card_fin,cardJ,nsmul_eq_mul] at hc hi bc bi
  push_cast at bc bi ⊢
  nlinarith

end HonestCall.RevPublic
end
#print axioms HonestCall.RevPublic.keyClash_contained
#print axioms HonestCall.RevPublic.keyClash_mass
