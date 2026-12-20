import P10.Prefix
import P7.Reader

noncomputable section
namespace V2.Sound.RO.Exchange.Strict.Run
open IOP Partial
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
variable {Q : ℕ} (e : Fin orderF ≃ F) (D : Geometry M F G)
local notation "S" => Game D Record.excluded
variable (packing : Packing (v2 e) (Game D Record.excluded))
  (t : Exchange.Trace) (pos : Fin Q)

/-- Read a reservation from the byte log. Only issued requests
produce a value. -/
def probe (i : Test) (k : Fin (v2 e i).count) (j : Fin (width i)) :=
  if h : ∃ b y, squeeze e t b (pos,⟨i,k,j⟩) = some y then
    squeeze e t h.choose (pos,⟨i,k,j⟩) else none

theorem get {i : Test} {x : Raw (v2 e)} {d : Pad e} (ok : agrees e t pos i x d)
    (k : Fin (v2 e i).count) (j : Fin (width i)) (y : Digest)
    (h : probe e t pos i k j = some y) :
    y = expand e i (x i k,d i k) j := by
  unfold probe at h
  split at h
  · exact ok k j _ _ h
  contradiction

/-- An ordinary group reads every block. The two variable-length
groups stop at the first admissible value or the 21st distinct line. -/
def readStream (i : Test) : (Fin (v2 e i).count → (v2 e i).Y) → Prop := by
  cases i
  case ood =>
    exact fun v => ∀ k : Fin 3, Partial.outside Record.excluded (reduce e) 16
      (probe e t pos .ood k) = some (v k)
  case queries =>
    exact fun v => Partial.scan 64 (Partial.unpack (probe e t pos .queries (0 : Fin 1))) ∅ = some (v (0 : Fin 1) : Sample).val
  case copy => exact fun v => ∀ k, ∃ y, probe e t pos .copy k (0 : Fin 1) = some y ∧ reduce e y = v k
  case theta => exact fun v => ∀ k, ∃ y, probe e t pos .theta k (0 : Fin 1) = some y ∧ reduce e y = v k
  case equality => exact fun v => ∀ k, ∃ y, probe e t pos .equality k (0 : Fin 1) = some y ∧ reduce e y = v k
  case mu => exact fun v => ∀ k, ∃ y, probe e t pos .mu k (0 : Fin 1) = some y ∧ reduce e y = v k
  case eta => exact fun v => ∀ k, ∃ y, probe e t pos .eta k (0 : Fin 1) = some y ∧ reduce e y = v k
  case masked => exact fun v => ∀ k, ∃ y, probe e t pos .masked k (0 : Fin 1) = some y ∧ reduce e y = v k
  case affineBatch => exact fun v => ∀ k, ∃ y, probe e t pos .affineBatch k (0 : Fin 1) = some y ∧ reduce e y = v k
  case kappa => exact fun v => ∀ k, ∃ y, probe e t pos .kappa k (0 : Fin 1) = some y ∧ reduce e y = v k
  case fold₀ => exact fun v => ∀ k, ∃ y, probe e t pos .fold₀ k (0 : Fin 1) = some y ∧ reduce e y = v k
  case fold₁ => exact fun v => ∀ k, ∃ y, probe e t pos .fold₁ k (0 : Fin 1) = some y ∧ reduce e y = v k
  case residual => exact fun v => ∀ k, ∃ y, probe e t pos .residual k (0 : Fin 1) = some y ∧ reduce e y = v k
  case finalBatch => exact fun v => ∀ k, ∃ y, probe e t pos .finalBatch k (0 : Fin 1) = some y ∧ reduce e y = v k
  case finalRounds => exact fun v => ∀ k, ∃ y, probe e t pos .finalRounds k (0 : Fin 1) = some y ∧ reduce e y = v k

attribute [local irreducible] Record.excluded outsideDraw Partial.outside
theorem oodWord {x : Raw (v2 e)} {d : Pad e} (ok : agrees e t pos .ood x d)
    (k : Fin 3) (j : Fin 16) (y : Digest) (h : probe e t pos .ood k j = some y) :
    y = (x .ood k : Fin 16 → Digest) j := get e t pos ok k j y h

theorem complete {i : Test} {x : Raw (v2 e)} {d : Pad e} (ok : agrees e t pos i x d)
    (v : Fin (v2 e i).count → (v2 e i).Y) (h : readStream e t pos i v) :
    ∀ k, (v2 e i).draw (x i k) = some (v k) := by
  cases i
  case ood =>
    intro k
    exact outside_ok Record.excluded (reduce e) 16 (probe e t pos .ood k) (x .ood k) (oodWord e t pos ok k) (v k) (h k)
  case queries =>
    intro k
    change Fin 1 at k
    have eq : k = (0 : Fin 1) := Subsingleton.elim _ _
    subst k
    apply (scan_event _ _).mpr
    exact scan_ok _ _ _ (unpack_ok _ _ _ (get e t pos ok (0 : Fin 1))) _ _ h
  all_goals
    intro k
    obtain ⟨u,hu,hv⟩ := h k
    have eq := get e t pos ok k (0 : Fin 1) u hu
    rw [← hv,eq]
    rfl

theorem packValue (i : Test) (x : Raw (v2 e)) (v : Fin (v2 e i).count → (v2 e i).Y)
    (h : ∀ k, (v2 e i).draw (x i k) = some (v k)) :
    grouped (v2 e) S packing i x = some (packing i v) := by
  have a : ∀ k, ∃ y, (v2 e i).draw (x i k) = some y := fun k => ⟨_,h k⟩
  rw [grouped,pack,dif_pos a]
  exact congrArg (fun z => some (packing i z)) (funext fun k =>
    Option.some.inj ((a k).choose_spec.symm.trans (h k)))

theorem whole (i : Test) (w : (S i).coins)
    (h : readStream e t pos i ((packing i).symm w)) : draw e D packing t pos i (· = w) := by
  intro x d ok
  exact ⟨_,packValue e D packing i x _ (complete e t pos ok _ h),Equiv.apply_symm_apply _ _⟩

/-- Round indices follow the coordinate order in the field vector. -/
structure RoundOrder : Prop where
  semantic : ∀ v : Fin 10 → F, (packing .masked v : Fin 10 → F) = v
  final : ∀ v : Fin 6 → F, (packing .finalRounds v : Fin 6 → F) = v

theorem semantic (r : RoundOrder e D packing) (j : Fin 10) (u : Digest)
    (h : probe e t pos .masked j (0 : Fin 1) = some u) :
    draw e D packing t pos .masked (fun v : Fin 10 → F => v j = reduce e u) := by
  intro x d ok
  let v : Fin 10 → F := fun i => reduce e (x .masked i)
  refine ⟨_,packValue e D packing .masked x v (fun _ => rfl),?_⟩
  change (packing .masked v : Fin 10 → F) j = reduce e u
  rw [r.semantic,get e t pos ok j (0 : Fin 1) u h]
  rfl

theorem finalRound (r : RoundOrder e D packing) (j : Fin 6) (u : Digest)
    (h : probe e t pos .finalRounds j (0 : Fin 1) = some u) :
    draw e D packing t pos .finalRounds (fun v : Fin 6 → F => v j = reduce e u) := by
  intro x d ok
  let v : Fin 6 → F := fun i => reduce e (x .finalRounds i)
  refine ⟨_,packValue e D packing .finalRounds x v (fun _ => rfl),?_⟩
  change (packing .finalRounds v : Fin 6 → F) j = reduce e u
  rw [r.final,get e t pos ok j (0 : Fin 1) u h]
  rfl

#print axioms get
#print axioms complete
#print axioms packValue
#print axioms whole
#print axioms semantic
#print axioms finalRound
end V2.Sound.RO.Exchange.Strict.Run
