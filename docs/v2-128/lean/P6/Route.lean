import P6.Lift

open scoped Classical V2.Sound.Concrete
noncomputable section
namespace V2.Sound.RO.Exchange

variable {Q : ℕ} (u : User) (w : Words Q)

theorem dropPrefix (n k : ℕ) (h : n+k ≤ Q) :
    (prefixLog u w (n+k) h).drop k = prefixLog u w n (by omega) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (prefixLog u w (n+k+1) h).drop (k+1) = _
    rw [prefix_step u w (n+k) h,List.drop_succ_cons]
    exact ih (by omega)

def beforeRead (t : Trace) (i : Fin Q) := t.drop (Q-i.val)
def entry (t : Trace) (i : Fin Q) := (t.drop (Q-(i.val+1))).head?

variable {u} {t : Trace} {e : Fin orderF ≃ F} {l : Log Bytes (Raw (v2 e))}
  (v : Lift e u Q t l)

theorem rebuildLog (n : ℕ) (h : n ≤ Q) :
    t.drop (Q-n) = prefixLog u v.offers n h := by
  have eq : prefixLog u v.offers Q le_rfl = t := by
    rw [prefixLog,Nat.sub_self]
    simp only [Nat.zero_add]
    exact v.byteLog
  have a := dropPrefix u v.offers n (Q-n) (by omega)
  simpa only [Nat.add_sub_of_le h,eq] using a

theorem records (i : Fin Q) :
    ∃ y, entry t i = some (keyAt u v.offers i,y) ∧
    y = ((beforeRead t i).lookup (keyAt u v.offers i)).getD (v.offers i) := by
  rw [entry,beforeRead,rebuildLog v _ i.isLt,rebuildLog v _ i.isLt.le,prefix_step]
  exact ⟨_,rfl,rfl⟩

def route (e : Fin orderF ≃ F) (t : Trace) (i : Fin Q) : Option (Reservoir e Q) := do
  let (x,_) ← entry t i
  let (j,r,n) ← locate (beforeRead t i) (digest x 0) 0 8
  let k ← slot e r (x.drop 32) n
  if hj : j < i.val then some (⟨j,hj.trans i.isLt⟩,k) else none

theorem routes (i : Fin Q) : route e t i = proposed e u i (past i v.offers) := by
  obtain ⟨y,h,_⟩ := records v i
  rw [route,h,beforeRead,rebuildLog v _ i.isLt.le]
  rfl

def assignment (e : Fin orderF ≃ F) (t : Trace) (i : Fin Q) :=
  if ∃ j, j < i ∧ route e t j = route e t i then none else route e t i

theorem assignedAt (i : Fin Q) :
    assignment e t i = reserved e u v.offers i := by
  have eq : (∃ j, j < i ∧ route e t j = route e t i) ↔
      ∃ j, ∃ h : j < i, proposed e u j (short i j h (past i v.offers)) =
        proposed e u i (past i v.offers) := by
    simp only [routes v]
    exact ⟨fun ⟨j,lt,h⟩ => ⟨j,lt,h⟩,fun ⟨j,lt,h⟩ => ⟨j,lt,h⟩⟩
  simp only [assignment,reserved,once,eq]
  rw [routes v i]
  split <;> simp_all only

#print axioms dropPrefix
#print axioms rebuildLog
#print axioms records
#print axioms routes
#print axioms assignedAt
end V2.Sound.RO.Exchange
