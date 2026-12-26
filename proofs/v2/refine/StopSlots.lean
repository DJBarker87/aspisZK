import FieldSlots

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
variable {Q : ℕ} {e : Fin orderF ≃ F} {t : Trace} {l : List (Fin Q)}

def retryWord (t : Trace) (d : Digest) (k : Fin 3) (j : Fin 16) :=
  t.lookup (octets d ++ [1,k.val.toUInt8,j.val.toUInt8])

def scanState (t : Trace) (d : Digest) : ℕ → Digest
  | 0 => d
  | n+1 => (advance t (scanState t d n) [2]).getD 0

def scanWord (t : Trace) (d : Digest) (j : Fin 8) :=
  t.lookup (octets (scanState t d j.val) ++ [1])

theorem scan_slot (ord : OrderedStates t Q) (uniq : Uncontested e t Q)
    {pos : Fin Q} {d u} {n m : ℕ} (h : AtBlock t pos 34 n d)
    (run : scanBlocks t m d = some u) (j : Fin 8) (lo : n ≤ j.val) (hi : j.val < n+m) :
    probe e t pos .queries (0 : Fin 1) j =
      t.lookup (octets (scanState t d (j.val-n)) ++ [1]) := by
  induction m generalizing d n with
  | zero => omega
  | succ m ih =>
    simp only [scanBlocks,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
    obtain ⟨_,gu,d',next,tail⟩ := run
    by_cases eq : j.val = n
    · obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (guarded gu)
      rw [Nat.sub_eq_zero_of_le eq.le,scanState,hv]
      apply read_at ord uniq h (by omega) (tail := []) (by decide) _ hv
      apply addr_eq e _ _ rfl
      simp only [position,↓reduceIte,eq]; rfl
    have shift : ∀ i, scanState t d (i+1) = scanState t d' i := by
      intro i
      induction i with
      | zero => rw [scanState,scanState,scanState,next]; rfl
      | succ i step => rw [scanState,step]; rfl
    rw [show j.val-n = (j.val-(n+1))+1 by omega,shift]
    exact ih (next_block ord h next) tail (by omega) (by omega)

variable {x c pub : Bytes} {s : Stops} {z : Digest} {log : Recorded t e l}
variable (ord : OrderedStates t Q) (uniq : Uncontested e t Q)
  (ok : parseProof t (script log) x c s pub = some z)

include ord uniq ok

theorem scan_slots (j : Fin 8) (le : j.val ≤ s.scan.val) :
    probe e t (script log .queries 0).pos .queries (0 : Fin 1) j =
      scanWord t (absorbed t (script log) 34) j := by
  obtain ⟨o,u,h⟩ := row_origin ord log ok (r := 34) (by decide)
  rw [squeezeRow,ite_eq_left rfl] at h
  exact scan_slot ord uniq (at_first o) h j (Nat.zero_le _) (by omega)

theorem retry_slots (k : Fin 3) (j : Fin 16) (le : j.val ≤ (s.outside k).val) :
    probe e t (script log .ood 0).pos .ood k j =
      retryWord t (absorbed t (script log) 27) k j := by
  obtain ⟨o,u,h⟩ := row_origin ord log ok (r := 27) (by decide)
  simp only [squeezeRow,show ¬(27:ℕ) = 34 by decide,↓reduceIte,
    Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,gu,_⟩ := h
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (guarded gu k j.val le)
  rw [retryWord,hv]
  apply read_at ord uniq (at_first o) (by decide) (tail := [k.val.toUInt8,j.val.toUInt8]) (by simp) _ hv
  apply addr_eq e _ _ rfl
  simp only [position,↓reduceIte,UInt8.toNat_ofNat_of_lt' (show k.val < 256 by omega),
    UInt8.toNat_ofNat_of_lt' (show j.val < 256 by omega)]

#print axioms scan_slot
#print axioms scan_slots
#print axioms retry_slots
end
end V2.Refine.OnlineProof
