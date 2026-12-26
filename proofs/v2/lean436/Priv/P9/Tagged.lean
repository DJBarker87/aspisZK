import Priv.P8.TreeInputs

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended
open PMF Sound.RO Sound.RO.Exchange
open scoped Classical

abbrev Extra := Fin 8 × Fin 2
def marker (j : Fin 2) : UInt8 := if j = 0 then 0x7e else 0x7f

def tagged (a : Inputs) (i : Fin 8) (b : UInt8) :=
  (domain ++ octets (a.binding i)) ++ octets (a.nonce i) ++
    ([b] ++ le32 0 ++ octets (a.secret i))

theorem tagByte (a : Inputs) (i : Fin 8) (b : UInt8) :
    (tagged a i b)[domain.length + 64]? = some b := by
  let u := domain ++ octets (a.binding i) ++ octets (a.nonce i)
  have n : u.length = domain.length + 64 := by simp [u,octets]
  change (u ++ _)[_]? = _
  rw [← n,List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

variable (p : Public) (d : Digest) (x : Tape)
def extra (j : Extra) := tagged (values p d x) j.1 (marker j.2)

theorem recoverExtra (j : Extra) :
    digest (extra p d x j) (domain.length+32) = x (order (j.1,1)) := by
  have e : (domain ++ octets ((values p d x).binding j.1)).length =
      domain.length+32 := by simp [octets]
  rw [← e]
  exact recover _ _ _

theorem extraLength (j : Extra) : (extra p d x j).length = 138 := by
  simp only [extra,tagged,octets,le32,List.length_append,List.length_ofFn,
    List.length_cons,List.length_nil]
  rfl

theorem extraDistinct (hx : Function.Injective x) : Function.Injective (extra p d x) := by
  intro i j eq
  have same := (recoverExtra p d x i).symm.trans ((congrArg
    (fun z => digest z (domain.length+32)) eq).trans (recoverExtra p d x j))
  have tagEq := congrArg (fun z : Bytes => z[domain.length+64]?) eq
  simp only [extra,tagByte,Option.some.injEq] at tagEq
  have inj : ∀ u v, marker u = marker v → u = v := by decide
  exact Prod.ext (congrArg (fun z : Slot => z.1) (order.injective (hx same))) (inj _ _ tagEq)

theorem apart (j : Extra) (i : Slot) : request p d x i ≠ some (extra p d x j) := by
  intro h
  have sz := (lengths p d x i _ h).symm.trans (extraLength p d x j)
  have onlyMaster : ∀ u, size u = 138 → u = 6 := by decide
  obtain ⟨a,b⟩ := i
  have eq : b = 6 := onlyMaster _ sz
  subst b
  have he : tagged (values p d x) a 0x7d = extra p d x j := Option.some.inj h
  have t := congrArg (fun z : Bytes => z[domain.length+64]?) he
  simp only [extra,tagByte,Option.some.injEq] at t
  exact (show ∀ v, (0x7d : UInt8) ≠ marker v by decide) _ t

theorem forestLength (y : Label → Digest) (b : Payload) (i : Site) :
    (key y b i).length ∈ [36,66,194,546] := by
  obtain ⟨t,j|j|j⟩ := i <;>
    simp only [key,octets,le32,branch,List.length_append,List.length_ofFn,
      List.length_cons,List.length_nil]
  · decide
  · unfold width; split <;> decide
  · decide

#print axioms tagByte
#print axioms recoverExtra
#print axioms extraDistinct
#print axioms apart
#print axioms forestLength
end V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended
