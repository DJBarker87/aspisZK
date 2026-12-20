import Priv.P9.Program

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open Sound.RO Sound.RO.Exchange
open scoped Classical
set_option autoImplicit false

abbrev Challenge := (Fin 3 × Fin 16) ⊕ Fin 8 ⊕ Fin 22
abbrev Row := Fin 10 ⊕ Expanders ⊕ Challenge
abbrev Chosen := Fin 8 × Row

def ordinary (k : Fin 22) : Fin 245 :=
  ⟨if k.val < 10 then 53+3*k.val else if k.val = 10 then 194
    else if k.val < 13 then 197+(k.val-11) else if k.val < 15 then 201+(k.val-13)
    else if k.val < 21 then 186+(k.val-15) else 50,by split_ifs <;> omega⟩

def number : Challenge → Fin 245
  | .inl (i,j) => ⟨83+16*i.val+j.val,by omega⟩
  | .inr (.inl i) => ⟨205+2*i.val,by omega⟩
  | .inr (.inr k) => ordinary k

theorem ordinaryRange (i : Fin 22) : (ordinary i).val < 83 ∨
    186 ≤ (ordinary i).val ∧ (ordinary i).val < 205 := by
  unfold ordinary
  split_ifs <;> simp only <;> omega

theorem ordinaryInj : Function.Injective ordinary := by
  intro i j h
  have e := congrArg Fin.val h
  apply Fin.ext
  simp only [ordinary] at e
  split_ifs at e <;> omega

theorem numberInj : Function.Injective number := by
  rintro (⟨i,j⟩|i|i) (⟨u,v⟩|u|u) eq
  all_goals
    have e := congrArg Fin.val eq
    simp only [number] at e
    try have hi := ordinaryRange i
    try have hu := ordinaryRange u
  · rw [show i = u by ext; omega,show j = v by ext; omega]
  · omega
  · omega
  · omega
  · rw [show i = u by ext; omega]
  · omega
  · omega
  · omega
  · rw [ordinaryInj eq]

def atRow (i : Fin 8) : Row → Input
  | .inl j => .inl (old (order (i,j)))
  | .inr (.inl j) => .inr (.inr (.inl (i,j)))
  | .inr (.inr j) => .inr (.inr (.inr (.inl (i,number j))))

def selected (i : Chosen) := address (atRow i.1 i.2)

theorem selectedInj : Function.Injective selected := by
  rintro ⟨i,a|a|a⟩ ⟨j,b|b|b⟩ eq
  all_goals
    simp only [selected,atRow,old,Equiv.apply_eq_iff_eq,Prod.mk.injEq,
      Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,numberInj.eq_iff] at eq ⊢ <;> exact eq

theorem squeezeSlots (s : Strict.Sequential.Stops) (i : Fin 3) (j : Fin 16) (k : Fin 8) :
    operation s (number (.inl (i,j))).val =
        (if j.val ≤ (s.outside i).val then .readAt [1,i.val.toUInt8,j.val.toUInt8] else .skip) ∧
    operation s (number (.inr (.inl k))).val =
        (if k.val ≤ s.scan.val then .readAt [1] else .skip) := by
  constructor
  · let u := 83+16*i.val+j.val
    change operation s u = _
    have hu : 83 ≤ u ∧ u < 131 := by unfold u; omega
    rw [operation,if_neg (by omega),if_neg (by omega),if_neg (by omega),dif_pos hu.2]
    have he : (⟨(u-83)/16,by omega⟩ : Fin 3) = i := Fin.ext (by unfold u; simp; omega)
    simp only [he,show (u-83)%16 = j.val by unfold u; omega]
    rw [show (u-83)/16 = i.val by unfold u; omega]
  · let u := 205+2*k.val
    change operation s u = _
    have hu : 205 ≤ u ∧ u < 221 := by unfold u; omega
    simp (disch := omega) only [operation,if_neg,dif_neg,if_pos,if_true,show (u-205)/2 = k.val by
      unfold u; omega,show u%2 = 1 by unfold u; omega]

#print axioms numberInj
#print axioms selectedInj
#print axioms squeezeSlots
end V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
