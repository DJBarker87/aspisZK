import ClientInputs
import ClientValidation
import WriteSponge
import WriteHash
import WriteValues
import Parents
noncomputable section
namespace V2.ClientProof.Construction
open Aeneas Aeneas.Std AspisV2Client aspis_statement.pool_v1.f5w24_trace
open aspis_statement.pool_v1.f5w24_types aspis_statement.poseidon24
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
open V2.ClientProof.Matrix V2.Funds.BoundedCollision
open Perm (DigestCanonical digest24OfArray StateCanonical state24OfArray digestOfState24)
open V2.ClientProof.Interval (inc number more ended)


theorem sameWords {a b : Words} (ca : DigestCanonical a) (cb : DigestCanonical b)
    (eq : digest24OfArray a = digest24OfArray b) : a = b := by
  apply (Array.eq_iff _ _).mpr
  apply List.ext_getElem (by rw [a.property,b.property])
  intro k hk _
  let i : Fin 10 := ⟨k,by rw [a.property] at hk; exact hk⟩
  have e := congrArg ZMod.val (congrFun eq i)
  simp only [digest24OfArray,ZMod.val_natCast,Nat.mod_eq_of_lt (ca i),Nat.mod_eq_of_lt (cb i)] at e
  exact UScalar.val_eq_imp _ _ e

theorem checked {a : Words} (h : DigestCanonical a) : digest24_canonical a = .ok true :=
  Forest.checked a fun _ _ _ e => cleanOfCanonical a h _ (List.mem_of_getElem? e)

theorem cleanPublic {a : Words} (h : Forest.clean a) : DigestCanonical a := by
  intro i
  exact h i.val i.isLt _ (List.getElem?_eq_getElem _)

def zeroState := Array.repeat 24#usize aspis_core.field.M31.ZERO
def zeroRate := Array.repeat 14#usize aspis_core.field.M31.ZERO

theorem padding (t : CTrace) (k : Usize) (g : Good t) (small : k.val < 57) :
    ∃ v u, write_permutation_24 t k zeroState zeroRate = .ok (v,u) ∧ Good u := by
  obtain ⟨v,u,e,f,_⟩ := block t k zeroState zeroRate g small
    (by intro i; simp only [zeroState,Array.repeat,Array.from_val,List.getElem_replicate,aspis_core.field.M31.ZERO]; decide)
    (by simp [zeroRate,Clean,Array.repeat,Array.from_val,aspis_core.field.M31.ZERO,P24])
  exact ⟨v,u,e,f⟩

theorem salt (t : CTrace) (k : Usize) (s : State) (dom : U32)
    (g : Good t) (small : k.val < 57) (cs : StateCanonical s) (cd : dom.val < P24) :
    ∃ rate v u d, Array.update zeroRate 0#usize dom = .ok rate ∧
      write_permutation_24 t k s rate = .ok (v,u) ∧ extract_packed_salt_24 v = .ok d ∧
      Good u ∧ DigestCanonical d ∧ digest24OfArray d = squeeze (state24OfArray s) dom.val := by
  have set : ∃ a : Rate, Array.update zeroRate 0#usize dom = .ok a ∧
      a.val = dom :: List.replicate 13 (0#u32) := by
    simp [Array.update,zeroRate,Array.repeat,Array.from_val,List.replicate,aspis_core.field.M31.ZERO]
  obtain ⟨a,ha,ea⟩ := set
  have clean : Clean a.val := by
    rw [ea]; simp [Clean,cd]
  obtain ⟨v,u,hw,gu,cv,ev⟩ := block t k s a g small cs clean
  obtain ⟨d,hd,ed,cc⟩ := extract v
  refine ⟨a,v,u,d,ha,hw,hd,gu,cc cv,?_⟩
  have eq : absorb (state24OfArray s) a.val 0 14 = bump (state24OfArray s) 0 dom.val := by
    funext i
    simp only [absorb,bump,wordAt,ea,Nat.zero_add]
    cases e : i.val with
    | zero => simp
    | succ n =>
      by_cases h : n < 13
      · have read : (List.replicate 13 (0#u32))[n]? = some 0#u32 := by
          rw [List.getElem?_eq_getElem (by simpa), List.getElem_replicate]
        simp only [List.getElem?_cons_succ,read,show n+1 < 14 by omega,ite_true,
          Nat.succ_ne_zero,ite_false,Option.getD_some,UScalar.ofNatCore_val_eq,Nat.cast_zero,add_zero]
      simp [show ¬n+1 < 14 by omega]
  rw [ed,ev,eq,squeeze]

def note (o b : Words) (v a : U32) :=
  digestOfState24 (sponge 0x41530003 (o.val ++ b.val ++ [v,a]))

theorem writeNote (t : CTrace) (k : Usize) (o b : Words) (v a : U32)
    (g : Good t) (room : k.val+1 < 57) (co : DigestCanonical o) (cb : DigestCanonical b)
    (cv : v.val < P24) (ca : a.val < P24) :
    ∃ inp d u, note_input_24 o b v a = .ok inp ∧
      write_sponge_24 t k aspis_statement.spend.DOMAIN_NOTE inp.to_slice = .ok (d,u) ∧
      Good u ∧ DigestCanonical d ∧ digest24OfArray d = note o b v a := by
  obtain ⟨x,ex,run⟩ := input22 o b
  have n : (o.val ++ b.val).length = 20 := by rw [List.length_append,o.property,b.property]; rfl
  unfold aspis_core.field.M31.ZERO at ex
  obtain ⟨y,z,hy,hz,ez⟩ := lastTwo x (o.val ++ b.val) 20#usize 21#usize v a ex
    (by rw [n]; rfl) (by rw [n]; rfl)
  have e : z.to_slice.val = o.val ++ b.val ++ [v,a] := by simp [Array.to_slice,ez]
  have clean : Clean z.to_slice.val := by
    rw [e]
    exact appendClean (appendClean (cleanOfCanonical _ co) (cleanOfCanonical _ cb))
      (by simp [Clean,cv,ca])
  have len : z.to_slice.val.length = 22 := by rw [e,List.length_append,n]; rfl
  obtain ⟨d,u,h,gu,c,f⟩ := spongeWrite t k aspis_statement.spend.DOMAIN_NOTE z.to_slice g
    (by omega) (fun _ => room) (by unfold aspis_statement.spend.DOMAIN_NOTE; decide)
    clean (by omega) (by omega)
  refine ⟨z,d,u,by rw [run,hy,bind_ok,hz],h,gu,c,?_⟩
  rw [f,e]; unfold aspis_statement.spend.DOMAIN_NOTE; rfl

#print axioms sameWords
#print axioms padding
#print axioms salt
#print axioms writeNote
end V2.ClientProof.Construction
