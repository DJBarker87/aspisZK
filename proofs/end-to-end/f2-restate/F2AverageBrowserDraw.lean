import F2AverageBrowserWords

set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Browser
open Classical F2Night F2Morning WitnessHardnessN1
open Aeneas.Std
open IdealKeyRecovery ExtractorCost F2CountExt
open F2WitnessIdeal (run_bind qs_bind)
open R0P (poseidonPermutation)
open AspisV8R15.ExactTowerBase (M31Exact)
attribute [local irreducible] R0P.poseidonPermutation

structure Account where
  key : Key
  owner : Key
  recipient : Key

structure Note where
  key : Option Key
  owner : Key
  value : Fin (2^30)
  salt : Key
  commitment : Key

inductive Error where
  | value
  | entropy
  | exhausted
  | trigger

structure Draw where
  result : Except Error Note
  rest : Raw
  queries : List PState

def select (key : Option Key) (owner : Key) (v : Fin (2^30)) (t : Raw) : Draw :=
  let p := slot ⟨owner,v,77⟩ (t.length+1) t
  let z := run poseidonPermutation p
  let out := match z.1 with
    | .failed => .error Error.entropy
    | .exhausted => .error .exhausted
    | .triggered => .error .trigger
    | .selected s cm => .ok (Note.mk key owner v s cm)
  ⟨out,z.2,qs poseidonPermutation p⟩

def draw (a : Account) (c : CallerNote) (t : Raw) : Draw :=
  if h : c.value < 2^30 then
    let v := (⟨c.value,h⟩ : Fin (2^30))
    match c.mode with
    | .suppliedOwner =>
      if c.value = 0 then ⟨.error .value,t,[]⟩
      else if c.role = .recipient then select none a.recipient v t
      else select (some a.key) a.owner v t
    | .nativeOutputKey =>
      match readWords t 8 with
      | (.entropyError,r) => ⟨.error .entropy,r,[]⟩
      | (.exhausted,r) => ⟨.error .exhausted,r,[]⟩
      | (.returned xs,r) =>
        let p := ownerKeyQ (saltOf xs)
        let d := select (some (saltOf xs)) (run poseidonPermutation p) v r
        {d with queries := qs poseidonPermutation p ++ d.queries}
  else ⟨.error .value,t,[]⟩

def valid (v n : Nat) (t : Raw) (d : Draw) :=
  d.rest.IsSuffix t ∧ d.result ≠ .error .trigger ∧
    ∀ out, d.result = .ok out → out.value.val = v ∧ out.commitment 7 ≠ 0 ∧
      d.rest.length + n ≤ t.length

theorem selected (key : Option Key) (owner : Key) (v : Fin (2^30)) (t : Raw) :
    valid v.val 8 t (select key owner v t) := by
  let a : Tuple := ⟨owner,v,77⟩
  have hn := enough a t
  obtain ⟨hs,_,hh⟩ := salt_bounds a (t.length+1) t
  unfold valid select
  generalize he : run poseidonPermutation (slot a (t.length+1) t) = z at hn hs hh
  rcases z with ⟨out,tail⟩
  dsimp only [a] at he
  simp only [he]
  cases out with
  | triggered => exact (hn rfl).elim
  | failed | exhausted => exact ⟨hs,nofun,fun _ h => by cases h⟩
  | selected s cm =>
    obtain ⟨hl,_,hc⟩ := hh s cm rfl
    refine ⟨hs,nofun,?_⟩
    intro out h
    cases h
    exact ⟨rfl,hc,hl⟩

theorem draw_valid (a : Account) (c : CallerNote) (t : Raw) :
    valid c.value (if c.mode = .nativeOutputKey then 16 else 8) t (draw a c t) := by
  by_cases hv : c.value < 2^30
  · simp only [draw,dite_eq_left hv]
    cases hm : c.mode with
    | suppliedOwner =>
      simp only [reduceCtorEq,ite_false]
      split
      · exact ⟨List.suffix_rfl,nofun,fun _ h => by cases h⟩
      · split <;> exact selected _ _ ⟨c.value,hv⟩ _
    | nativeOutputKey =>
      simp only [ite_true]
      obtain ⟨hs,hl⟩ := suffix t 8
      cases hr : readWords t 8 with
      | mk out r =>
        rw [hr] at hs hl
        cases out with
        | entropyError | exhausted => exact ⟨hs,nofun,fun _ h => by cases h⟩
        | returned xs =>
          have hz : r.length + 8 ≤ t.length := hl xs rfl
          obtain ⟨hu,hne,hout⟩ := selected (some (saltOf xs))
            (run poseidonPermutation (ownerKeyQ (saltOf xs))) ⟨c.value,hv⟩ r
          refine ⟨hu.trans hs,hne,fun y hy => ?_⟩
          obtain ⟨he,hc,hb⟩ := hout y hy
          exact ⟨he,hc,(show _ + 16 ≤ t.length by dsimp only; omega)⟩
  · rw [draw,dite_eq_right hv]
    exact ⟨List.suffix_rfl,nofun,fun _ h => by cases h⟩

#print axioms selected
#print axioms draw_valid
end AspisE2E.F2Average.Browser
