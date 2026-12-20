import F2AverageBrowserTape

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

/-- Typed noteKey after canonical parsing of the owner and salt. -/
abbrev Index := String × Key × Key × Nat
def index (ns : String) (input : Note) : Index :=
  (ns,input.owner,input.salt,input.value.val)
abbrev Cache := Index → Option Note

def put (m : Cache) (i : Index) (v : Option Note) : Cache :=
  fun k => if k = i then v else m k

structure Choice where
  input : Note
  recipient : Option Note
  change : Note

structure Prepared where
  result : Except (BrowserNotesFailure Error) Choice
  state : State
  cache : Cache

def withdraw (a : Account) (ns : String) (input : Note) (v : Nat)
    (m : Cache) (s : State) : Prepared :=
  let i := index ns input
  match m i with
  | some c =>
    if c.value.val = v then ⟨.ok ⟨input,none,c⟩,s,m⟩
    else fresh i
  | none => fresh i
where
  fresh (i : Index) : Prepared :=
    match generate a (browserSelfNote .change v) s with
    | (.error e,t) => ⟨.error (.generation e),t,m⟩
    | (.ok c,t) => ⟨.ok ⟨input,none,c⟩,t,put m i (some c)⟩

def settle (m : Cache) (ns : String) (input : Note) (confirmed : Bool) : Cache :=
  if confirmed then put m (index ns input) none else m

theorem hit (a : Account) (ns : String) (input c : Note) (v : Nat)
    (m : Cache) (s : State) (h : m (index ns input) = some c) (hv : c.value.val = v) :
    withdraw a ns input v m s = ⟨.ok ⟨input,none,c⟩,s,m⟩ := by
  simp only [withdraw,h,hv,ite_true]

theorem miss (a : Account) (ns : String) (input : Note) (v : Nat)
    (m : Cache) (s : State) (h : (m (index ns input)).map (fun c => c.value.val) ≠ some v) :
    withdraw a ns input v m s = withdraw.fresh a input v m s (index ns input) := by
  cases hm : m (index ns input) with
  | none => simp only [withdraw,hm]
  | some c =>
    have hn : c.value.val ≠ v := by simpa only [hm,Option.map_some,ne_eq,Option.some.injEq] using h
    simp only [withdraw,hm,ite_eq_right hn]

theorem other (m : Cache) (i k : Index) (v : Option Note) (h : k ≠ i) :
    put m i v k = m k := by rw [put,ite_eq_right h]

theorem ready (a : Account) (ns : String) (input : Note) (v : Nat)
    (m : Cache) (s : State) (y : Choice) (h : (withdraw a ns input v m s).result = .ok y) :
    let z := withdraw a ns input v m s
    y.input = input ∧ y.recipient = none ∧ y.change.value.val = v ∧
      z.cache (index ns input) = some y.change := by
  by_cases hm : (m (index ns input)).map (fun c => c.value.val) = some v
  · obtain ⟨c,hc,hv⟩ := Option.map_eq_some_iff.mp hm
    rw [hit a ns input c v m s hc hv] at h ⊢
    cases h
    exact ⟨rfl,rfl,hv,hc⟩
  · rw [miss a ns input v m s hm] at h ⊢
    unfold withdraw.fresh at h ⊢
    cases hg : generate a (browserSelfNote .change v) s with
    | mk out t =>
      rw [hg] at h
      cases out with
      | error => contradiction
      | ok c =>
        cases h
        exact ⟨rfl,rfl,(cost _ _ _ _ _ hg).1,by simp [put]⟩

theorem retry (a b : Account) (ns : String) (input next : Note) (v : Nat)
    (m : Cache) (s t : State) (y : Choice)
    (h : (withdraw a ns input v m s).result = .ok y)
    (hi : index ns next = index ns input) :
    let z := withdraw a ns input v m s
    withdraw b ns next v (settle z.cache ns input false) t =
      ⟨.ok ⟨next,none,y.change⟩,t,z.cache⟩ ∧
    settle z.cache ns input true (index ns next) = none := by
  intro z
  obtain ⟨_,_,hv,hc⟩ := ready a ns input v m s y h
  exact ⟨hit _ _ _ _ _ _ _ (by rw [hi]; exact hc) hv,by simp [settle,put,hi]⟩

#print axioms hit
#print axioms miss
#print axioms other
#print axioms ready
#print axioms retry
end AspisE2E.F2Average.Browser
