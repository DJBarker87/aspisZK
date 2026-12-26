import Adaptive13
import keysproof.PrivacyTree
import keysproof.KeyTreeBound

noncomputable section
namespace V2.KeysProof.R13.Order
open V2.ZK V2.ZK3.Campaign.Seeded.Online
open scoped Classical
variable {D I V Y ι : Type} [Fintype ι]
  (H : Bytes → Bytes → B32) (dk : B32 → D) (own : D → D)
  (encode : D → Bytes) (l : ι → Bytes) {n r : Nat}

/-- Only the set of possible labels is fixed. Requests may repeat. -/
def allowed : Request D → Prop
  | .address i | .owner i => i.val < maxAddress → ∃ j, l j = iNkAddr ++ u32le i.val
  | .change s => ∃ j, l j = iNkChg ++ encode s
  | .viewing => True
  | .tag => ∃ j, l j = iTag

def covered : {a b : Nat} → Script D I V a b → Prop
  | _,_,.done _ => True
  | _,_,.ask _ k => ∀ x, covered (k x)
  | _,_,.pay _ k => ∀ x, covered (k x)
  | _,_,.derive q k => allowed encode l q ∧ ∀ x, covered (k x)

def lookup (z : Out ι) (b : Bytes) : B32 :=
  if h : ∃ j, l j = b then z.1 (Classical.choose h) else fun _ => 0

def reply (z : Out ι) : Request D → Reply D
  | .address i => .key (if i.val < maxAddress then
      some (dk (lookup l z (iNkAddr ++ u32le i.val))) else none)
  | .owner i => .key (if i.val < maxAddress then
      some (own (dk (lookup l z (iNkAddr ++ u32le i.val)))) else none)
  | .change s => .key (some (dk (lookup l z (iNkChg ++ encode s))))
  | .tag => .tag (lookup l z iTag)
  | .viewing => .pair (z.2 true,z.2 false)

theorem read (m : B32) (b : Bytes) (h : ∃ j, l j = b) :
    lookup l (branches H l (spendRoot H m)) b = exp H (prkS H (spendRoot H m)) b := by
  simp only [lookup, dite_eq_left h, branches, spendOut, Classical.choose_spec h]

theorem response (m : B32) (q : Request D) (ok : allowed encode l q) :
    model H dk own encode m q = reply dk own encode l (branches H l (spendRoot H m)) q := by
  cases q <;> simp only [allowed] at ok <;>
    simp only [model,reply,ownerAddr,nkSeedAddr,nkSeedChg,tagKey]
  · split <;> first | rfl | rw [read H l m _ (ok (by assumption))]
  · rw [read H l m _ ok]
  · split <;> first | rfl | rw [read H l m _ (ok (by assumption))]
  · rfl
  · rw [read H l m _ ok]

theorem order (m : B32) (s : Script D I V n r) (ok : covered encode l s) :
    compile (translated H dk own encode m) s =
      compile (reply dk own encode l (branches H l (spendRoot H m))) s := by
  rw [adaptive]
  induction s with
  | done => rfl
  | ask b k ih => exact congrArg (Wire.Client.ask b) (funext fun x => ih x (ok x))
  | pay i k ih => exact congrArg (Wire.Client.pay i) (funext fun x => ih x (ok x))
  | derive q k ih =>
    simp only [covered] at ok
    simp only [compile, response H dk own encode l m q ok.1]
    exact ih _ (ok.2 _)

variable [DecidableEq ι] {W : Cls} {t : Nat} {c : Fin 7 → Nat}

/-- The continuation can run the compiled client and disclose the split counts.
The cost of this continuation belongs to the test class. -/
theorem adaptiveTree (s : Script D I V n r) (ok : covered encode l s)
    (K : Wire.Client I V n r → PMF Y) (tests : Set (Y → PMF Bool))
    (hk : HkdfPrf W H) (inj : Function.Injective l) (cl : TreeClosure H l W t c)
    (paid : ∀ k ∈ tests,
      (fun z => (K (compile (reply dk own encode l z) s)).bind k) ∈ W t (Out ι)) :
    AdvLe tests ((uniformOfFintype B32).bind fun m => K (compile (translated H dk own encode m) s))
      ((idealLaw (ι := ι)).bind fun z => K (compile (reply dk own encode l z) s))
      (epsTree t c (Fintype.card ι)) := by
  have h := AdvLe.bind (fun z => K (compile (reply dk own encode l z) s))
    paid (tree_indist H l hk inj cl)
  rw [realLaw, PMF.bind_map] at h
  simp_rw [fun m => order H dk own encode l m s ok]
  exact h

#print axioms order
#print axioms adaptiveTree
end V2.KeysProof.R13.Order

namespace V2.KeysProof.R13
open V2.ZK
/-- A query may depend on any preceding answer. A repeated index reads
the same 24 bytes. The client has no operation for exporting the tag key. -/
inductive TagProgram (n : Nat) (V : Type)
  | done (v : PMF V)
  | read (i : Fin n) (next : (Fin 24 → Fin 256) → TagProgram n V)

variable {n : ℕ} {V : Type}

def runTags (table : Tags n) : TagProgram n V → PMF V
  | .done v => v
  | .read i next => runTags table (next (table i))

theorem adaptiveTags (hash : Bytes → Bytes → B32) (cm : Fin n → Bytes)
    (distinct : Function.Injective cm) (script : TagProgram n V)
    {W : Cls} {t : Nat} (hk : HkdfPrf W hash) (tests : Set (V → PMF Bool))
    (paid : ∀ k ∈ tests, (fun w => (runTags (trunc24 w) script).bind k) ∈ W t (Fin n → B32)) :
    AdvLe tests ((uniformOfFintype B32).bind fun tk =>
      runTags (fun i => tag24 hash tk (cm i)) script)
      ((uniformOfFintype (Tags n)).bind fun tags => runTags tags script)
      (epsPrf t n) := by
  have inj : Function.Injective (fun i => tagInfo (cm i)) :=
    fun _ _ e => distinct (tagInfo_inj e)
  have step := AdvLe.bind (T := tests) (fun w => runTags (trunc24 w) script)
    paid (hk.prfN (Fin n) _ inj t)
  rw [Fintype.card_fin, PMF.bind_map] at step
  rw [← uniform_trunc n, PMF.bind_map]
  exact step

#print axioms adaptiveTags
end V2.KeysProof.R13
