import Seeds
import nkwallet.join.LazyCoinsAndSetupNK

noncomputable section
namespace V2.MultiRho.NK
open PMF ZK Sound.RO Sound.RO.Exchange ZK.Hybrid ZK.Hybrid.Lazy
open ZK.Campaign ZK.Campaign.Deferred ZK.Campaign.Seeded ZK.Campaign.Seeded.Online
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000

open ProverRefine3.NK Wire
variable (e : Fin orderF ≃ Sound.F) (H : Hash) (c : Online.Request) (s : Digest)

def logOf (x : Coins) :=
  fill e c x H (8 * widthAttempt) Online.order.symm (fun _ => none)

def full := fromSeed e H c.publicInput (H (List.ofFn c.publicInput.bytes)) s

variable (bundle : Coins)

/-- Only attempts through i have real private hash inputs. For later attempts
even the validity flag is a constant. -/
def through (i : Fin 8) : Coins where
  expansion j := if j ≤ i then bundle.expansion j else fun _ => 0
  ok j := if j ≤ i then bundle.ok j else false
  salt t := if t.1 ≤ i then bundle.salt t else fun _ => 0

theorem agreePrefix (i : Fin 8) :
    CoinsAgreeUpto (through bundle i) bundle i.val ∧
    CoinsAgreeUpto bundle (through bundle i) i.val := by
  constructor <;> constructor
  all_goals
    first
    | intro j hj
      simp only [through,ite_eq_left (show j ≤ i from hj),and_self]
    | intro t u ht
      simp only [through,ite_eq_left (show t.1 ≤ i from ht)]

def stopped (x : Coins) (i : Fin 8) := StopsAt e x (logOf e H c x) i

/-- Testing the prefix alone suffices to detect the first terminal attempt. -/
theorem stopTest (i : Fin 8) :
    stopped e H c (through bundle i) i ↔ stopped e H c bundle i := by
  have move (x y : Coins) (ha : CoinsAgreeUpto x y i.val)
      (hx : stopped e H c x i) : stopped e H c y i := by
    have hl : logOf e H c x = logOf e H c y :=
      (fill_and_finish_indep_after_stop e c x y H i ha hx).1
    unfold stopped
    rw [← hl]
    constructor
    · intro j hj
      rw [← (ha.1 j (le_of_lt hj)).2]
      exact hx.1 j hj
    rw [← (ha.1 i le_rfl).2]
    exact hx.2
  exact ⟨move _ _ (agreePrefix bundle i).1,move _ _ (agreePrefix bundle i).2⟩

def resultOf (x : Coins) := finish e x (logOf e H c x)

/-- Seven retries remain at entry. Each test computes the prefix against the
same hash function. The final branch also includes eight consecutive rejections. -/
def visit : (fuel : ℕ) → fuel ≤ 7 → Outcome
  | 0,_ => resultOf e H c bundle
  | j+1,h =>
    let i : Fin 8 := ⟨7-(j+1),by omega⟩
    let x := through bundle i
    if stopped e H c x i then resultOf e H c x else visit j (by omega)

theorem visitEq (fuel : ℕ) (hf : fuel ≤ 7) :
    visit e H c bundle fuel hf = resultOf e H c bundle := by
  induction fuel with
  | zero => rfl
  | succ j ih =>
    rw [visit]
    split
    · rename_i hs
      exact (fill_and_finish_indep_after_stop e c _ _ H _ (agreePrefix bundle _).1 hs).2.1
    · exact ih _

variable {V I : Type} {n r : ℕ}

def seeded : {n r : ℕ} → Online.Calls V n r → (Fin n → Digest) → PMF V
  | _,_,.done v,_ => v
  | _,_,.ask k t,x => seeded (t (H k)) x
  | _,_,.pay b t,x => seeded (t (visit e H b (full e H b (x 0)) 7 le_rfl)) (Fin.tail x)

theorem fixedDrive (w : Coins) (k : Log → Game V n r) (m : ℕ) (p : Fin m → Event)
    (l : Log) :
    fixed H (drive e c w k m p l) = fixed H (k (fill e c w H m p l)) := by
  induction m generalizing l with
  | zero => rfl
  | succ m ih =>
    rw [drive,fixed,Online.fill]
    exact ih _ _

theorem castFixed {j : ℕ} (eq : r = j) (t : Game V n j) :
    fixed H ((congrArg (Game V n) eq).mpr t) = fixed H t := by subst j; rfl

theorem fixedAsk (k : Bytes) (t : Digest → Online.Calls V n r) :
    fixed H (Online.compile e (.ask k t)) = fixed H (Online.compile e (t (H k))) := by
  rw [Online.compile]
  exact castFixed H (show Online.charge n (r+1) = Online.charge n r + 1 by unfold Online.charge; omega)
    (.ask k fun z => Online.compile e (t z))

theorem fixedPay (t : Outcome → Online.Calls V n r) :
    fixed H (Online.compile e (.pay c t)) =
    (uniformOfFintype Digest).bind fun z =>
      fixed H (Online.compile e (t (visit e H c (full e H c z) 7 le_rfl))) := by
  rw [Online.compile]
  refine (castFixed H (single n r) _).trans ?_
  rw [fixed,fixed]
  simp only [seedOnly,Online.issue,fixedDrive,visitEq]
  rw [Deferred.replace rootSlot]
  apply congrArg (PMF.bind _)
  funext z
  simp only [Function.update_self,bind_const]
  rfl

theorem fixedSeeded (t : Online.Calls V n r) :
    fixed H (Online.compile e t) =
      (uniformOfFintype (Fin n → Digest)).bind (seeded e H t) := by
  induction t with
  | done v => simp only [Online.compile,fixed,seeded,bind_const]
  | ask k t ih =>
    rw [fixedAsk,ih]
    rfl
  | @pay n r b t ih =>
    rw [fixedPay,Hybrid.Lazy.split (Fin.consEquiv (fun _ : Fin (n+1) => Digest)).symm]
    apply congrArg (PMF.bind _)
    funext z
    simp only [Equiv.symm_symm,Fin.consEquiv,Equiv.coe_fn_mk,seeded,Fin.cons_zero,Fin.tail_cons]
    exact ih _

variable (family : I → PublicPayment) (w : ∀ i, Online.Witness (statement (family i)))
  (t : Client I V n r)

def calls := instantiate (statement ∘ family) w (client t)
def keys := Wire.domain e family w t
abbrev Randomness (R : Finset Bytes) (n : ℕ) := Table R × (Fin n → Digest)

/-- A joint law, so that marginal uniformity alone cannot justify a campaign. -/
def CSPRNGUniform {R : Finset Bytes} (law : PMF (Randomness R n)) : Prop :=
  law = (uniformOfFintype (Table R)).bind fun u =>
    (uniformOfFintype (Fin n → Digest)).bind fun x => PMF.pure (u,x)

def campaignFrom (law : PMF (Randomness (keys e family w t) n)) :=
  law.bind fun z => seeded e (Deferred.oracle _ start z.1) (calls family w t) z.2

theorem campaignEq (law : PMF (Randomness (keys e family w t) n))
    (entropy : CSPRNGUniform law) :
    campaignFrom e family w t law = Wire.real e family w t := by
  unfold campaignFrom
  rw [entropy]
  simp only [PMF.bind_bind,PMF.pure_bind]
  have eq := shared (keys e family w t) (Online.compile e (calls family w t))
    (fun _ h => Finset.mem_union_right _ h) (a := 0) Fin.elim0 start
    (by intro k; simp [start,Seen])
  simp only [fixedSeeded] at eq
  exact eq

#print axioms stopTest
#print axioms visitEq
#print axioms campaignEq
end V2.MultiRho.NK
