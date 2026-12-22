import Encode8
noncomputable section
namespace V2.Coupling.R3.Cert
open Sound Sound.RO Sound.RO.Exchange MultiRho3 ZK3 ZK3.Concrete ZK3.Honest
open ZK3.Campaign.Seeded ZK3.Hybrid.Lazy ZK3.Campaign.Seeded.Online Wire Wire.Joint ProverRefine2
open Forest.Derivation.Extended Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

local notation "e₀" => Cost2.v2EquivF_comp
variable (a : Online.Input) (t : IOP.Witness M) (act : ActiveFn)
def req : Request := ⟨a.bytes,realArith e₀ a t act⟩
variable (w : Coins) (H : MultiRho3.Hash) (l : Log) (i : Fin 8)
local notation "C" => (req a t act)
local notation "x" => (replies l i)

def observation (d : Observer.Expansion) (u : Prefix) :=
  let p := points e₀ (challenges u)
  let v := jointVec e₀ d (act (X d) (copyCh e₀ u))
  (unrestricted p).mulVecLin (batchRest p v + batchBase (mixers e₀ u) (freeMap (X d) + t))

def payload (u : Prefix) (v : Dependence.Y) (n : ℕ) :=
  let z := challenges u
  let p := points e₀ z
  if n = 0 then pack (claims p z e₀ u v 0) ++ pack (claims p z e₀ u v 1)
  else mix u v (n-1)

local notation "v₀" => (observation t act (w.expansion i) x)
attribute [local irreducible] freeMap unrestricted Concrete.blocks Trial.pointsOf
  realArith challenges time Online.next

theorem wordPair (n : ℕ) (hn : n ≤ 6) :
    Online.words C w l i (49+n) 20 = payload x v₀ n := by
  have eq (k : ℕ) :
      (C).arithmetic.body (w.expansion i) x (49+n) k =
        Wire.limb k (wide (points e₀ (challenges x)) (challenges x) e₀ x v₀ (49+n) (k/10)) := by
    simp only [req,realArith,ite_eq_right (show ¬49+n ≤ 30 by omega),observation]
  simp only [Online.words,eq]
  cases n with
  | zero =>
    rw [pair (fun j => wide _ _ _ _ _ _ j)]
    simp only [wide,payload,Nat.add_zero,show (49 : ℕ) ≠ 32 by decide,show (49 : ℕ) ≠ 33 by decide,
      show (49 : ℕ) ≠ 34 by decide,ite_false,ite_true]
  | succ k =>
    rw [payload,ite_eq_right (Nat.succ_ne_zero _),Nat.succ_sub_one,
      show 49+k.succ = 50+k by omega]
    exact frames _ _ _

def prior (u : Prefix) (n : ℕ) := u (Fin.ofNat 245 (223+3*n))
def digestAt (u : Prefix) (n : ℕ) := u (Fin.ofNat 245 (224+3*n))
def coin (u : Prefix) (n : ℕ) := u (Fin.ofNat 245 (225+3*n))
def absorbKey (u : Prefix) (n : ℕ) (m : Bytes) :=
  octets (prior u n) ++ [0,(160+(49+n)).toUInt8] ++ le32 80 ++ m

variable (ok : ValidPayment a t act)
  (hist : ∀ j, ∃ u : Log, (∀ b, time b < time j → u b = l b) ∧
    l j = (Online.next e₀ (req a t act) w u j).map (fun b => (b,H b)))
  (hl : live e₀ w l i) (win : verdict e₀ l i = .inr (some (challenges (replies l i))))

include hist hl win in
theorem earlier (m : Fin 245) (on : ∀ s, operation s m.val ≠ .skip) :
    ∃ u : Log, (∀ k : Fin 245, k.val < m.val → replies u i k = x k) ∧
      l (readAt i m) = (Online.transcript e₀ C w u i m).map (fun b => (b,H b)) := by
  obtain ⟨u,h,eq⟩ := hist (readAt i m)
  have yes := Joint.stable e₀ w u l (readAt i m) h
    ⟨needed_of_won e₀ w l i hl win m.val,fun _ => on _⟩
  refine ⟨u,fun k hk => ?_,eq.trans ?_⟩
  · exact congrArg (fun r : Option (Bytes × Digest) => (r.map Prod.snd).getD 0)
      (h _ (priorRead i k (readAt i m) (.inr ⟨rfl,hk⟩)))
  · rw [readAt,Online.next,ite_eq_left (show needed e₀ w u i m.val from yes.1)]

private theorem past (u : Log) (m : Fin 245) (j : ℕ)
    (prev : ∀ k : Fin 245, k.val < m.val → replies u i k = x k)
    (hj : j < m.val) (h : ∀ s, parentAt s m.val = j) (nz : m.val ≠ 0) :
    (if h : m.val = 0 then root u i 0 else
      replies u i ⟨parentAt (stops e₀ (replies u i)) m.val,(backwards _ _ h).trans m.isLt⟩) =
    x (Fin.ofNat 245 j) := by
  rw [dite_eq_right nz,prev _ (backwards _ _ nz)]
  exact congrArg _ (Fin.ext ((h _).trans (Nat.mod_eq_of_lt (hj.trans m.isLt)).symm))

include hist hl win ok in
theorem absorb (n : ℕ) (hn : n ≤ 6) :
    let b := absorbKey x n (payload x v₀ n)
    l (readAt i (Fin.ofNat 245 (224+3*n))) = some (b,H b) := by
  intro b
  let m := Fin.ofNat 245 (224+3*n)
  have mv : m.val = 224+3*n := Nat.mod_eq_of_lt (by omega)
  have op : ∀ s, operation s m.val = .absorb (49+n) := by
    intro s
    rw [mv]; interval_cases n <;> rfl
  have par : ∀ s, parentAt s m.val = 223+3*n := by
    intro s
    rw [mv]; interval_cases n <;> rfl
  have sh : Exchange.shape (49+n) = some ([],80) := by interval_cases n <;> rfl
  obtain ⟨u,hp,h⟩ := earlier a t act w H l i hist hl win m (fun s => by rw [op]; nofun)
  have old := past l i u m _ hp (by rw [mv]; omega : 223+3*n < m.val) par (by omega)
  have ready := needed_of_won e₀ w l i hl win 224
  have changeWords : Online.words C w u i (49+n) 20 = Online.words C w l i (49+n) 20 := by
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext k
    have loc : m.val = locateRow (49+n) ∧ 49+n ≤ 55 := by
      rw [mv]; interval_cases n <;> decide
    have eq := realArith_body_causal e₀ a t act ok (w.expansion i) sh loc
      ⟨by omega,by omega⟩ (fun j hj _ => hp j hj)
      (fun _ => ready.2.2.1 (by decide)) (fun _ => ready.2.2.2.1 (by decide)) k.val
      (by rw [ite_eq_right (show 49+n ≠ 33 by omega)]; exact k.isLt)
    exact congrArg (fun z : M => le32 z.val) eq
  rw [h]
  unfold Online.transcript
  dsimp only
  rw [old,op]
  dsimp only
  rw [sh]
  simp only [Option.map_some,Online.body,ite_eq_right (show 49+n ≠ 4 by omega),
    ite_eq_right (show 49+n ≠ 31 by omega),ite_eq_right (show 49+n ≠ 33 by omega),
    show 80/4 = 20 from rfl,changeWords,wordPair a t act w l i n hn,List.append_nil]
  rfl

include hist hl win in
theorem child (n : ℕ) (hn : n ≤ 6) (j : ℕ) (hj : j = 1 ∨ j = 2) :
    let b := octets (digestAt x n) ++ [j.toUInt8]
    l (readAt i (Fin.ofNat 245 (224+3*n+j))) = some (b,H b) := by
  intro b
  let m := Fin.ofNat 245 (224+3*n+j)
  have mv : m.val = 224+3*n+j := Nat.mod_eq_of_lt (by omega)
  have op : ∀ s, operation s m.val = .readAt [j.toUInt8] := by
    intro s
    rw [mv]; rcases hj with rfl|rfl <;> interval_cases n <;> rfl
  have par : ∀ s, parentAt s m.val = 224+3*n := by
    intro s
    rw [mv]; rcases hj with rfl|rfl <;> interval_cases n <;> rfl
  obtain ⟨u,hp,h⟩ := earlier a t act w H l i hist hl win m (fun s => by rw [op]; nofun)
  have old := past l i u m _ hp (by omega : 224+3*n < m.val) par (by omega)
  rw [h]
  unfold Online.transcript
  dsimp only
  rw [old,op]
  rfl

def reads (O : MultiRho3.Hash) (u : Prefix) (v : Dependence.Y) :=
  ∀ n ≤ 6, O (absorbKey u n (payload u v n)) = digestAt u n ∧
    O (octets (digestAt u n) ++ [1]) = coin u n ∧
    O (octets (digestAt u n) ++ [2]) = prior u (n+1)

include hist hl win ok in
theorem schedule : reads H x v₀ := by
  intro n hn
  have ans (j : Fin 245) (b : Bytes) (eq : l (readAt i j) = some (b,H b)) :
      H b = x j := by rw [replies,answer,← readAt,eq]; rfl
  have a0 := ans _ _ (absorb a t act w H l i ok hist hl win n hn)
  have a1 := ans _ _ (child a t act w H l i hist hl win n hn 1 (.inl rfl))
  have a2 := ans _ _ (child a t act w H l i hist hl win n hn 2 (.inr rfl))
  rw [show 224+3*n+1 = 225+3*n by omega] at a1
  rw [show 224+3*n+2 = 223+3*(n+1) by omega] at a2
  exact ⟨a0,a1,a2⟩

include hist hl win ok in
theorem recorded (k : ℕ) (hk : k < 6) :
    Wire.frame l i (227+3*k) 38 = mix x v₀ k := by
  have h := absorb a t act w H l i ok hist hl win (k+1) hk
  dsimp only [readAt] at h
  rw [show 224+3*(k+1) = 227+3*k by omega] at h
  have len : (octets (prior x (k+1)) ++ [0,(160+(49+(k+1))).toUInt8] ++ le32 80).length = 38 := by
    simp only [List.length_append,octets,List.length_ofFn,le32,List.length_cons,List.length_nil]
  rw [Wire.frame,Wire.keyAt,h]
  simp only [Option.map_some,Option.getD_some,absorbKey,payload,Nat.succ_ne_zero,ite_false,
    Nat.succ_sub_one]
  rw [← len,List.drop_left]

#print axioms schedule
#print axioms recorded
#print axioms wordPair
#print axioms earlier
#print axioms absorb
end V2.Coupling.R3.Cert
