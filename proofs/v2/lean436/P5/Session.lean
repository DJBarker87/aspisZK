import P5.Lazy

noncomputable section
namespace V2.ZK.Hybrid.Lazy
open scoped Classical
open PMF

variable {U n m a q : ℕ} {K S V B Z : Type}

/-- Entries retained by the simulator can include public answers to
private computations. An exposed child need not expose its own children. -/
structure Session (K S V : Type) (U n q : ℕ) where
  hide : Fin n → Bool
  saved : Visible n U → Cache K U
  start : Visible n U → S
  ask : S → K
  update : S → Fin U → S
  finish : S → PMF V
  abort : PMF V

variable (h : History K U a) (g : Program K U m)
  (s : Session K S V U n q)

def visible (x : Labels n U) : Visible n U :=
  fun i => if s.hide i then none else some (x i)

def retained (v : Visible n U) (k : K) :=
  (s.saved v k).getD (h.base k)

def walk (H : K → Fin U) (r : S) : ℕ → S
  | 0 => r
  | j+1 => let t := walk H r j
           s.update t (H (s.ask t))

def query (v : Visible n U) (j : Fin q) :=
  s.ask (walk s (retained h s v) (s.start v) j.val)

def erased (x : Labels n U) :=
  s.finish (walk s (retained h s (visible s x)) (s.start (visible s x)) q)

def programmed (x : Labels n U) :=
  if ∃ j, s.saved (visible s x) (h.prior j) ≠ none then s.abort else erased h s x

/-- The split reorders fresh words into algebraic blocks and independent
labels. Recompute the observation from the actual answers on a cache hit. -/
structure Circuit (K S V B Z : Type) (U n m q : ℕ) extends Program K U m where
  split : Labels m U ≃ B × Labels n U
  observe : B → Z
  publicView : Z → Session K S V U n q
  start : Labels m U → S

variable (c : Circuit K S V B Z U n m q) (b : B)
local notation "p" => c.toProgram
local notation "r" => c.publicView (c.observe b)
local notation "t" => fun x => c.split.symm (b,x)

/-- The distinguished field of a key may be at a different offset for
each slot. Several calls may use the same seed with different counters. -/
structure Wiring : Type where
  pin : Fin m → Fin n
  field : Fin m → K → Fin U
  separate : ∀ x : Labels n U, Function.Injective x → ∀ i j k,
    c.input i (t x) = some k → c.input j (t x) = some k → i = j
  protects : ∀ x : Labels n U, ∀ i k, c.input i (t x) = some k → field i k = x (pin i)
  start : ∀ x, c.start (t x) = (r).start (visible r x)
  publicEntry : ∀ x, ∀ k y, (r).saved (visible r x) k = some y →
    ∃ i, c.input i (t x) = some k ∧ (t x) i = y
  hidden : ∀ x i k, c.input i (t x) = some k → (r).saved (visible r x) k = none →
    (r).hide (pin i)

variable [NeZero U]

def execute (w : Labels m U) : PMF V :=
  let z := run h p w m
  let obs := c.publicView (c.observe (c.split z.1).1)
  obs.finish (walk obs (fun k => (z.2 k).getD (h.base k)) (c.start z.1) q)

def independent (x : Labels n U) :=
  if Fresh h p (t x) then
    (r).finish (walk r (lookup h p (t x)) ((r).start (visible r x)) q)
  else (r).abort

abbrev Risk (n m a q : ℕ) := (Fin n × Fin n) ⊕ (Fin m × (Fin a ⊕ Fin q))
def risk (d : Wiring c b) (e : Risk n m a q) (x : Labels n U) : Prop :=
  match e with
  | .inl (i,j) => i ≠ j ∧ x i = x j
  | .inr (i,.inl j) => x (d.pin i) = d.field i (h.prior j)
  | .inr (i,.inr j) => (r).hide (d.pin i) ∧
      x (d.pin i) = d.field i (query h r (visible r x) j)

theorem rare (d : Wiring c b) (e : Risk n m a q) :
    avg (uniformOfFintype (Labels n U)) (fun x => if risk h c b d e x then 1 else 0)
      ≤ 1 / (U : ℝ) := by
  rcases e with ⟨i,j⟩|⟨i,j|j⟩
  · by_cases he : i = j
    · simp [risk,he,avg]
    exact guess i (fun x => x j) (fun _ _ eq => eq j (Ne.symm he)) _ (fun _ hx => hx.2)
  · exact guess (d.pin i) (fun _ => d.field i (h.prior j)) (fun _ _ _ => rfl) _ (fun _ hx => hx)
  · by_cases hi : (r).hide (d.pin i)
    · refine guess (d.pin i) (fun x => d.field i (query h r (visible r x) j))
        ?_ _ (fun _ hx => hx.2)
      intro x y he
      have eq : visible r x = visible r y := by
        funext l
        by_cases hl : l = d.pin i
        · subst l; simp [visible,hi]
        · simp [visible,he l hl]
      rw [eq]
    · simp [risk,hi,avg]

theorem agreement (d : Wiring c b) (x : Labels n U) (clean : ∀ e, ¬risk h c b d e x) :
    execute h c (t x) = independent h c b x ∧
    independent h c b x = erased h r x ∧ erased h r x = programmed h r x := by
  have ok : Fresh h p (t x) := by
    refine ⟨d.separate x (fun i j he => Classical.byContradiction fun ne => clean (.inl (i,j)) ⟨ne,he⟩),?_⟩
    intro i j he
    exact clean (.inr (i,.inl j)) (d.protects x i _ he).symm
  have eq (j : ℕ) (hj : j ≤ q) :
      walk r (lookup h p (t x)) ((r).start (visible r x)) j =
        walk r (retained h r (visible r x)) ((r).start (visible r x)) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [walk,walk,ih (by omega)]
      let k := query h r (visible r x) ⟨j,hj⟩
      have same : lookup h p (t x) k = retained h r (visible r x) k := by
        unfold retained lookup
        cases he : (r).saved (visible r x) k with
        | some y =>
          obtain ⟨i,hi,hy⟩ := d.publicEntry x k y he
          split
          · rename_i u
            rw [ok.1 _ i _ u.choose_spec hi,hy]; rfl
          · rename_i u
            exact (u ⟨i,hi⟩).elim
        | none =>
          split
          · rename_i u
            obtain ⟨i,hi⟩ := u
            exact (clean (.inr (i,.inr ⟨j,hj⟩))
              ⟨d.hidden x i k hi he,(d.protects x i k hi).symm⟩).elim
          · rfl
      exact congrArg ((r).update _) same
  have free : ¬∃ j, (r).saved (visible r x) (h.prior j) ≠ none := by
    rintro ⟨j,hj⟩
    obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp hj
    obtain ⟨i,hi,_⟩ := d.publicEntry x _ y hy
    exact ok.2 i j hi
  rw [independent,if_pos ok,programmed,if_neg free]
  refine ⟨?_,congrArg (r).finish (eq q le_rfl),rfl⟩
  obtain ⟨ans,table⟩ := replay h p (t x) ok
  simp only [execute,ans,table,Equiv.apply_symm_apply,d.start]

def cost (n m a q : ℕ) := n*n + m*(a+q)

theorem compare (d : Wiring c b) :
    let ε := cost n m a q / (U : ℝ)
    Close (experiment fun x => execute h c (t x)) (experiment (independent h c b)) ε ∧
    Close (experiment fun x => execute h c (t x)) (experiment (erased h r)) ε ∧
    Close (experiment (erased h r)) (experiment (programmed h r)) ε := by
  have card : Fintype.card (Risk n m a q) = cost n m a q := by simp [Risk,cost]
  dsimp only
  rw [← card]
  have ok := agreement h c b d
  exact ⟨sites _ _ _ _ (fun x hx => (ok x hx).1) (rare h c b d),
    sites _ _ _ _ (fun x hx => (ok x hx).1.trans (ok x hx).2.1) (rare h c b d),
    sites _ _ _ _ (fun x hx => (ok x hx).2.2) (rare h c b d)⟩

#print axioms rare
#print axioms agreement
#print axioms compare
end V2.ZK.Hybrid.Lazy
