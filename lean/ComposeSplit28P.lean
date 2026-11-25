import ComposeArithmetic27P
/- Pass 36 pivot port of lean/ComposeSplit28.lean (sha256 fe4c8de59db55537): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Sixteenth pass. The algebraic role split is independent of chronological
positions. The obstruction below concerns a different, stronger assertion:
the first-touch-only reader does not have the unconditional law of the
CURRENT all-renew translation. Its smallest witness has two reads, one
address, and two possible answers. The actual salts code contains the same
repeated binding read. Off-Alias agreement does not discharge the existing
consumer's unconditional factor field.

No impossibility of a future occurrence-role or alias-aware consumer is
claimed. No global challenge or record attachment is asserted by this file.
-/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeSplit28P
variable (pivot : Fin 10 → Bool)
open PrivacyGame PrivacyGame.Chain CallLawPivot T1AssemblyPivot
open ComposeObligations26P ComposeArithmetic27P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim.Causal PVSim.Prelude
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- Coordinates, not an answer-dependent assignment of reads to coordinates.
The J indices can themselves be the disjoint sum of the two stream counters.
Unused coordinates remain in this entire product. -/
abbrev Role28 (IC IJ IR : Type) := Fin 8 × (IC ⊕ (IJ ⊕ IR))

/-- PC is deliberately absent: it is a separate call-level coordinate. -/
def role_split28 {Ans IC IJ IR : Type} :
    _root_.Equiv (Role28 IC IJ IR → Ans)
      (Fin 8 → AttemptTape26 (IC → Ans) (IJ → Ans) (IR → Ans)) where
  toFun u i := (fun c => u (i,.inl c),
    (fun j => u (i,.inr (.inl j))),fun r => u (i,.inr (.inr r)))
  invFun t := fun (i,r) => match r with
    | .inl c => (t i).1 c
    | .inr (.inl j) => (t i).2.1 j
    | .inr (.inr r) => (t i).2.2 r
  left_inv u := by
    funext r
    rcases r with ⟨i,c | (j | r)⟩ <;> rfl
  right_inv t := by
    funext i
    exact Prod.ext rfl (Prod.ext rfl rfl)

def role_pc_split28 {Ans PC IC IJ IR : Type} :
    _root_.Equiv (PC × (Role28 IC IJ IR → Ans))
      (PC × (Fin 8 → AttemptTape26 (IC → Ans) (IJ → Ans) (IR → Ans))) :=
  _root_.Equiv.prodCongr (_root_.Equiv.refl PC) role_split28

/-- The two stream products have their exact existing received-tape type. -/
def stream_split28 : _root_.Equiv ((Fin 42750 ⊕ Fin 8192) → State)
    (ComposeArithmetic18P.ReceivedTape18 42750 8192) where
  toFun u := (fun i => u (.inl i),fun i => u (.inr i))
  invFun u := Sum.elim u.1 u.2
  left_inv u := by funext i; cases i <;> rfl
  right_inv u := by cases u; rfl

/-- Exact replacement of just the split/factor interface. The law is
UNCONDITIONAL, including Alias. PC is averaged
separately, rather than silently packed into an attempt's TC/J/TR.
The records field still needs a corresponding-coordinate relation; neither
that relation nor a complete restated consumer is supplied by this block.
This statement block is not an instance for the 21 call. -/
structure RoleFactorFields28
    {W Addr Ans PC Pi TC J TR RT : Type}
    [Fintype Addr] [Fintype Ans] [Nonempty Ans] [Fintype PC]
    [Fintype TC] [Fintype J] [Fintype TR] [Fintype RT]
    {N : Nat} (S : Finset Addr)
    (family : W → PC → Tree Addr Ans (Publication Pi K) N)
    (valid : W → Prop)
    (attempt : W → (↥S → Ans) → AttemptTape26 TC J TR → Pi)
    (retry : (↥S → Ans) → Pi → Prop) where
  split : _root_.Equiv RT (Fin K → AttemptTape26 TC J TR)
  factor : ∀ w, valid w → ∀ sigma,
    SameLaw (uniform : Tape Ans PC N → ℚ)
      (fun z => (fresh S (family w z.1) (fun _ => none) z.2 sigma).output)
      (uniform : RT → ℚ)
      (fun t => call (attempt w sigma) (retry sigma) K (split t))

/-- Equality of output laws, rather than a pointwise tape equivalence, is
sufficient at the precise transport step of call_T1Approx26. No Alias or
other error is added to the expression. This lemma does NOT obtain that law
from an off-Alias equality. -/
theorem factor28 {X Y O : Type} [Fintype X] [Fintype Y] [Fintype O]
    (f : X → O) (g : Y → O) (pub : O → ℚ) (eps : ℚ)
    (law : SameLaw (uniform : X → ℚ) f (uniform : Y → ℚ) g)
    (near : Near (push (uniform : Y → ℚ) g) pub eps) :
    Near (push (uniform : X → ℚ) f) pub eps := by
  intro e
  have h := near e
  rw [push_event] at h ⊢
  rw [law_event law e]
  exact h

/-- The weaker statement block actually supported by first-touch sampling.
The none atom carries the Alias mass as well as killing its output. It must
be transported jointly; separate conditional distributions are insufficient.
This replaces the split/factor fields, not the numerical target. Unlike the
preceding block it does not assert the false unconditional fresh-output law.
It is a proposed consumer interface, not a constructed native instance. -/
structure OffAliasRoleFactorFields28
    {W Addr Ans PC Pi TC J TR RT : Type}
    [Fintype Addr] [Fintype Ans] [Nonempty Ans] [Fintype PC]
    [Fintype TC] [Fintype J] [Fintype TR] [Fintype RT]
    {N : Nat} (S : Finset Addr)
    (family : W → PC → Tree Addr Ans (Publication Pi K) N)
    (valid : W → Prop)
    (attempt : W → (↥S → Ans) → AttemptTape26 TC J TR → Pi)
    (retry : (↥S → Ans) → Pi → Prop) where
  split : _root_.Equiv RT (Fin K → AttemptTape26 TC J TR)
  roleAlias : W → (↥S → Ans) → PC × RT → Bool
  factor : ∀ w, valid w → ∀ sigma,
    SameLaw (uniform : Tape Ans PC N → ℚ)
      (fun z => let r := fresh S (family w z.1) (fun _ => none) z.2 sigma
        if r.aliased then none else some r.output)
      (uniform : (PC × RT) → ℚ)
      (fun z => if roleAlias w sigma z then none else
        some (call (attempt w sigma) (retry sigma) K (split z.2)))

/-- A killed joint law can be used with ONE bad-event charge, provided the
chain is replaced at its identical-until-bad step. This is the exact generic
replacement required; it is not the existing 26 chain. It neither proves
the concrete role law nor supplies source coordinates for a receipt. -/
theorem off_alias_bound28 {X Y O : Type} [Fintype X] [Fintype Y] [Fintype O]
    (w : X → ℚ) (v : Y → ℚ) (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (f : X → O) (g : Y → O) (bad : X → Prop) (badI : Y → Prop)
    (hit real : X → Prop) (observe : O → Prop)
    (law : SameLaw w (fun x => if bad x then none else some (f x))
      v (fun y => if badI y then none else some (g y)))
    (off : ∀ x, ¬(bad x ∨ hit x) → (real x ↔ observe (f x))) :
    |mass w real - mass v (fun y => observe (g y))| ≤
      mass w bad + mass w hit := by
  have goodLaw := law_event law (fun o : Option O => o.elim False observe)
  have preLaw := law_event law (fun o : Option O => o = none)
  have normalize {Z : Type} (a : Z → O) (b : Z → Prop) :
      (fun x => (if b x then (none : Option O) else some (a x)).elim False observe) =
        (fun x => observe (a x) ∧ ¬b x) := by
    funext x
    by_cases hb : b x <;> simp [hb]
  have good : mass w (fun x => observe (f x) ∧ ¬bad x) =
      mass v (fun y => observe (g y) ∧ ¬badI y) := by
    rw [normalize f bad,normalize g badI] at goodLaw
    exact goodLaw
  have pre : mass w bad = mass v badI := by
    simpa only [ite_eq_iff,Option.some_ne_none,not_true_eq_false,and_false,
      and_true,or_false] using preLaw
  have h := identical_until_bad w v hw hv real (fun x => observe (f x))
    (fun y => observe (g y)) (fun x => bad x ∨ hit x) bad badI off good pre
  have hb : mass w (fun x => (bad x ∨ hit x) ∨ bad x) =
      mass w (fun x => bad x ∨ hit x) := by
    congr 1
    funext x
    exact propext (by tauto)
  rw [hb] at h
  exact h.trans (mass_union w hw bad hit)

/-- Numerical target for the corrected killed-law interface. The three
event bounds and the final ideal-law approximation remain explicit premises.
This records the unchanged expression, not a concrete privacy conclusion. -/
theorem off_alias_numeric28 {X Y O : Type} [Fintype X] [Fintype Y] [Fintype O]
    (w : X → ℚ) (v : Y → ℚ) (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (f : X → O) (g : Y → O) (bad : X → Prop) (badI : Y → Prop)
    (hit real : X → Prop) (observe : O → Prop)
    (law : SameLaw w (fun x => if bad x then none else some (f x))
      v (fun y => if badI y then none else some (g y)))
    (off : ∀ x, ¬(bad x ∨ hit x) → (real x ↔ observe (f x)))
    (P M Q1 Q2 N V : Nat) (eps baseline : ℚ)
    (aliasBound : mass w bad ≤ (P:ℚ)/M)
    (hitBound : mass w hit ≤ (Q1:ℚ)*N/M + (Q2:ℚ)*N*V/M)
    (approx : |mass v (fun y => observe (g y)) - baseline| ≤ K*eps) :
    |mass w real - baseline| ≤
      (P:ℚ)/M + (Q1:ℚ)*N/M + (Q2:ℚ)*N*V/M + K*eps := by
  have h := off_alias_bound28 w v hw hv f g bad badI hit real observe law off
  calc
    _ ≤ |mass w real - mass v (fun y => observe (g y))| +
        |mass v (fun y => observe (g y)) - baseline| := abs_sub_le _ _ _
    _ ≤ mass w bad + mass w hit + K*eps := add_le_add h approx
    _ ≤ _ := by linarith

section SmallestWitness

/-- The smallest repeated-read program. Its output can also be read as the
two answer entries in a chronological receipt. -/
def repeated28 {Ans : Type} : Tree Unit Ans (Ans × Ans) 2 :=
  .ask .renew () fun a => .ask .renew () fun b => .done (a,b)

def position28 {Ans : Type} [Fintype Ans] [Nonempty Ans]
    (u : Fin 2 → Ans) : Ans × Ans :=
  (fresh (∅ : Finset Unit) repeated28 (fun _ => none) u (fun _ => Classical.choice inferInstance)).output

/-- One first touch of the sole address supplies exactly one role answer. -/
def firstTouch28 {Ans : Type} (u : Unit → Ans) : Ans × Ans := (u (),u ())

def two_coordinates28 (Ans : Type) : _root_.Equiv (Fin 2 → Ans) (Ans × Ans) where
  toFun u := (u 0,u 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv u := by funext i; fin_cases i <;> rfl
  right_inv p := by cases p; rfl

theorem position_output28 {Ans : Type} [Fintype Ans] [Nonempty Ans]
    (u : Fin 2 → Ans) : position28 u = (u 0,u 1) := rfl

theorem repeated_alias28 {Ans : Type} [Fintype Ans] [Nonempty Ans]
    (u : Fin 2 → Ans) :
    (fresh (∅ : Finset Unit) repeated28 (fun _ => none) u (fun _ => Classical.choice inferInstance)).aliased = true := by
  simp [repeated28,fresh]

/-- Any first-touch-only reindexing fails pointwise on unequal answers;
the failure is independent of its method of filling untouched coordinates. -/
theorem no_first_touch_alignment28 {Ans : Type} [Fintype Ans] [Nonempty Ans]
    (u : Fin 2 → Ans) (unequal : u 0 ≠ u 1) (roles : Unit → Ans) :
    position28 u ≠ firstTouch28 roles := by
  intro h
  have a := congrArg Prod.fst h
  have b := congrArg Prod.snd h
  exact unequal (a.trans b.symm)

/-- Explicit receipt witness over the native State carrier. No native
arithmetic, encoding law or successful full-call fixture is assumed. -/
theorem native_state_witness28 :
    ∃ u : Fin 2 → State, ∀ r : Unit → State, position28 u ≠ firstTouch28 r := by
  let u : Fin 2 → State := fun i => if i = 0 then (fun _ => 0) else (fun _ => 1)
  refine ⟨u,fun r => no_first_touch_alignment28 u ?_ r⟩
  intro h
  have hi := congrFun h (0 : Fin 32)
  have hn : (0 : Fin 256) ≠ 1 := by intro h; have := congrArg Fin.val h; omega
  exact hn (by simpa [u] using hi)

/-- Exact masses on the minimal two-answer alphabet. The enumeration is four
Boolean tapes only, not a native State enumeration or evaluation proof. -/
theorem position_diagonal_mass28 :
    mass (uniform : (Fin 2 → Bool) → ℚ)
      (fun u => (position28 u).1 = (position28 u).2) = 1/2 := by
  rw [mass_uniform_average]
  simp only [position_output28]
  calc
    _ = average (fun p : Bool × Bool => if p.1 = p.2 then (1:ℚ) else 0) :=
      by
        have h := average_equiv (two_coordinates28 Bool)
          (fun p : Bool × Bool => if p.1 = p.2 then (1:ℚ) else 0)
        rw [← h]
        apply congrArg average
        funext u
        dsimp only [two_coordinates28,Equiv.coe_fn_mk]
        by_cases he : u 0 = u 1 <;> simp [position_output28,two_coordinates28,he]
    _ = 1/2 := by
      unfold average
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]
      norm_num


theorem first_touch_diagonal_mass28 :
    mass (uniform : (Unit → Bool) → ℚ)
      (fun r => (firstTouch28 r).1 = (firstTouch28 r).2) = 1 := by
  rw [mass_uniform_average]
  simp only [firstTouch28,ite_true]
  exact average_const 1

/-- The output-law factor needed by 26 is false for the first-touch reader.
In particular replacing Equiv by SameLaw alone does not repair the join. -/
theorem first_touch_factor_false28 :
    ¬SameLaw (uniform : (Fin 2 → Bool) → ℚ) position28
      (uniform : (Unit → Bool) → ℚ) firstTouch28 := by
  intro law
  have h := law_event law (fun p : Bool × Bool => p.1 = p.2)
  rw [position_diagonal_mass28,first_touch_diagonal_mass28] at h
  linarith

/-- Equality after killing Alias can hold while the required factor law is
false. The good subdistribution here is empty, so no conditioning argument
or loss-free full-law transport can extract the missing information. -/
theorem off_alias_is_insufficient28 :
    SameLaw (uniform : (Fin 2 → Bool) → ℚ)
      (fun _ => (none : Option (Bool × Bool)))
      (uniform : (Unit → Bool) → ℚ) (fun _ => (none : Option (Bool × Bool))) ∧
    ¬SameLaw (uniform : (Fin 2 → Bool) → ℚ) position28
      (uniform : (Unit → Bool) → ℚ) firstTouch28 := by
  refine ⟨?_,first_touch_factor_false28⟩
  intro z
  rw [mass_uniform_average,mass_uniform_average]
  simp only [average_const]

/-- One read cannot distinguish fresh renew from its first-touch role.
Together with the preceding two-read witness this establishes minimality
in reads; one answer value likewise cannot give unequal receipts. -/
theorem one_read28 {Ans : Type} [Fintype Ans] [Nonempty Ans] (u : Fin 1 → Ans) :
    (fresh (∅ : Finset Unit)
      (.ask .renew () (fun a => .done a) : Tree Unit Ans Ans 1)
      (fun _ => none) u (fun _ => Classical.choice inferInstance)).output = u 0 := rfl

end SmallestWitness

section ActualSource

/-- A literal prefix of saltsCode: binding, salt, binding. The binding
address is repeated regardless of either received answer. Both its role
and that repetition are determined before its next answer is drawn. -/
theorem salt_binding_prefix28 (c : Context) (seed : State) (tag : Fin 256)
    (i j : Nat) (rest : List Nat) :
    ∃ k : State → State → State → Program Bytes State (List State × PVSim.Prelude.Trace),
      saltsCode c seed tag (i::j::rest) =
        .ask (bindingFrame c).address (fun b =>
          .ask (ExtraFrame.salt b c.nonce tag i seed).address (fun s =>
            .ask (bindingFrame c).address (k b s))) := by
  simp only [saltsCode,askAll,answerAt,List.getElem?_cons_zero,Option.getD_some,
    AspisV8R19.OracleProgramOps.bind]
  exact ⟨_,rfl⟩

/-- The native materialCode invokes precisely this salt builder, twice,
after it has already read bindingFrame c for the D seed. This is not a
synthetic callback added to the client. -/
theorem actual_salt_list_prefix28 :
    List.range (2^18) = 0 :: 1 :: List.range' 2 (2^18-2) := by
  rw [List.range_eq_range']
  rw [show 2^18 = (2^18-2)+1+1 by omega]
  simp only [List.range'_succ]
  congr 2

/-- Even allowing an arbitrary intervening salt address, three renew reads
with binding first and third are always Alias when binding is not shared.
This is exactly the address prefix in salt_binding_prefix28. The middle
address may itself alias; that cannot remove the flag. -/
theorem binding_prefix_alias28 {Addr Ans : Type} [Fintype Addr] [Fintype Ans] [Nonempty Ans]
    (S : Finset Addr) (binding : Addr) (salt : Ans → Addr) (not_shared : binding ∉ S)
    (u : Fin 3 → Ans) (sigma : ↥S → Ans) :
    (fresh S
      (.ask .renew binding (fun b => .ask .renew (salt b) (fun _ =>
        .ask .renew binding (fun _ => .done ()))) : Tree Addr Ans Unit 3)
      (fun _ => none) u sigma).aliased = true := by
  simp only [fresh]
  by_cases hs : salt (u 0) ∈ S
  · have he : binding ≠ salt (u 0) := by intro he; exact not_shared (he ▸ hs)
    simp [not_shared,hs,he,Function.update_apply]
  · by_cases he : salt (u 0) = binding
    · simp [not_shared,hs,he,Function.update_apply]
    · simp [not_shared,hs,he,Ne.symm he,Function.update_apply]

/-- The same obstruction in the actual program evaluator, with any incoming
cache, any continuation depth and any observation. This is an unavoidable
repeat, not a probability estimate about accidentally equal hashes. -/
theorem salt_source_alias28 {Addr Z : Type} [Fintype Addr]
    (S : Finset Addr) (encode : Bytes → Addr) (c : Context)
    (seed : State) (tag : Fin 256) (i j : Nat) (rest : List Nat)
    (observe : (List State × PVSim.Prelude.Trace) → Z) (cut : Z)
    (n : Nat) (cache : Cache Addr State) (u : Fin (n+3) → State)
    (sigma : ↥S → State) (not_shared : encode (bindingFrame c).address ∉ S) :
    (ComposeP.tapeEval S encode (fun _ => .renew) observe cut (n+3)
      (saltsCode c seed tag (i::j::rest)) cache u sigma).aliased = true := by
  obtain ⟨k,hk⟩ := salt_binding_prefix28 c seed tag i j rest
  rw [hk]
  simp only [ComposeP.tapeEval]
  let b := u 0
  let salt := encode (ExtraFrame.salt b c.nonce tag i seed).address
  by_cases hs : salt ∈ S
  · have he : encode (bindingFrame c).address ≠ salt := by
      intro he
      exact not_shared (he ▸ hs)
    simp [not_shared,b,salt,hs,he,Function.update_apply]
  · by_cases he : salt = encode (bindingFrame c).address
    · simp [not_shared,b,salt,hs,he,Function.update_apply]
    · simp [not_shared,b,salt,hs,he,Ne.symm he,Function.update_apply]

/-- There is no real-shaped publishing salt prefix off Alias for a
nonshared binding under the CURRENT translation policy. Applying a records
theorem on this domain would therefore provide no publishing instance. -/
theorem salt_source_off_Alias_empty28 {Addr Z : Type} [Fintype Addr]
    (S : Finset Addr) (encode : Bytes → Addr) (c : Context)
    (seed : State) (tag : Fin 256) (i j : Nat) (rest : List Nat)
    (observe : (List State × PVSim.Prelude.Trace) → Z) (cut : Z)
    (n : Nat) (cache : Cache Addr State) (u : Fin (n+3) → State)
    (sigma : ↥S → State) (not_shared : encode (bindingFrame c).address ∉ S) :
    (ComposeP.tapeEval S encode (fun _ => .renew) observe cut (n+3)
      (saltsCode c seed tag (i::j::rest)) cache u sigma).aliased ≠ false := by
  rw [salt_source_alias28 S encode c seed tag i j rest observe cut n cache u sigma not_shared]
  exact Bool.noConfusion

end ActualSource

/- Stop boundary.
role_split28 is an algebraic split of a specified role carrier, not a
source-alignment theorem. factor28 shows the exact unconditional law transport
that would suffice for 26 without changing P/M + Q1*N/M + Q2*N*V/M + K*eps.
first_touch_factor_false28 refutes deriving that law from the proposed
first-touch-only interpretation of the current all-renew translation.
salt_binding_prefix28 exhibits the repeated read in the actual source.

This does NOT refute the requested off-Alias reindexing. The false statement
is its unconditional use in the existing consumer. The corrected killed-law
field is OffAliasRoleFactorFields28; off_alias_bound28 establishes the generic
one-charge replacement, without normalizing the surviving distribution.
It is not a source-attached instance or a complete replacement privacy chain.
Alternatively, retaining renew-occurrence coordinates, including deliberate
repeated bindings, would require a different source alignment theorem.
No second Alias charge is inserted and no numerical target is changed.

cOf28, issued28 and records_value_instance28 are not declared: declaring them
as global-coordinate results here would hide this undischarged source join.
The actual received-coordinate native_instance27 is reused unchanged. Its
public-shape, representation, per-run resource and native transcription
premises are neither removed nor repackaged as a new assumption in this file.
-/

#print axioms role_split28
#print axioms role_pc_split28
#print axioms stream_split28
#print axioms RoleFactorFields28
#print axioms factor28
#print axioms OffAliasRoleFactorFields28
#print axioms off_alias_bound28
#print axioms off_alias_numeric28
#print axioms position_output28
#print axioms repeated_alias28
#print axioms no_first_touch_alignment28
#print axioms two_coordinates28
#print axioms native_state_witness28
#print axioms position_diagonal_mass28
#print axioms first_touch_diagonal_mass28
#print axioms first_touch_factor_false28
#print axioms off_alias_is_insufficient28
#print axioms one_read28
#print axioms salt_binding_prefix28
#print axioms actual_salt_list_prefix28
#print axioms binding_prefix_alias28
#print axioms salt_source_alias28
#print axioms salt_source_off_Alias_empty28
end PTOP.ComposeSplit28P
end
