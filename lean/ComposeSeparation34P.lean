import ComposeFactor33P
/- Pass 36 pivot port of lean/ComposeSeparation34.lean (sha256 a41326f02fb5f3a2): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! Address-separation diagnostic at the 21 interface. The unrestricted C2
encoder admits a five-byte payload. Its leaf can equal an empty semantic
absorb while the salt and chaining state are DIFFERENT whole answers.
This is a constructor / reached semantic-suffix obstruction, not a
counterexample for the fixed-width instance23 encoder or the privacy bound.
No factor or independent-coordinate records theorem is asserted. -/
noncomputable section
open Classical
namespace PTOP.ComposeSeparation34P
variable (pivot : Fin 10 → Bool)
open PrivacyGame PrivacyGame.Chain
open ComposeCollision30P ComposeMemo29P ComposeFactor33P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

theorem leaf_length34 (tag : Fin 256) (p : Bytes) (s : State) :
    (saltedLeafAddress tag p s).length = p.length + 34 := by
  simp [saltedLeafAddress,AspisR1.BinMerkle32Leaf.leafInput,bytes_length]

theorem parent_length34 (l r : State) : (nodeAddress l r).length = 66 := by
  simp [nodeAddress,bytes_length]

theorem empty_semantic_length34 (s : State) :
    (semanticAbsorbAddress s 0 0 []).length = 39 := by
  simp [semanticAbsorbAddress,AspisR1.RawTranscriptFrameBytes.absorb,
    AspisR1.RawTranscriptFrameBytes.lengthBytes,bytes_length]

/-- Fixed-width C2 prevents the particular overlap below. This additional
width fact is absent from EncodeC221; it must be attached for instance23. -/
theorem c2_width_excludes_empty34 (p : Bytes) (salt state : State)
    (width : p.length = 128) :
    saltedLeafAddress 0xf1 p salt ≠ semanticAbsorbAddress state 0 0 [] := by
  intro eq
  have h := congrArg List.length eq
  rw [leaf_length34,empty_semantic_length34,width] at h
  omega

/-- The overlap needs exactly five payload bytes; no shorter C2 payload
can equal this smallest semantic frame. -/
theorem overlap_payload_length34 (p : Bytes) (salt state : State)
    (eq : saltedLeafAddress 0xf1 p salt = semanticAbsorbAddress state 0 0 []) :
    p.length = 5 := by
  have h := congrArg List.length eq
  rw [leaf_length34,empty_semantic_length34] at h
  omega

/-- Different tree tags DO separate leaves, even with unrestricted payloads.
Parents have no tree tag and must instead be compared through their children. -/
theorem leaf_tag_separation34 (t u : Fin 256) (p q : Bytes) (s v : State)
    (different : t ≠ u) : saltedLeafAddress t p s ≠ saltedLeafAddress u q v := by
  intro eq
  have h := congrArg (fun a : Bytes => a[1]?) eq
  simp only [saltedLeafAddress,AspisR1.BinMerkle32Leaf.leafInput,
    List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at h
  exact different h

/-- A parent equality determines BOTH unchanged child answers. No tree,
level, index, or retry-counter separator is present in this constructor. -/
theorem parent_operands34 (l r l' r' : State) :
    nodeAddress l r = nodeAddress l' r' ↔ l = l' ∧ r = r' := by
  constructor
  · intro eq
    have h : bytes l ++ (0xFF :: bytes r) = bytes l' ++ (0xFF :: bytes r') := List.cons.inj eq |>.2
    have left := congrArg (List.take 32) h
    have right := congrArg (List.drop 32) h
    have bl (s : State) : (bytes s).length = 32 := bytes_length s
    have tk (s : State) : (bytes s).take 32 = bytes s := by rw [← bl s,List.take_length]
    have dr (s : State) : (bytes s).drop 32 = [] := by rw [← bl s,List.drop_length]
    simp only [List.take_append,bl,Nat.sub_self,List.take_zero,List.append_nil,
      tk] at left
    simp only [List.drop_append,bl,Nat.sub_self,List.drop_zero,
      List.nil_append,dr] at right
    exact ⟨AspisRR.ReadScope.bytes_injective left,AspisRR.ReadScope.bytes_injective (List.cons.inj right |>.2)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

/-- A chaining state begins with the leaf domain/tag, then zeros. -/
def before34 : State := fun i => if i.val = 0 then 0x10 else if i.val = 1 then 0xf1 else 0

/-- The leaf salt is the LAST 32 bytes of the semantic absorb address,
rather than the chaining state. Its byte26 is the row-0 marker 0xa0. -/
def salt34 : State := fun i => if i.val = 26 then 0xa0 else 0

def payload34 : Bytes := [0,0,0,0,0]

theorem whole_operands_differ34 : before34 ≠ salt34 := by
  intro eq
  have h := congrFun eq (0 : Fin 32)
  norm_num [before34,salt34] at h

/-- Small fixed byte words only; no source tree, stream, or field arithmetic
is reduced by this proof. Domain tags do not separate these two constructors
because the semantic domain occurs AFTER its arbitrary 32-byte state. -/
theorem address_overlap34 :
    saltedLeafAddress 0xf1 payload34 salt34 =
      semanticAbsorbAddress before34 0 0 [] := by
  rfl

/-- The generic constructor claim needed by an unrestricted block-separation
argument is false even with unequal whole operands. -/
theorem unequal_whole_separation_false34 :
    ¬ (∀ (p : Bytes) (salt state : State), salt ≠ state →
      saltedLeafAddress 0xf1 p salt ≠ semanticAbsorbAddress state 0 0 []) := by
  intro h
  exact h payload34 salt34 before34 whole_operands_differ34.symm address_overlap34

/-- A legal 21 encoder, with no oracle, address, salt, or state argument. -/
def shortC234 : EncodeC221 := fun _ _ _ => payload34

theorem short_encoder_legal34 (r : Ready21) (hs : List Semantic.Q) (i : Nat) :
    (shortC234 r hs i).length = 5 := rfl

/-- Actual source addresses in their actual source order: the semantic row-0
absorb is read before the first C2 leaf. This uses the full height18 C2 code,
through its symbolic leaf-slot theorem; no smaller replacement tree is used. -/
theorem actual_c2_first_overlap34 (x : AspisRR.Public) (H : Hash)
    (d : PModel.Input) (payload : d.payload 0 = payload34)
    (salt : d.salt 0 = salt34) :
    (eval H (c2Code3 x d 18)).1[0]? =
      some (semanticAbsorbAddress before34 0 0 [],
        H (semanticAbsorbAddress before34 0 0 [])) := by
  have h := c2_leaf_slot10 x H d 18 0 (by
    simp [PModel.width])
  simp only [PModel.leafWord,payload,salt] at h
  simpa only [AspisRR.Repaired.frameAddress,← address_overlap34,PModel.leafWord,
    Semantic.c2Hash,Semantic.c2Address,saltedLeafAddress,
    AspisR1.BinMerkle32Leaf.leafInput,ite_true] using h

/-- Every actual row-0 code, at this received state, reads that same address.
This is its initial source ask, not an inferred equal output. -/
theorem actual_row0_overlap34 (x : AspisRR.Public) (H : Hash) :
    (eval H (stepCode3 x before34 0 0 [])).1[0]? =
      some (saltedLeafAddress 0xf1 payload34 salt34,
        H (saltedLeafAddress 0xf1 payload34 salt34)) := by
  simp only [stepCode3,eval,List.getElem?_cons_zero,AspisRR.Repaired.frameAddress,← address_overlap34]

/-- The all-zero helper list passes the actual length and sum gates,
symbolically in its length. No 1024-cell reduction is used. -/
theorem sum_zero_replicate34 (n : Nat) :
    Semantic.sum (List.replicate n Semantic.zero) = Semantic.zero := by
  have addzero (a : Semantic.Q) : Semantic.add a Semantic.zero = a := by
    funext i
    simp [Semantic.add,Semantic.zero,Nat.mod_eq_of_lt (a i).isLt]
  have fold (n : Nat) (a : Semantic.Q) :
      (List.replicate n Semantic.zero).foldl Semantic.add a = a := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [List.replicate_succ,List.foldl_cons,addzero,ih]
  exact fold n Semantic.zero

/-- Source-compatible padding: all rows active, every padding cell zero. -/
def zeroPadding34 : Semantic.Padding := ⟨fun _ => true,fun _ => Semantic.zero⟩

theorem padding_zero34 :
    Semantic.applyPadding zeroPadding34 (List.replicate 1024 Semantic.zero) =
      .ok (List.replicate 1024 Semantic.zero) := by
  have az : Semantic.add Semantic.zero Semantic.zero = Semantic.zero := by
    funext i
    rfl
  have zz (n : Nat) : (List.replicate n Semantic.zero).zipWith Semantic.add
      (List.replicate n Semantic.zero) = List.replicate n Semantic.zero := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [List.replicate_succ,List.zipWith_cons_cons,az,ih]
  have mp : (List.finRange 1024).map (fun _ => Semantic.zero) =
      List.replicate 1024 Semantic.zero := by
    simp
  have fn (xs : List (Fin 1024)) :
      xs.filterMap (fun _ => (none : Option Semantic.Q)) = [] := by
    induction xs with
    | nil => rfl
    | cons i xs ih => simp only [List.filterMap_cons,ih]
  simp only [Semantic.applyPadding,zeroPadding34,List.length_replicate,
    ne_eq,not_true_eq_false,exists_const,ite_true,Semantic.sum]
  rw [mp,zz]
  simp only [fn,List.foldl_nil,not_true_eq_false,true_and,false_or,ite_false]

/-- A reached semantic block with legal constant callbacks. All six row0/1
reads are retained before the actual height18 C2 tree. The statement concerns
an actual semanticCode suffix, not an asserted complete guarded-call fixture. -/
theorem actual_semantic_hit34 (x : AspisRR.Public) (H : Hash) (a : Nat)
    (coins : Coins) (store : Store) (r : Ready) (salt : r.c2Salt 0 = salt34) :
    let p := semanticCode x a coins store r before34 []
      (fun _ _ => .ok (List.replicate 1024 Semantic.zero))
      (Semantic.applyPadding zeroPadding34)
      (fun _ _ _ => payload34) (fun _ _ => Semantic.zero)
    (eval H p).1[0]? =
        some (semanticAbsorbAddress before34 0 0 [],
          H (semanticAbsorbAddress before34 0 0 [])) ∧
    (eval H p).1[6]? =
        some (semanticAbsorbAddress before34 0 0 [],
          H (semanticAbsorbAddress before34 0 0 [])) := by
  dsimp only
  have hs := sum_zero_replicate34 1024
  simp only [semanticCode,eval_bind,padding_zero34,List.length_replicate,ne_eq,
    not_true_eq_false,ite_false,hs]
  have first := actual_row0_overlap34 x H
  have c2 := actual_c2_first_overlap34 x H
    (Semantic.c2Input a r (List.replicate 1024 Semantic.zero)
      (fun _ _ _ => payload34)) rfl (by simpa [Semantic.c2Input] using salt)
  have len (s : State) (row : Nat) :
      (eval H (stepCode3 x s row 0 [])).1.length = 3 := by
    simp only [stepCode3,eval,List.length_cons,List.length_nil]
  constructor
  · rw [List.getElem?_append_left (by rw [len]; omega)]
    simpa only [address_overlap34] using first
  · rw [List.getElem?_append_right (by rw [len]; omega),len]
    rw [List.getElem?_append_right (by rw [len]),len]
    simp only [Nat.reduceSub]
    rw [List.getElem?_append_left (by
      rcases List.getElem?_eq_some_iff.mp c2 with ⟨h,_⟩
      exact h)]
    exact c2

/-- Four-read operand projection: salt, chaining state, absorb, C2 leaf.
The middle squeeze/advance and intervening source reads are omitted here.
The last address is exactly the previous absorb, not a binding/pack replay.
All first-touch answers are distinct. This diagnostic does NOT assert that
the projection is an entire guarded21 execution. -/
def overlapTree34 : Tree (Fin 3) State (State × State) 4 :=
  .ask .cache 0 fun _ =>
  .ask .cache 1 fun _ =>
  .ask .cache 2 fun a =>
  .ask .cache 2 fun b =>
  .done (a,b)

def atom34 : Fin 4 → State := ![salt34,before34,(fun _ => 3),(fun _ => 4)]

def wholeKinds34 (_ : Fin 4 → State) : Fin 4 → Option WholeKind30 :=
  ![some .salt,some .transcriptState,some .transcriptState,some .digest]

theorem atom_injective34 : Function.Injective atom34 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    have h0 := congrFun h (0 : Fin 32)
    norm_num [atom34,salt34,before34] at h0

/-- Generic fact: an injective chronological tape excludes AnswerCollision30
on ANY execution, regardless of how the whole-operand classifier is chosen. -/
theorem injective_no_collision34 {Addr O : Type} [Fintype Addr]
    {n : Nat} (S : Finset Addr) (t : Tree Addr State O n) (sigma : ↥S → State)
    (kind : (Fin n → State) → Fin n → Option WholeKind30)
    (u : Fin n → State) (hu : Function.Injective u) :
    ¬ AnswerCollision30 S t sigma kind u := by
  rintro ⟨i,j,a,b,ki,kj,lt,ne,hi,hj,hki,hkj,same⟩
  exact (ne_of_lt lt) (hu same)

theorem off_collision_overlap34 :
    ¬ AnswerCollision30 (∅ : Finset (Fin 3)) overlapTree34
      (fun a => Finset.notMem_empty a.val a.property |>.elim) wholeKinds34 atom34 := by
  exact injective_no_collision34 _ _ _ _ _ atom_injective34

theorem overlap_cache34 :
    (fresh (∅ : Finset (Fin 3)) overlapTree34 (fun _ => none) atom34
      (fun a => Finset.notMem_empty a.val a.property |>.elim)).output =
      ((fun _ => 3 : State),(fun _ => 3 : State)) := by
  simp [overlapTree34,fresh,atom34,Fin.tail,Function.update]

/-- A decoder using the designated later independent role sees 4 while the
cache receives 3 in the projected witness. The obstruction is a byte-address
overlap, not equality of the salt and chaining-state whole answers. -/
theorem designated_role_fails34 :
    (fresh (∅ : Finset (Fin 3)) overlapTree34 (fun _ => none) atom34
      (fun a => Finset.notMem_empty a.val a.property |>.elim)).output.2 ≠ atom34 3 := by
  rw [overlap_cache34]
  intro eq
  have h := congrFun eq (0 : Fin 32)
  norm_num [atom34] at h

#print axioms before34
#print axioms salt34
#print axioms payload34
#print axioms shortC234
#print axioms overlapTree34
#print axioms atom34
#print axioms wholeKinds34
#print axioms leaf_length34
#print axioms parent_length34
#print axioms empty_semantic_length34
#print axioms c2_width_excludes_empty34
#print axioms overlap_payload_length34
#print axioms leaf_tag_separation34
#print axioms parent_operands34
#print axioms whole_operands_differ34
#print axioms address_overlap34
#print axioms unequal_whole_separation_false34
#print axioms short_encoder_legal34
#print axioms actual_c2_first_overlap34
#print axioms actual_row0_overlap34
#print axioms sum_zero_replicate34
#print axioms zeroPadding34
#print axioms padding_zero34
#print axioms actual_semantic_hit34
#print axioms atom_injective34
#print axioms injective_no_collision34
#print axioms off_collision_overlap34
#print axioms overlap_cache34
#print axioms designated_role_fails34
end PTOP.ComposeSeparation34P
end
