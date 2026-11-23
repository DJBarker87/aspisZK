import AspisRR208Forest

/-! Round 209, item 1 (first part): definitions and bookkeeping for the reply of a call.

`postR tape hx root` is the program that, from the root of the tree of a call, makes the reads
of the published code after the tree (the chained build from the root, the challenge, the
two opened leaf addresses) and returns the published reply `some (proofInput x root)`. Round 201's
`postN` takes the whole log of the tree as well; `AspisRR209Reply` shows that, for the log and
root of an actual evaluation of the honest tree, the two have the same evaluation. This file
holds `GenTree` (a tree view that is such an evaluation), the lengths of the addresses of a
tree log (514 and 65 bytes, never the 138 bytes of a derivation address) and
`saltsN_histAdd`: adding a tree log to a history leaves the salts and the call index of the
history unchanged.
No restriction on what the adversary submits or queries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round209
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round178 AspisRR.Round179 Round176.HashTree AspisRR.Round186
open AspisRR.Round191 AspisRR.Round195 AspisRR.Round196 AspisRR.Round197 AspisRR.Round198
open AspisRR.Round199 AspisRR.Round201 AspisRR.Round202 AspisRR.Round203 AspisRR.Round207
attribute [local instance] Classical.propDecidable

/-- The reads of the published code after the tree, as a function of the root alone. -/
def postR (tape : Nat → State) (hx : History) (root : State) : Program Bytes State Reply :=
  bind (Round87.capture (Round77.buildProgram Round155.fixedPublic root Round87.payload 71))
    fun chain => .ask (Fixed.challengeInput chain.2) fun _ =>
      .ask (Round163Core.indexedAddress (saltsN tape hx) (baseN hx.replies.length) 0) fun _ =>
      .ask (Round163Core.indexedAddress (saltsN tape hx) (baseN hx.replies.length) 1) fun _ =>
        .done (some (Round155.proofInput Round155.fixedPublic root))

/-- A tree view of the honest tree of a call with salts `σ` and base leaf `b`: the log and
root of its evaluation on some oracle. -/
def GenTree (σ : Leaf → Nat → State) (b : Leaf) (tr : List (Bytes × State) × State) : Prop :=
  ∃ K0 : Bytes → State, tr = (Round163Core.indexedLog σ b K0 18 0,
    Round163Core.indexedValue σ b K0 18 0)

theorem foldl_put_other (t : Table Bytes State) (L : List (Bytes × State)) (k : Bytes)
    (h : ∀ e ∈ L, e.1 ≠ k) :
    L.foldl (fun tab av => put tab av.1 av.2) t k = t k := by
  induction L generalizing t with
  | nil => rfl
  | cons e L ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun e' he' => h e' (List.mem_cons_of_mem _ he'))]
    have : e.1 ≠ k := h e List.mem_cons_self
    simp only [put, if_neg (Ne.symm this)]

theorem indexedAddress_length (σ : Leaf → Nat → State) (b : Leaf) (i : Nat) :
    (Round163Core.indexedAddress σ b i).length = 514 := by
  rw [indexedAddress_LA]
  exact LA_length _

theorem indexedLog_length (σ : Leaf → Nat → State) (b : Leaf) (K : Bytes → State) :
    ∀ (n i : Nat), ∀ e ∈ Round163Core.indexedLog σ b K n i, e.1.length = 514 ∨ e.1.length = 65
  | 0, i, e, he => by
    simp only [Round163Core.indexedLog, List.mem_singleton] at he
    subst he
    exact Or.inl (indexedAddress_length σ b i)
  | n + 1, i, e, he => by
    simp only [Round163Core.indexedLog, List.mem_append, List.mem_singleton] at he
    rcases he with (he | he) | he
    · exact indexedLog_length σ b K n (2 * i) e he
    · exact indexedLog_length σ b K n (2 * i + 1) e he
    · subst he
      exact Or.inr (nodeAddress_length _ _)

theorem deriveN_length (tape : Nat → State) (a i : Nat) : (deriveN tape a i).length = 138 := by
  norm_num [deriveN, Round84.privateTag, bytes_length]

theorem saltsN_histAdd (tape : Nat → State) (hx : History) (L : List (Bytes × State))
    (hL : ∀ e ∈ L, e.1.length ≠ 138) :
    saltsN tape (histAdd hx L) = saltsN tape hx := by
  funext b i
  simp only [saltsN, histAdd]
  rw [foldl_put_other _ L _ (fun e he heq => hL e he (by rw [heq]; exact deriveN_length _ _ _))]

theorem histAdd_replies (hx : History) (L : List (Bytes × State)) :
    (histAdd hx L).replies = hx.replies := rfl

#print axioms saltsN_histAdd
end AspisRR.Round209
end
