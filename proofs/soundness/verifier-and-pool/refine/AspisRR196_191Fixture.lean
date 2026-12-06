import AspisRR191Statement

/-! Round 196, item 2: the general campaign of round 191 with the per-call derivation
brought in line with the client. `N` honest calls, each with its own secret per-call
seed taken from the honest tape; between calls the adversary may issue any hash
queries and may depend on every earlier reply; then the final submission, read by the
terminal verifier. The honest code is round 168's published code with the call's base
leaf parametrised by the call index in its instance identifier only. The derivation
address of position `i` of call `a` is the private tag, the 32-byte position salt, the
call's seed and the pool binding: it carries no call counter, as the client's salt
derivation has none, so two derivation addresses coincide only for the same position
and the same seed (`deriveN_inj`). This is a NEW fixture; it is not claimed equal to
round 191's (which encoded the call index in one salt byte) nor to round 168's. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round196
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

/-! ### The adversary: queries and honest calls in any order. -/

/-- A campaign with `n` honest calls still to be made. Each reply (a hash answer
or an honest reply) is available to every later step. -/
inductive CampN : Nat → Type
  | submit : Program Bytes State Input → CampN 0
  | ask {n : Nat} : Bytes → (State → CampN n) → CampN n
  | call {n : Nat} : (Reply → CampN n) → CampN (n+1)

/-- As an adversary of the existing game; `k` is the index of the next honest
call (the number of calls already made). -/
def CampN.toAdv : {n : Nat} → Nat → CampN n → Adversary
  | _, _, .submit P => Round188.advOf P
  | _, k, .ask a f => .hash a (fun v => (f v).toAdv k)
  | _, k, .call f => .prove_h k (fun r => (f r).toAdv (k+1))

/-- A two-call campaign with the arbitrary continuation of rounds 188 to 190. -/
def CampN.afterTwo (post : Reply → Reply → Program Bytes State Input) : CampN 2 :=
  .call fun l => .call fun r => .submit (post l r)

theorem toAdv_afterTwo (post : Reply → Reply → Program Bytes State Input) :
    (CampN.afterTwo post).toAdv 0 = Round188.genAdv post := rfl

/-! ### The honest code for `N` calls. -/

/-- Call `a` has instance `(a, 0)`. No call counter enters the salt: the derivation
address of the real client carries none (the call is told apart only by its fresh
secret seed and, outside this model, the public mask nonce). -/
def baseN (a : Nat) : Leaf :=
  {Round155.fixedBase with instanceId := ⟨a,0⟩}

def deriveN (tape : Nat → State) (a i : Nat) : Bytes :=
  Round84.privateTag 6 ++ bytes (Round157.salt (baseN a) i) ++
    bytes (tape a) ++ bytes Round168.Fixed.poolBinding ++
    List.replicate (138 - (Round84.privateTag 6).length - 96) 0

theorem deriveN_frame (tape : Nat → State) (x : Public) (a i : Nat) :
    Round84.Frame x .tagged (deriveN tape a i) := by
  apply Round84.Frame.tagged 6
  norm_num [Round84.privateTag,Round84.privateTotal,bytes_length]

theorem deriveN_split (tape : Nat → State) (a i : Nat) :
    deriveN tape a i = (Round84.privateTag 6 ++ bytes (Round157.salt (baseN a) i)) ++
      (bytes (tape a) ++ (bytes Round168.Fixed.poolBinding ++
        List.replicate (138 - (Round84.privateTag 6).length - 96) 0)) := by
  simp only [deriveN, List.append_assoc]

/-- Two derivation addresses agree only for the same position and the same seed,
for EVERY tape and every pair of calls: nothing about the number of calls is
assumed. -/
theorem deriveN_inj (tape : Nat → State) (a b i j : Nat)
    (hi : i < 262144) (hj : j < 262144) (eq : deriveN tape a i = deriveN tape b j) :
    i = j ∧ tape a = tape b := by
  rw [deriveN_split, deriveN_split] at eq
  have hlen : (Round84.privateTag 6 ++ bytes (Round157.salt (baseN a) i)).length =
      (Round84.privateTag 6 ++ bytes (Round157.salt (baseN b) j)).length := by
    simp only [List.length_append, bytes_length]
  obtain ⟨h1, h2⟩ := List.append_inj eq hlen
  have hs : Round157.salt (baseN a) i = Round157.salt (baseN b) j :=
    ReadScope.bytes_injective (List.append_cancel_left h1)
  have hlen2 : (bytes (tape a)).length = (bytes (tape b)).length := by
    simp only [bytes_length]
  obtain ⟨h3, _⟩ := List.append_inj h2 hlen2
  exact ⟨Round157.salt_position _ _ i j (by omega) (by omega) hs, ReadScope.bytes_injective h3⟩

def inputsN (tape : Nat → State) (a : Nat) : List Bytes :=
  List.ofFn (fun i : Fin 262144 => deriveN tape a i.val)

def sampleN (tape : Nat → State) (a : Nat) (_ : Fin 1) : Program Bytes State Public :=
  bind (Round168.Fixed.readAll (inputsN tape a)) fun _ => Round155.sample Round155.fixedPublic a 0

theorem sampleN_eval (tape : Nat → State) (H : Bytes → State) (a : Nat) :
    eval H (sampleN tape a 0) =
      ((inputsN tape a).map (fun z => (z,H z)) ++ [([],H [])], Round155.fixedPublic) := by
  simp only [sampleN,eval_bind,Round168.Fixed.readAll_eval,Round155.sample,eval]

theorem sampleN_length (tape : Nat → State) (H : Bytes → State) (a : Nat) :
    (eval H (sampleN tape a 0)).1.length = 262144 + 1 := by
  rw [sampleN_eval]
  simp only [List.length_append,List.length_map,inputsN,List.length_ofFn,List.length_singleton]

/-- Salts are read from the shared table filled by the sampler. -/
def saltsN (tape : Nat → State) (h : History) (b : Leaf) (i : Nat) : State :=
  (h.table (deriveN tape b.instanceId.attempt i)).getD 0

def callCodeN (tape : Nat → State) (seed : Fin 1) (x : Public) (h : History) :=
  Round163Core.publishedCode (saltsN tape h) (baseN h.replies.length) seed x h

def callRunsN (tape : Nat → State) (x : Public) (h : History) :=
  Round163Core.publishedRuns (saltsN tape h) (baseN h.replies.length) x h

/-! ### The structural premises of the consumer, for every `N`. -/

theorem callN_provider (tape : Nat → State) :
    ChronologicalProviderFixed 1 (Round89.cellCount 18+75) (callCodeN tape) :=
  ⟨by omega,fun seed x h H =>
    (Round163Core.published_provider (saltsN tape h) (baseN h.replies.length)).2 seed x h H⟩

theorem callN_law (tape : Nat → State) :
    ConditionalTableLawFixed (Round47.simulator (callRunsN tape)) 1 (callCodeN tape) := by
  refine ⟨by omega,?_,?_⟩
  · intro x h
    simpa only [Round47.simulator,callRunsN] using
      (Round163Core.published_law (saltsN tape h) (baseN h.replies.length)).2.1 x h
  · intro x h f
    simpa only [Round47.simulator,callRunsN,callCodeN] using
      (Round163Core.published_law (saltsN tape h) (baseN h.replies.length)).2.2 x h f

theorem callN_sourceBudget (tape : Nat → State) : Round71.SourceOpeningBudget (callCodeN tape) :=
  fun seed x h H =>
    Round163Core.published_sourceBudget (saltsN tape h) (baseN h.replies.length) seed x h H

theorem callN_classified (tape : Nat → State) : Round89.HonestRunsClassified (callCodeN tape) := by
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro seed x h H
    exact (Round163Core.published_classified (saltsN tape h) (baseN h.replies.length)).1.1.1.1 seed x h H
  · intro seed x h H
    exact (Round163Core.published_classified (saltsN tape h) (baseN h.replies.length)).1.1.1.2 seed x h H
  · intro seed x h H
    exact (Round163Core.published_classified (saltsN tape h) (baseN h.replies.length)).1.1.2 seed x h H
  · intro seed x h H
    exact (Round163Core.published_classified (saltsN tape h) (baseN h.replies.length)).1.2 seed x h H
  · intro seed x h H i a v
    exact (Round163Core.published_classified (saltsN tape h) (baseN h.replies.length)).2 seed x h H i a v

/-! ### The experiment. -/

/-- `N` honest calls interleaved with the adversary's reads, then the terminal
verifier on the submitted input. -/
def genN {n : Nat} (tape : Nat → State) (C : CampN n) (D : LiteralByteProtocol.Decoder) :=
  VisitTrace.experiment D AspisR33.dV_aspisR33
    (VisitTrace.game (sampleN tape) (callCodeN tape) Round155.tape Round155.tape
      (C.toAdv 0) 0 [] [] 0 Round168.Fixed.initial)

/-- The adversary's read is the first entry of the log: an adversary that asks
before the first honest call reads before any honest segment. -/
theorem genN_ask_first {n : Nat} (tape : Nat → State) (a : Bytes) (f : State → CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ((run H (genN tape (.ask a f) D)).1).head? = some (a, H a) := by
  simp [genN, CampN.toAdv, VisitTrace.game, VisitTrace.experiment, run, seq]

theorem genN_ask_first_origin {n : Nat} (tape : Nat → State) (a : Bytes) (f : State → CampN n)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ((run H (genN tape (.ask a f) D)).2.2.1).head? = some VisitTrace.Origin.adversary := by
  simp [genN, CampN.toAdv, VisitTrace.game, VisitTrace.experiment, run, seq]

/-- Instance: the first derivation address of call 0 is `deriveN tape 0 0`, the
first read of that call's sampler. A tape-aware adversary that asks it first
reads that address before the sampler does. -/
theorem sampler_first_input (tape : Nat → State) :
    (inputsN tape 0).head? = some (deriveN tape 0 0) := by
  simp only [inputsN, List.head?_eq_getElem?, List.getElem?_ofFn]
  simp

#print axioms deriveN_frame
#print axioms deriveN_inj
#print axioms sampleN_eval
#print axioms sampleN_length
#print axioms callN_provider
#print axioms callN_law
#print axioms callN_sourceBudget
#print axioms callN_classified
#print axioms toAdv_afterTwo
#print axioms genN_ask_first
#print axioms genN_ask_first_origin
#print axioms sampler_first_input
end AspisRR.Round196
end
