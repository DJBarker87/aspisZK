import ComposeFactor33P

noncomputable section
open Classical
namespace V1Close
open PVSim.Causal PVSim.Prelude
open PTOP.ComposeFactor33P
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 800000
attribute [local irreducible] preludeCode treeCode semanticCode

/-- Encoder equality is pointwise after supplying the witness; this does not
require equality of the private byte strings. No stream is reduced. -/
theorem material33_encoder_congr (a : Nat) (e0 e1 : Encoder480) (w0 w1 : Witness)
    (he : eraseEncoder e0 w0 = eraseEncoder e1 w1)
    (ctx : Context) (sec : Secrets) (st : Store) :
    material33 a e0 w0 ctx sec st = material33 a e1 w1 ctx sec st := by
  unfold material33
  rw [he]

theorem prelude33_encoder_congr (a : Nat) (e0 e1 : Encoder480) (w0 w1 : Witness)
    (he : eraseEncoder e0 w0 = eraseEncoder e1 w1)
    (x : Statement) (coins : Coins) (avail : Fin 16 → Bool) (st : Store) :
    prelude33 a x w0 coins e0 avail st = prelude33 a x w1 coins e1 avail st := by
  unfold prelude33
  cases getSecrets coins avail with
  | error os => rfl
  | ok sec =>
    apply congrArg (bind _)
    funext pv
    apply congrArg (bind _)
    funext bv
    cases reserve (answerAt pv 0) sec.nonce st with
    | none => rfl
    | some ns => simp only [material33_encoder_congr a e0 e1 w0 w1 he]

theorem preludeCode_encoder_congr (e0 e1 : Encoder480) (w0 w1 : Witness)
    (he : eraseEncoder e0 w0 = eraseEncoder e1 w1)
    (x : Statement) (coins : Coins) (avail : Fin 16 → Bool) (st : Store) :
    preludeCode x w0 coins e0 avail st = preludeCode x w1 coins e1 avail st := by
  have h := congrArg erase33 (prelude33_encoder_congr 0 e0 e1 w0 w1 he x coins avail st)
  simpa only [erase_prelude33] using h

def eraseDataWitness (d : AttemptData) : AttemptData := {d with witness := []}
def eraseMaterialWitness (m : Material4) : Material4 := {m with witness := []}

/-- Recovering a prefix changes only its retained witness field. All oracle
queries, decoded material and semantic results remain identical. -/
theorem prefixMaterial4_eraseWitness (d : AttemptData)
    (he : eraseEncoder d.encoder d.witness = eraseEncoder d.encoder [])
    (x : AspisRR.Public) (rs : List (Bytes × State))
    (helper : PVSim.Semantic.Helper) (pad : PVSim.Semantic.Padding)
    (enc : PVSim.Semantic.EncodeC2) (mask : PVSim.Semantic.MaskSum) :
    prefixMaterial4 (eraseDataWitness d) x rs helper pad enc mask =
      (prefixMaterial4 d x rs helper pad enc mask).map eraseMaterialWitness := by
  unfold prefixMaterial4
  simp only [eraseDataWitness]
  rw [← preludeCode_encoder_congr d.encoder d.encoder d.witness [] he]
  generalize hp : (AspisV8R19.MemoizedProgramLaw.eval (received rs)
    (preludeCode ⟨x,d.variant⟩ d.witness d.coins d.encoder d.available d.store)).2 = p
  cases p.outcome with
  | Rejected why => rfl
  | Accepted ready =>
    dsimp only
    split <;> rfl

theorem prefixRun7_eraseWitness (d : AttemptData)
    (he : eraseEncoder d.encoder d.witness = eraseEncoder d.encoder [])
    (x : AspisRR.Public) (rs : List (Bytes × State))
    (helper : PVSim.Semantic.Helper) (pad : PVSim.Semantic.Padding)
    (enc : PVSim.Semantic.EncodeC2) (mask : PVSim.Semantic.MaskSum) :
    prefixRun7 (eraseDataWitness d) x rs helper pad enc mask =
      prefixRun7 d x rs helper pad enc mask := by
  unfold prefixRun7
  simp only [eraseDataWitness]
  rw [← preludeCode_encoder_congr d.encoder d.encoder d.witness [] he]

#print axioms material33_encoder_congr
#print axioms prelude33_encoder_congr
#print axioms preludeCode_encoder_congr
#print axioms prefixMaterial4_eraseWitness
#print axioms prefixRun7_eraseWitness
end V1Close
