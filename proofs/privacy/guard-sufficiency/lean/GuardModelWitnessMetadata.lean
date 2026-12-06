import GuardModelNonVacuityCore

/-! A witness for the five PUBLIC-RECORD hypotheses only. It is explicitly
not a witness for the two guards: the repeated-query, zero-gamma challenge
below is rejected by guard4Fixed. No non-vacuity of the instance implication
is claimed from this partial witness. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.ProtocolRecords
attribute [local instance] Classical.propDecidable Classical.decEq
set_option synthInstance.maxSize 4096

def witnessLineNode (n : Nat) : M31 :=
  (![witnessLX,-witnessLX,-witnessLY,witnessLY] : Fin 4 → M31)
    ⟨n % 4, Nat.mod_lt _ (by decide)⟩

def witnessTemplate : Public SourceChallenges where
  order := PTOP.TracePhysP.coefficientChart
  first := sourceFirst
  inactive := {physicalRow 1023}
  alpha := fun _ => 0
  shift := fun _ x => x
  zx := fun _ => 0
  zy := fun _ => 0
  embedding := algebraMap QM31 WideE
  gamma := 0
  kappa := 0
  alpha0 := 0
  alpha1 := 0
  node := fun n => algebraMap M31 WideE (witnessLineNode n)
  queries := fun _ => 0
  cx := fun _ => 0
  cy := fun _ => 0
  lx := fun _ => 0
  ly := fun _ => 0
  nodes := sourceNodes
  w := fun _ _ => 0
  challenge := ⟨0,0,0,fun _ => 0,0⟩
  eta := 0

def witnessChallenge : PVSim.Causal.PublicChallenges7 :=
  ⟨fun _ => 0,fun _ => 0,[],[],(fun _ => 0,fun _ => 0),
    (fun _ => 0,fun _ => 0),fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,[],fun _ => 0⟩

def witnessQueryPoint : Nat → QM31 × QM31 := fun _ =>
  (algebraMap M31 QM31 witnessX,algebraMap M31 QM31 witnessY)
def witnessFoldPoint : Nat → WideE × WideE := fun _ =>
  (algebraMap M31 WideE witnessLX,algebraMap M31 WideE witnessLY)
def witnessIssued := sourceIssued witnessTemplate qm31LimbEquiv wideLimbEquiv
  witnessQueryPoint witnessFoldPoint witnessChallenge

theorem witness_NodeEmbedding (n : Nat) :
    witnessIssued.node n = algebraMap M31 WideE (witnessLineNode n) := rfl

theorem witness_Embedding : witnessTemplate.embedding = algebraMap QM31 WideE := rfl

theorem witness_LastInactive : inactive witnessIssued 1023 :=
  Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

theorem witness_queries (i : Fin 22) : witnessIssued.queries i = 0 := by
  change ([] : List Nat).getD i.val 0 = 0
  simp only [List.getD_nil]
theorem witness_lx (i : Fin 22) : witnessIssued.lx i = algebraMap M31 WideE witnessLX := rfl
theorem witness_ly (i : Fin 22) : witnessIssued.ly i = algebraMap M31 WideE witnessLY := rfl
theorem witness_emb_cx (i : Fin 22) :
    witnessIssued.embedding (witnessIssued.cx i) = algebraMap M31 WideE witnessX := rfl
theorem witness_emb_cy (i : Fin 22) :
    witnessIssued.embedding (witnessIssued.cy i) = algebraMap M31 WideE witnessY := rfl
theorem witness_cx (i : Fin 22) : witnessIssued.cx i = algebraMap M31 QM31 witnessX := rfl
theorem witness_cy (i : Fin 22) : witnessIssued.cy i = algebraMap M31 QM31 witnessY := rfl
theorem witness_nodes : witnessIssued.nodes = sourceNodes := rfl
theorem witness_gamma : witnessIssued.gamma = 0 := rfl
#print axioms witness_queries
#print axioms witness_emb_cx
#print axioms witness_gamma
end PTOP.GuardModel
