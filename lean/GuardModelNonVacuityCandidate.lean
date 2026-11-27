import GuardModelNonVacuityGeometry
import GuardModelWitnessMetadata
import TraceLayoutFixtureP

/-! A separated-query issued candidate on the accepted 810-row inactive
layout. Guard matrix ranks are not asserted. The off-cube shifts below are
explicit model data, not an attachment to a native shift implementation. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54
attribute [local instance] Classical.propDecidable Classical.decEq

def candidateAlpha (i : Fin 10) : QM31 :=
  ⟨⟨(3+7*i.val:Nat),(5+11*i.val:Nat)⟩,
   ⟨(7+13*i.val:Nat),(11+17*i.val:Nat)⟩⟩

def candidateShift (j : Fin 2) (_ : List QM31) : List QM31 :=
  List.ofFn (fun i : Fin 10 =>
    (⟨⟨(29+31*j.val+7*i.val:Nat),(37+41*j.val+11*i.val:Nat)⟩,
      ⟨(43+47*j.val+13*i.val:Nat),(53+59*j.val+17*i.val:Nat)⟩⟩ : QM31))

def candidateGamma : WideE := ⟨1,1⟩

def candidateTemplate : Public SourceChallenges :=
  { witnessTemplate with
    inactive := PTOP.TraceLayoutFixtureP.inactive (physicalRow 0)
    shift := candidateShift
    node := fun n => algebraMap M31 WideE (candidateLineNode n) }

def candidateChallenge : PVSim.Causal.PublicChallenges7 :=
  { witnessChallenge with
    alpha := List.ofFn (fun i : Fin 10 => qm31LimbEquiv.symm (candidateAlpha i))
    z0 := (qm31LimbEquiv.symm (candidateAlpha 0+37),
      qm31LimbEquiv.symm (candidateAlpha 1+41))
    z1 := (qm31LimbEquiv.symm (candidateAlpha 2+43),
      qm31LimbEquiv.symm (candidateAlpha 3+47))
    gamma := wideLimbEquiv.symm candidateGamma
    kappa := wideLimbEquiv.symm candidateGamma
    alpha0 := wideLimbEquiv.symm candidateGamma
    alpha1 := wideLimbEquiv.symm (candidateGamma+1)
    queries := List.ofFn (fun i : Fin 22 => 4*i.val) }

def candidateQueryPoint (n : Nat) : QM31 × QM31 :=
  if h : n/4<22 then
    (algebraMap M31 QM31 (candidateX ⟨n/4,h⟩),
     algebraMap M31 QM31 (candidateY ⟨n/4,h⟩))
  else (0,0)

def candidateFoldPoint (n : Nat) : WideE × WideE :=
  if h : n/4<22 then
    (algebraMap M31 WideE (candidateLX ⟨n/4,h⟩),
     algebraMap M31 WideE (candidateLY ⟨n/4,h⟩))
  else (0,0)

def candidateIssued := sourceIssued candidateTemplate qm31LimbEquiv wideLimbEquiv
  candidateQueryPoint candidateFoldPoint candidateChallenge

theorem candidate_query_lookup (i : Fin 22) :
    (List.ofFn (fun j : Fin 22 => 4*j.val)).getD i.val 0 = 4*i.val := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some]

theorem candidate_queries (i : Fin 22) : candidateIssued.queries i = 4*i.val :=
  candidate_query_lookup i

theorem candidate_cx (i : Fin 22) :
    candidateIssued.cx i = algebraMap M31 QM31 (candidateX i) := by
  change (candidateQueryPoint (candidateIssued.queries i)).1 = _
  rw [candidate_queries]
  simp only [candidateQueryPoint,show 4*i.val/4=i.val by omega,dif_pos i.isLt]

theorem candidate_cy (i : Fin 22) :
    candidateIssued.cy i = algebraMap M31 QM31 (candidateY i) := by
  change (candidateQueryPoint (candidateIssued.queries i)).2 = _
  rw [candidate_queries]
  simp only [candidateQueryPoint,show 4*i.val/4=i.val by omega,dif_pos i.isLt]

theorem candidate_lx (i : Fin 22) :
    candidateIssued.lx i = algebraMap M31 WideE (candidateLX i) := by
  change (candidateFoldPoint (candidateIssued.queries i)).1 = _
  rw [candidate_queries]
  simp only [candidateFoldPoint,show 4*i.val/4=i.val by omega,dif_pos i.isLt]

theorem candidate_ly (i : Fin 22) :
    candidateIssued.ly i = algebraMap M31 WideE (candidateLY i) := by
  change (candidateFoldPoint (candidateIssued.queries i)).2 = _
  rw [candidate_queries]
  simp only [candidateFoldPoint,show 4*i.val/4=i.val by omega,dif_pos i.isLt]

theorem candidate_emb_cx (i : Fin 22) :
    candidateIssued.embedding (candidateIssued.cx i) =
      algebraMap M31 WideE (candidateX i) := by
  change algebraMap QM31 WideE (candidateIssued.cx i) = _
  rw [candidate_cx]
  rfl

theorem candidate_emb_cy (i : Fin 22) :
    candidateIssued.embedding (candidateIssued.cy i) =
      algebraMap M31 WideE (candidateY i) := by
  change algebraMap QM31 WideE (candidateIssued.cy i) = _
  rw [candidate_cy]
  rfl

theorem candidate_gamma : candidateIssued.gamma = candidateGamma :=
  wideLimbEquiv.apply_symm_apply _
theorem candidate_kappa : candidateIssued.kappa = candidateGamma :=
  wideLimbEquiv.apply_symm_apply _
theorem candidate_alpha0 : candidateIssued.alpha0 = candidateGamma :=
  wideLimbEquiv.apply_symm_apply _

theorem candidate_NodeEmbedding (n : Nat) :
    candidateIssued.node n = algebraMap M31 WideE (candidateLineNode n) := rfl
theorem candidate_Embedding : candidateTemplate.embedding = algebraMap QM31 WideE := rfl

theorem candidate_pivot_excluded : physicalRow 0 ∉ candidateIssued.inactive := by
  intro h
  exact (Finset.mem_erase.mp h).1 rfl

theorem candidate_LastInactive : inactive candidateIssued 1023 := by
  change physicalRow 1023 ∈ insert (physicalRow 0)
    ((R0P.copyInactiveRows.image physicalRow).erase (physicalRow 0))
  rw [Finset.insert_erase PTOP.TraceLayoutFixtureP.zero_image]
  exact PTOP.TraceLayoutFixtureP.last_image

#print axioms candidate_queries
#print axioms candidate_emb_cx
#print axioms candidate_gamma
#print axioms candidate_LastInactive
end PTOP.GuardModel
