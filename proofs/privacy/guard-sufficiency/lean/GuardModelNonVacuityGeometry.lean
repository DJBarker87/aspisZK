import GuardModelNonVacuityScalars
import GuardModelSourceIssued

/-! Public geometry for the separated 22-query scalar candidate. The orbit
and scalar certificates are consumed symbolically, without a guard claim. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.ProtocolRecords

def candidateLineNode (n : Nat) : M31 :=
  if h : n/4 < 22 then
    (![candidateLX ⟨n/4,h⟩,-candidateLX ⟨n/4,h⟩,
      -candidateLY ⟨n/4,h⟩,candidateLY ⟨n/4,h⟩] : Fin 4 → M31)
      ⟨n%4,Nat.mod_lt _ (by decide)⟩
  else 0

theorem candidate_node_orbit (i : Fin 22) (s : Fin 4) :
    candidateLineNode (4*i.val+s.val) =
      (![candidateLX i,-candidateLX i,-candidateLY i,candidateLY i] : Fin 4 → M31) s := by
  have hd : (4*i.val+s.val)/4 = i.val := by omega
  have hm : (4*i.val+s.val)%4 = s.val := by omega
  simp only [candidateLineNode,hd,dif_pos i.isLt,hm]

theorem candidate_node_query (i : Fin 22) :
    candidateLineNode (4*i.val) = candidateLX i := by
  have h := candidate_node_orbit i 0
  change candidateLineNode (4*i.val+0) = candidateLX i at h
  simpa only [Nat.add_zero] using h

theorem candidate_geometry_of_entries {F E Ch : Type*} [Field F] [Field E]
    (f : M31 →+* E) (c : PTOP.SpecAttempt.Public F E Ch 10 64 22)
    (hp : physicalRow 0 ∉ c.inactive)
    (hn : ∀ n, c.node n = f (candidateLineNode n))
    (hq : ∀ i, c.queries i = 4*i.val)
    (hlx : ∀ i, c.lx i = f (candidateLX i))
    (hly : ∀ i, c.ly i = f (candidateLY i))
    (hcx : ∀ i, c.embedding (c.cx i) = f (candidateX i))
    (hcy : ∀ i, c.embedding (c.cy i) = f (candidateY i))
    (hnodes : Function.Injective c.nodes) :
    PTOP.SpecAttemptPivot.geo (physicalRow 0) c := by
  have hs := candidate_scalar_geometry_map f
  have h2 : (2:E) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero f).mpr (by decide : (2:M31) ≠ 0)
  have h4 : (4:E) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero f).mpr (by decide : (4:M31) ≠ 0)
  refine ⟨hp,?_,?_,?_,?_,?_,?_,?_,?_,h2,h4,hnodes⟩
  · intro i s
    rw [hq,hn,hlx,hly]
    rw [show 4*i.val/4=i.val by omega,candidate_node_orbit]
    fin_cases s
    · rfl
    · exact map_neg f _
    · exact map_neg f _
    · rfl
  · intro i
    rw [hcx,hq,hn,candidate_node_query]
    simpa only [PTOP.FoldCoset.cheb] using (hs i).2.1.symm
  · intro i; rw [hlx,hly]; exact (hs i).1
  · intro i; rw [hcx]; exact (hs i).2.2.2.1
  · intro i; rw [hcy]; exact (hs i).2.2.2.2.1
  · intro i; rw [hlx]; exact (hs i).2.2.2.2.2.1
  · intro i; rw [hly]; exact (hs i).2.2.2.2.2.2.1
  · intro i; rw [hlx]; exact (hs i).2.2.2.2.2.2.2

#print axioms candidate_node_orbit
#print axioms candidate_geometry_of_entries
end PTOP.GuardModel
