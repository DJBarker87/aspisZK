import CausalSlots6

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public)
open PVSim.Prelude

/-- First 22 distinct positions in encounter order. Saturation discards the
remaining words, while the causal query code has already received all pairs. -/
def insertPosition6 (qs : List Nat) (w : Nat) : List Nat :=
  if qs.length = 22 then qs else if w ∈ qs then qs else qs ++ [w]
def distinctPositions6 (ws qs : List Nat) : List Nat := ws.foldl insertPosition6 qs

def QueryOutcome5.positions : QueryOutcome5 → List Nat
  | .accepted qs _ | .exhausted qs => qs

theorem distinctPositions6_saturated (ws qs : List Nat) (h : qs.length = 22) :
    distinctPositions6 ws qs = qs := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simpa [distinctPositions6,insertPosition6,h] using ih

theorem scanWords5_positions (ws qs : List Nat) :
    (scanWords5 ws qs).1 = distinctPositions6 ws qs := by
  induction ws generalizing qs with
  | nil => rfl
  | cons w ws ih =>
    by_cases h : qs.length = 22
    · simp [scanWords5,h,distinctPositions6_saturated _ _ h]
    · simpa [scanWords5,h,distinctPositions6,insertPosition6] using
        ih (if w ∈ qs then qs else qs ++ [w])

theorem scanWords5_stopped (ws qs : List Nat) (h : (scanWords5 ws qs).2 = true) :
    (scanWords5 ws qs).1.length = 22 := by
  induction ws generalizing qs with
  | nil => simp [scanWords5] at h
  | cons w ws ih =>
    by_cases hn : qs.length = 22
    · simp [scanWords5,hn]
    · simp only [scanWords5,hn,ite_false] at h ⊢
      exact ih _ h

theorem scanPairs5_positions (ps : List Pair5) (qs : List Nat) (last : State) :
    (scanPairs5 ps qs last).positions =
      distinctPositions6 (ps.flatMap (fun p => queryWords5 p.squeezed)) qs := by
  induction ps generalizing qs last with
  | nil => simp only [scanPairs5]; split <;> rfl
  | cons p ps ih =>
    simp only [scanPairs5]
    split
    · rename_i h
      have hn := scanWords5_stopped (queryWords5 p.squeezed) qs h
      simp only [QueryOutcome5.positions,List.flatMap_cons,distinctPositions6,List.foldl_append]
      change (scanWords5 (queryWords5 p.squeezed) qs).1 =
        distinctPositions6 (ps.flatMap (fun p => queryWords5 p.squeezed))
          (distinctPositions6 (queryWords5 p.squeezed) qs)
      rw [← scanWords5_positions (queryWords5 p.squeezed) qs]
      exact (distinctPositions6_saturated _ _ hn).symm
    · simp only [ih,List.flatMap_cons,distinctPositions6,List.foldl_append]
      rw [scanWords5_positions]
      rfl

theorem scanPairs5_accepted_length (ps : List Pair5) (qs out : List Nat) (last selected : State)
    (h : scanPairs5 ps qs last = .accepted out selected) : out.length = 22 := by
  induction ps generalizing qs last with
  | nil =>
    simp only [scanPairs5] at h
    split at h
    · cases h; assumption
    · cases h
  | cons p ps ih =>
    simp only [scanPairs5] at h
    split at h
    · rename_i stopped
      cases h
      exact scanWords5_stopped _ _ stopped
    · exact ih _ _ h

theorem insertPosition6_nodup (qs : List Nat) (w : Nat) (h : qs.Nodup) :
    (insertPosition6 qs w).Nodup := by
  unfold insertPosition6
  split
  · exact h
  · split
    · exact h
    · simpa using h.concat (by assumption)

theorem distinctPositions6_nodup (ws qs : List Nat) (h : qs.Nodup) :
    (distinctPositions6 ws qs).Nodup := by
  induction ws generalizing qs with
  | nil => exact h
  | cons w ws ih => exact ih _ (insertPosition6_nodup qs w h)

/-- Query readback is the ordered distinct scan of all 64 low-18-bit words;
this same list is retained by typed exhaustion. -/
theorem queryCode5_distinct_readback (H : Hash) (s : State) (p : Bytes) :
    let q := (eval H (queryCode5 s p)).2
    q.outcome.positions = distinctPositions6 (q.pairs.flatMap (fun b => queryWords5 b.squeezed)) [] ∧
    q.outcome.positions.Nodup := by
  dsimp only
  rw [QueryReceipt5.outcome,scanPairs5_positions]
  exact ⟨rfl,distinctPositions6_nodup _ [] (by simp)⟩

def OpeningResult6.gamma (o : OpeningResult6) : Option E5 :=
  (o.first[0]?).map (fun b => gammaSample5 b.squeezed)
def OpeningResult6.kappa (o : OpeningResult6) : Option E5 :=
  (o.first[1]?).map (fun b => ordinarySample5 b.squeezed)
def OpeningResult6.alpha0 (o : OpeningResult6) : Option E5 :=
  (o.first[2]?).map (fun b => ordinarySample5 b.squeezed)
def OpeningResult6.alpha1 (o : OpeningResult6) : Option E5 :=
  o.second.map (fun b => ordinarySample5 b.squeezed)
def OpeningResult6.rhoValue (o : OpeningResult6) : Option Q4 :=
  o.rho.map (fun b => Semantic.sample b.squeezed)

/-- All challenge readbacks, including option-valued absent suffixes on cuts.
The operand is the received squeeze answer, not the advance answer. -/
theorem opening_challenge_readbacks6 (o : OpeningResult6) :
    o.gamma = (o.first[0]?).map (fun b => gammaSample5 b.squeezed) ∧
    o.kappa = (o.first[1]?).map (fun b => ordinarySample5 b.squeezed) ∧
    o.alpha0 = (o.first[2]?).map (fun b => ordinarySample5 b.squeezed) ∧
    o.alpha1 = o.second.map (fun b => ordinarySample5 b.squeezed) ∧
    o.rhoValue = o.rho.map (fun b => Semantic.sample b.squeezed) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem opening_first_received6 {C : Type} (a : Arith5 C) (m : Material5) (x : Public)
    (H : Hash) (v : Fin 256) (s : State) (attempt : Nat) (ctx : Context) (seed : State)
    (b : Block5) (hb : b ∈ (eval H (openingCode a m x v s attempt ctx seed)).2.first) :
    ((OpeningFrame5.squeeze b.absorbed).address,b.squeezed) ∈
      (eval H (openingCode a m x v s attempt ctx seed)).1 := by
  rw [openingCode_eval] at hb ⊢
  dsimp only at hb ⊢
  unfold OpeningResult6.reads
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨b,hb,by simp [Block5.reads]⟩

/-- These equations tie the optional alpha1 and rho carriers to actual reads.
Combined with openingCode_eval they apply to every evaluated opening cut. -/
theorem opening_second_received6 (o : OpeningResult6) (x : Public) (b : Block5)
    (h : o.second = some b) :
    ((OpeningFrame5.squeeze b.absorbed).address,b.squeezed) ∈ o.reads x := by
  simp [OpeningResult6.reads,h,Block5.reads]

theorem opening_rho_received6 (o : OpeningResult6) (x : Public) (b : Block5)
    (h : o.rho = some b) :
    ((OpeningFrame5.squeeze b.absorbed).address,b.squeezed) ∈ o.reads x := by
  simp [OpeningResult6.reads,h,Block5.reads]

#print axioms scanWords5_positions
#print axioms scanPairs5_positions
#print axioms scanPairs5_accepted_length
#print axioms queryCode5_distinct_readback
#print axioms opening_challenge_readbacks6
#print axioms opening_first_received6
#print axioms opening_second_received6
#print axioms opening_rho_received6
end PVSim.Causal
end
