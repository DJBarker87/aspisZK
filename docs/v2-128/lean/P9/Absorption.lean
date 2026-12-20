import P9.Wire

noncomputable section
namespace V2.Sound.RO.Exchange.Strict.Sequential
open IOP Polynomial
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
variable {Q : ℕ} (t : Exchange.Trace) (b : Script Q) (x claims : Bytes) (stops : Stops)
local notation "act" => step t b x claims stops

theorem cutAt (pre post : List ℕ) (r : ℕ) (a z : Digest)
    (ok : (pre ++ r::post).foldlM act a = some z) :
    ∃ d u, pre.foldlM act a = some d ∧ act d r = some u ∧ post.foldlM act u = some z := by
  induction pre generalizing a with
  | nil =>
    simp only [List.nil_append,List.foldlM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    exact ⟨a,ok.choose,rfl,ok.choose_spec⟩
  | cons i pre ih =>
    simp only [List.cons_append,List.foldlM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨y,hy,h⟩ := ok
    obtain ⟨d,u,hd,hu,hz⟩ := ih y h
    refine ⟨d,u,?_,hu,hz⟩
    simp only [List.foldlM_cons,Option.bind_eq_bind,hy,Option.bind_some,hd]

/-- The suffix starts from the state obtained after squeezing the
current absorption. This includes every intermediate round. -/
theorem allFrames (pubBytes : Bytes) (z : Digest)
    (ok : parseProof t b x claims stops pubBytes = some z) :
    ∃ a, t.lookup (header ++ pubBytes ++ slice x 16 32) = some a ∧
      ∀ (pre : List ℕ) (r : ℕ) (post : List ℕ), rows = pre ++ r::post →
        ∃ d f v u, pre.foldlM act a = some d ∧ frameBytes x claims r = some f ∧
          input t (b (stageOf r).1 (stageOf r).2).pos = octets d ++ f ∧
          t.lookup (octets d ++ f) = some v ∧ squeezeRow t stops r v = some u ∧
          post.foldlM act u = some z := by
  unfold parseProof at ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,a,h,done⟩ := ok
  refine ⟨a,h,?_⟩
  intro pre r post eq
  rw [eq] at done
  obtain ⟨d,u,hd,hu,hz⟩ := cutAt t b x claims stops _ _ _ _ _ done
  obtain ⟨f,v,hf,hi,hv,hs⟩ := absorbedBefore _ _ _ _ _ hu
  exact ⟨d,f,v,u,hd,hf,hi,hv,hs,hz⟩

theorem fourth (four : (4 : G) ≠ 0) (data : Bytes) (y : G) :
    foldIn (foldRound data y).val = y := by
  simp only [foldIn,foldRound]
  rw [ofFn_coeff_eq_val_of_lt _ (by decide : 0 < 7),
    ofFn_coeff_eq_val_of_lt _ (by decide : 4 < 7)]
  exact (IOP.Sequential.uniqueFourth four y (readG data 0) _).mpr rfl

variable (D : Geometry M F G) (layout : Layout M F G Bytes) (a : Packet D)
local notation "T" => messages D layout a

theorem folds (C₀ : Codes D) :
    foldIn (T).first.val = IOP.claim D Record.excluded T a.w ∧
    foldIn (T).second.val = firstOut D Record.excluded T a.w :=
  ⟨fourth C₀.four _ _,fourth C₀.four _ _⟩

theorem semantic :
    Chain (fun i => ((T).semantic i).val) (a.w .masked) (T).total
      (IOP.Sequential.running (fun j : Fin 10 => sem (a.body .masked j.val))
        (a.w .masked) (T).total 10) :=
  IOP.Sequential.boundaries (n := 9) _ _ _

theorem certificate (u : readG (a.body .finalBatch 0) 0 = secondOut D Record.excluded T a.w)
    (v : readG (a.body .finalBatch 0) 1 = queryClaim D Record.excluded T a.w) :
    Chain (fun i => ((T).certificate i).val) (lastPoint D Record.excluded a.w)
      (lastClaim D Record.excluded T a.w)
      (IOP.Sequential.running (fun j : Fin 6 => quad (a.body .finalRounds j.val))
        (lastPoint D Record.excluded a.w) (startLast D a) 6) := by
  rw [lastClaim,← u,← v]
  exact IOP.Sequential.boundaries (n := 5) _ _ _

#print axioms allFrames
#print axioms folds
#print axioms semantic
#print axioms certificate
end V2.Sound.RO.Exchange.Strict.Sequential
