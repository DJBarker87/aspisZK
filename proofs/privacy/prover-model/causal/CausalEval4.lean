import CausalSlots4

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin

/-- Nonrecursive closed suffix of an answer-indexed sumcheck certificate.
Every field is a function of already named received answers and arithmetic
outputs. This is a readback expression, not an alternative running model. -/
def closedSuffix4 {C : Type} (a : Arith4 C) (columns : C) (x : Public) (H : Hash)
    (p : JointCall SRun) (o : SumResult4) : List (Bytes × State) × Result4 :=
  match o.cut with
  | some why => (o.rows.flatMap (fun q => q.reads x),finishSum4 p o why)
  | none =>
    let p0 := (a.encodeClaims (a.claimsRecord columns o.cursor.alpha)).1
    let u := rowAnswers4 x H o.cursor.state 25 4 p0
    let p1 := (a.encodeEndpoint (a.endpointRecord columns (circleSample4 false u.squeezed))).1
    let v := rowAnswers4 x H u.advanced 26 5 p1
    let z : CircleResult4 := ⟨v.advanced,o.cursor.records ++ [framed4 4 p0,framed4 5 p1],
      [u,v],circleSample4 false u.squeezed,circleSample4 true v.squeezed,
      decide (circleSample4 false u.squeezed = circleSample4 true v.squeezed),27⟩
    ((o.rows ++ [u,v]).flatMap (fun q => q.reads x),finishCircle4 p o z)

/-- One universal all-path composition equation with explicit closed reads
and outcomes. The certificate is total for every oracle, not a path premise
assumed from the caller. Prefix cuts, all three sumcheck cuts and both circle
branches are covered. The causal code is the specification. -/
theorem honestCode4_closed {Seed C : Type} (data : Seed → AttemptData) (seed : Seed)
    (x : Public) (h : History) (H : Hash) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a : Arith4 C) :
    let p := eval H (honestCode3 data seed x h helper padding enc mask)
    match prefixMaterial4 (data seed) x p.1 helper padding enc mask with
    | none => eval H (honestCode4 data seed x h helper padding enc mask a) =
        (p.1,⟨p.2,none,none,.prefix⟩)
    | some m => ∃ o,
        SumPath4 a (a.columns (restrictMaterial4 m)) m.semantic x H 10 0
          (initialCursor4 a (a.columns (restrictMaterial4 m)) m.semantic) o ∧
        eval H (honestCode4 data seed x h helper padding enc mask a) =
          let t := closedSuffix4 a (a.columns (restrictMaterial4 m)) x H p.2 o
          (p.1 ++ t.1,t.2) := by
  dsimp only
  generalize hp : eval H (honestCode3 data seed x h helper padding enc mask) = p
  cases hm : prefixMaterial4 (data seed) x p.1 helper padding enc mask with
  | none => simp [honestCode4_eval,hp,afterPrefix4,hm,eval]
  | some m =>
    obtain ⟨o,ho,he⟩ := suffixCode4_eval a (a.columns (restrictMaterial4 m)) m.semantic x H p.2
    refine ⟨o,ho,?_⟩
    rw [honestCode4_eval]
    simp only [hp,afterPrefix4,hm]
    change (p.1 ++ (eval H (suffixCode4 a (a.columns (restrictMaterial4 m)) m.semantic x p.2)).1,
      (eval H (suffixCode4 a (a.columns (restrictMaterial4 m)) m.semantic x p.2)).2) = _
    change eval H (suffixCode4 a (a.columns (restrictMaterial4 m)) m.semantic x p.2) =
      closedSuffix4 a (a.columns (restrictMaterial4 m)) x H p.2 o at he
    rw [he]

/-- In particular every one of the ten returned sumcheck coordinates is the
low-four-base-P-digit sampler of its corresponding received squeeze answer.
The option lookup equation also holds on refused prefixes. -/
theorem ten_challenges4 {C : Type} (a : Arith4 C) (columns : C) (s : Semantic.Success)
    (x : Public) (H : Hash) (o : SumResult4)
    (path : SumPath4 a columns s x H 10 0 (initialCursor4 a columns s) o)
    (success : o.cut = none) :
    o.cursor.alpha.length = 10 ∧
    ∀ k : Nat, o.cursor.alpha[k]? = (o.rows[k]?).map (fun z : Row4 => Semantic.sample z.squeezed) := by
  have hr := sumcheck_readback4 a columns s x H 10 0 (initialCursor4 a columns s) o path
  have hc := sumcheck_count4 a columns s x H 10 0 (initialCursor4 a columns s) o path
  simp only [initialCursor4,List.nil_append] at hr
  rw [hr]
  constructor
  · simpa [success,sumCount4] using hc.1
  · intro k; exact List.getElem?_map ..

theorem guarded4_fail {Seed C : Type} (data : Seed → AttemptData) (seed : Seed)
    (x : Public) (h : History) (H : Hash) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a : Arith4 C)
    (fail : sourcePublicCheck x = false) :
    eval H (honestCodeGuarded4 data seed x h helper padding enc mask a) =
      ([],⟨rejectedCall h,none,none,.prefix⟩) := by
  simp [honestCodeGuarded4,fail,eval]

theorem guarded4_slots {Seed C : Type} (data : Seed → AttemptData) (seed : Seed)
    (x : Public) (h : History) (H : Hash) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a : Arith4 C) :
    (eval H (honestCodeGuarded4 data seed x h helper padding enc mask a)).1.length ≤ N4 := by
  unfold honestCodeGuarded4
  split
  · exact honestCode4_slots data seed x h H helper padding enc mask a
  · simp [eval]

#print axioms honestCode4_closed
#print axioms ten_challenges4
#print axioms guarded4_fail
#print axioms guarded4_slots
end PVSim.Causal
end
