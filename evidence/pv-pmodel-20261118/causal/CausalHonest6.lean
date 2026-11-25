import CausalOpening6

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin

structure Result6 where
  priorResult : Result4
  opening : Option OpeningResult6

/-- Recover ONLY earlier received prefix data. The two context answers were
already asked at prelude slots 0 and 1. The salt seed comes from retained coins,
not an oracle lookup. A failed prefix never reaches the opening start. -/
def openingMaterial6 (d : AttemptData) (x : Public) (rs : List (Bytes × State))
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (o : Result4) : Option (Material5 × Context × State × State) :=
  match o.cut,o.sumcheck,o.circle,prefixMaterial4 d x rs helper padding enc mask,
      getSecrets d.coins d.available with
  | .success,some sc,some circ,some m,.ok sec =>
      let pf := ExtraFrame.statement x.pubBytes
      let digest := received rs pf.address
      let bf := ExtraFrame.precommit x.pubBytes d.variant digest sec.nonce
      let ctx : Context := ⟨digest,received rs bf.address,sec.nonce⟩
      some (restrictMaterial5 ⟨m,sc.cursor.alpha,circ.z0,circ.z1⟩,ctx,sec.saltSeed,circ.state)
  | _,_,_,_,_ => none

def afterPrefix6 {C : Type} (a : Arith5 C) (d : AttemptData) (x : Public)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (p : List (Bytes × State) × Result4) :
    Program Bytes State Result6 :=
  match openingMaterial6 d x p.1 helper padding enc mask p.2 with
  | none => .done ⟨p.2,none⟩
  | some (m,ctx,seed,s) =>
      bind (openingCode a m x d.variant s (nonceId d.coins.1) ctx seed) fun o =>
        .done ⟨p.2,some o⟩

/-- Literal composition with the slice-4 causal specification. -/
def honestCode6 {Seed C D : Type} (data : Seed → AttemptData) (seed : Seed)
    (x : Public) (h : History) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a4 : Arith4 C) (a5 : Arith5 D) :
    Program Bytes State Result6 :=
  bind (record (honestCode4 data seed x h helper padding enc mask a4))
    (afterPrefix6 a5 (data seed) x helper padding enc mask)

def honestCodeGuarded6 {Seed C D : Type} (data : Seed → AttemptData) (seed : Seed)
    (x : Public) (h : History) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a4 : Arith4 C) (a5 : Arith5 D) :
    Program Bytes State Result6 :=
  if sourcePublicCheck x then honestCode6 data seed x h helper padding enc mask a4 a5
  else .done ⟨⟨rejectedCall h,none,none,.prefix⟩,none⟩

def closedAfter6 {C : Type} (a : Arith5 C) (d : AttemptData) (x : Public) (H : Hash)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (p : List (Bytes × State) × Result4) :
    List (Bytes × State) × Result6 :=
  match openingMaterial6 d x p.1 helper padding enc mask p.2 with
  | none => ([],⟨p.2,none⟩)
  | some (m,ctx,seed,s) =>
      let o := closedOpening6 a m x H d.variant s (nonceId d.coins.1) ctx seed
      (o.reads x,⟨p.2,some o⟩)

theorem afterPrefix6_eval {C : Type} (a : Arith5 C) (d : AttemptData) (x : Public)
    (H : Hash) (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (p : List (Bytes × State) × Result4) :
    eval H (afterPrefix6 a d x helper padding enc mask p) =
      closedAfter6 a d x H helper padding enc mask p := by
  unfold afterPrefix6 closedAfter6
  split
  · rfl
  · simp [eval_bind,openingCode_eval,eval]

/-- Every oracle, every history and every path. The prefix is exactly the
slice-4 evaluation (its nonrecursive SumPath4 closed form is honestCode4_closed).
The new suffix is closedOpening6, with no evaluator in any arithmetic operand. -/
theorem honestCode6_closed {Seed C D : Type} (data : Seed → AttemptData) (seed : Seed)
    (x : Public) (h : History) (H : Hash) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a4 : Arith4 C) (a5 : Arith5 D) :
    let p := eval H (honestCode4 data seed x h helper padding enc mask a4)
    let t := closedAfter6 a5 (data seed) x H helper padding enc mask p
    eval H (honestCode6 data seed x h helper padding enc mask a4 a5) = (p.1 ++ t.1,t.2) := by
  simp [honestCode6,eval_bind,record_eval,afterPrefix6_eval]

theorem guarded6_closed {Seed C D : Type} (data : Seed → AttemptData) (seed : Seed)
    (x : Public) (h : History) (H : Hash) (helper : Semantic.Helper) (padding : Semantic.Padding)
    (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum) (a4 : Arith4 C) (a5 : Arith5 D) :
    eval H (honestCodeGuarded6 data seed x h helper padding enc mask a4 a5) =
      if sourcePublicCheck x then
        let p := eval H (honestCode4 data seed x h helper padding enc mask a4)
        let t := closedAfter6 a5 (data seed) x H helper padding enc mask p
        (p.1 ++ t.1,t.2)
      else ([],⟨⟨rejectedCall h,none,none,.prefix⟩,none⟩) := by
  unfold honestCodeGuarded6
  split <;> simp [honestCode6_closed,eval]

#print axioms afterPrefix6_eval
#print axioms honestCode6_closed
#print axioms guarded6_closed
end PVSim.Causal
end
