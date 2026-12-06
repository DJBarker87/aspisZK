import ComposeFinalWn

noncomputable section
open Classical
namespace V1Close
open PTOP.ComposeInstance44P PTOP.ComposePathW PTOP.ComposeChallenge40P
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PVSim.Round23 PVSim.Round23.Provenance
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
attribute [local irreducible] treeCode c2Code3 semanticCode

/-- Answer paths can prescribe a squeeze independently of its address. This
is a role-cover fact, not a claim of consistency with one hash function. -/
theorem step_prescribed_path (x : AspisRR.Public) (state : State) (row : Nat)
    (tag : Fin 256) (payload : Bytes) (squeeze : State) :
    ∃ z : Semantic.Step, PPath (stepCode3 x state row tag payload) 3 z ∧
      z.value = Semantic.sample squeeze := by
  let z : Semantic.Step := ⟨0, Semantic.sample squeeze,
    [answeredQuery (.semantic state row tag payload) 0,
     answeredQuery (.challenge 0) squeeze, answeredQuery (.advance 0) 0]⟩
  exact ⟨z, PPath.ask _ _ 0 (PPath.ask _ _ squeeze (PPath.ask _ _ 0 (PPath.done z))), rfl⟩

/-- Successful helper and padding values produce a complete symbolic semantic
path. Tree lengths use existing count lemmas; no tree is normalized. -/
theorem semantic_success_path (x : AspisRR.Public) (attempt : Nat) (coins : Coins)
    (store : Store) (ready : Ready) (state : State) (prior : List EEvent)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (lambda chi : State) (raw hs : List Semantic.Q)
    (hhelper : helper (Semantic.sample lambda) (Semantic.sample chi) = .ok raw)
    (hpad : pad raw = .ok hs) (hlen : hs.length = 1024) (hsum : Semantic.sum hs = Semantic.zero) :
    ∃ run : Semantic.Run,
      PPath (semanticCode x attempt coins store ready state prior helper pad enc mask)
        (6 + PModel.offset 18 19 + 3*13) run ∧
      ∃ sem, run.outcome = .success sem ∧ sem.lambda = Semantic.sample lambda ∧
        sem.chi = Semantic.sample chi ∧ sem.later.length = 13 := by
  obtain ⟨z0,p0,e0⟩ := step_prescribed_path x state 0 0 [] lambda
  obtain ⟨z1,p1,e1⟩ := step_prescribed_path x z0.state 1 0 [] chi
  let H : Hash := fun _ => 0
  let tree := c2Code3 x (Semantic.c2Input attempt ready hs (fun _ => enc (restrictReady ready))) 18
  have pt := ppath_eval44 H tree
  have lt : (eval H tree).1.length = PModel.offset 18 19 :=
    native_tree_count36s x H _ .c2 18
  let rows := rowsCode3 x (Semantic.payloads (eval H tree).2.1 (mask (restrictReady ready) hs)) 2 13 z1.state
  have pr := ppath_eval44 H rows
  have lr : (eval H rows).1.length = 3*13 := rowsCode3_slots _ _ _ _ _ _
  rw [lt] at pt
  rw [lr] at pr
  let sem : Semantic.Success := ⟨z0.value,z1.value,(eval H rows).2.values,hs,
    (eval H tree).2.1,(eval H rows).2.state,(eval H rows).2.nextRow⟩
  let before := prior ++ z0.events ++ z1.events
  let run : Semantic.Run := ⟨coins,store,before ++ (eval H tree).2.2.map
    (fun e => .structured (relocate before.length e)) ++ (eval H rows).2.events,.success sem⟩
  refine ⟨run, ?_, sem, rfl, e0, e1, rows_len40 x H _ 13 2 z1.state⟩
  have path : PPath (semanticCode x attempt coins store ready state prior helper pad enc mask)
      (3 + (3 + (PModel.offset 18 19 + (3*13 + 0)))) run := by
    unfold semanticCode
    apply PPath_bind44 p0
    apply PPath_bind44 p1
    simp only [e0,e1,hhelper,hpad,hlen,hsum,ne_eq,not_true_eq_false,ite_false]
    apply PPath_bind44 pt
    apply PPath_bind44 pr
    simpa only [run,sem,before,e0,e1] using PPath.done run
  convert path using 1 <;> omega

/-- Every prefix coordinate is reachable once the two helper challenges have
a successful padding result. The hypothesis is explicit and is not yet a
headline premise discharge. -/
theorem afterPrelude_full_path (d : AttemptData) (x : AspisRR.Public) (history : AspisRR.History)
    (helper : Semantic.Helper) (padding : Semantic.Padding) (enc : Semantic.EncodeC2)
    (mask : Semantic.MaskSum) (r : List (Bytes × State) × Prelude.Result) (ready : Ready)
    (accepted : r.2.outcome = .Accepted ready) (lambda chi : State) (raw hs : List Semantic.Q)
    (hhelper : helper (Semantic.sample lambda) (Semantic.sample chi) = .ok raw)
    (hpad : Semantic.applyPadding padding raw = .ok hs)
    (hlen : hs.length = 1024) (hsum : Semantic.sum hs = Semantic.zero) :
    ∃ out, PPath (afterPrelude314m d x history helper padding enc mask r)
      (A40 + (6 + PModel.offset 18 19 + 3*13)) out := by
  let H : Hash := fun _ => 0
  let tree := treeCode x (input (nonceId d.coins.1) ready) 18
  have pt := ppath_eval44 H tree
  have lt : (eval H tree).1.length = A40 := by
    rw [c1_full_count36s, height18_count36s, A40_eq]
  rw [lt] at pt
  obtain ⟨run,ps,_⟩ := semantic_success_path x (nonceId d.coins.1) d.coins r.2.store ready
    (lastState3 (eval H tree).2)
    (r.2.trace.map EEvent.read ++ (eval H tree).2.events.map
      (fun e => .structured (relocate r.2.trace.length e))) helper (Semantic.applyPadding padding) enc mask lambda chi raw hs
    hhelper hpad hlen hsum
  simp only [afterPrelude314m, accepted]
  let out := call3 x history (received r.1) r.2.trace.length run
  refine ⟨out, ?_⟩
  apply PPath_bind44 pt
  simpa only [Nat.add_zero] using (PPath_bind44
    (f := fun v => .done (call3 x history (received r.1) r.2.trace.length v)) ps (PPath.done out))

#print axioms step_prescribed_path
#print axioms semantic_success_path
#print axioms afterPrelude_full_path
end V1Close
