import AspisPrivacyCertificate58eP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate59b.lean (sha256 54f53e271d07bc25): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

/-! The run-derived extended observation. The answer list is indexed by the
source's semantic, opening, and query sites; absent sites default to zero. -/
noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate59bP
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeFactor33P PTOP.ComposeFactor38P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate51P
open ComposeWidths35P ComposeFactor33P ComposeTerminal31P
open CausalWitness20P T1AssemblyPivot PVSim PVSim.Causal PVSim.PreludeJoin
open AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 2048

/-- Publication, nonce, and all decoder-visible reads. -/
abbrev ExtObs59 := (GamePublication × State) × List (Bytes × State)

def siteAt59 (i : Nat) : Site33 :=
  if i = 0 then .semanticStart
  else if i ≤ 81 then .semantic ((i-1)/3) ((i-1)%3)
  else if i = 82 then .openingStart
  else if i ≤ 94 then .opening (27+(i-83)/3) ((i-83)%3)
  else if i = 95 then .queryAbsorb
  else if i ≤ 111 then .queryPair ((i-96)/2) ((i-96)%2)
  else .opening 32 (i-112)

def eventAnswer59 {A : Type} (events : List (Ev38 A)) (k i : Nat) : State :=
  ((events.find? (fun e => e.ra.1.1 = k ∧ site33 e.ra.1.2.1 e.ra.1.2.2 = siteAt59 i)).map
    Ev38.val).getD zero

def path59 (p : TreeOpening8) : PubPath39 :=
  ⟨p.position, p.leaf.tag, p.leaf.payload, p.leaf.salt, p.siblings⟩

def paths59 (p : Publication) : List PubPath39 :=
  p.openings.flatMap (fun q => [path59 q.c1, path59 q.c2, path59 q.folded])

def runObs59 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (sigma : ↥(sourceShared35 s store) → State) (rho : Occurrence33 → State)
    (G : Glob38 s store sigma rho) : Option ExtObs59 :=
  match G.g.out.outcome with
  | .published k p =>
    let g : GamePublication := ⟨p, (List.range 115).map (eventAnswer59 G.g.evs k)⟩
    let H := hashOf38 (sourceShared35 s store) (enc38 s store) sigma G.g
    let nonce := (s.data k).coins.1
    some ((g, nonce), transcriptReads10 s.publicInput g ++ leafReads10 s.publicInput g ++
      replayLog51 H s.publicInput s.variant (H s.publicInput.pubBytes) nonce (paths59 p))
  | _ => none

end PTOP.AspisPrivacyCertificate59bP
