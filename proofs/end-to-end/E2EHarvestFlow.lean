import E2EHarvestInteractiveBound
set_option autoImplicit false
noncomputable section
namespace AspisE2E.Interactive
open AspisR1 OraclePortStoredExperimentC4 AspisRefine.Stage2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW2 AspisBlitzRustConvW5 AspisBlitzRustFinal
open AspisE2E.CostK AspisE2E.PortH.Night.Sha
open AspisE2E.DriverReplay (Tape Model)


open AspisE2E.HarvestLimit AspisE2E.CampaignConservation

/-- One source action either advances locally or submits one context. -/
abbrev Flow (S : Type) := S → Program Bytes State (S ⊕ (EntryContext × (Bool → S)))
abbrev Tick := ShaHistory × Option EntryContext
variable {S : Type} (flow : Flow S) (pad : EntryContext)

/-- Run through all pre-verifier exits before handing control back to
the campaign verifier. At exhaustion submit only the designated padding. -/
def seek : Nat → S → Program Bytes State (EntryContext × (Bool → Nat × S))
  | 0, s => .done (pad, fun _ => (0,s))
  | n+1, s => bind (flow s) fun a => match a with
    | .inl t => seek n t
    | .inr (c,k) => .done (c, fun b => (n,k b))

def strategy : Next (Nat × S) := fun s => seek flow pad s.1 s.2

def timeline (H : Bytes → State) (reply : EntryContext → Bool) : Nat → S → List Tick
  | 0, _ => []
  | n+1, s =>
    let a := eval H (flow s)
    match a.2 with
    | .inl t => (a.1, none) :: timeline H reply n t
    | .inr (c,k) => (a.1, some c) :: timeline H reply n (k (reply c))

def packet : List Tick → ShaHistory × EntryContext × List Tick
  | [] => ([],pad,[])
  | (q,some c) :: xs => (q,c,xs)
  | (q,none) :: xs =>
    let rest := packet xs
    (q ++ rest.1, rest.2)

theorem packet_exact (H : Bytes → State) (reply : EntryContext → Bool) (n : Nat) (s : S) :
    let a := eval H (seek flow pad n s)
    let tail := a.2.2 (reply a.2.1)
    packet pad (timeline flow H reply n s) =
      (a.1,a.2.1,timeline flow H reply tail.1 tail.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [seek, eval_bind, timeline]
    generalize eval H (flow s) = q
    rcases q with ⟨log, t | ⟨c,k⟩⟩
    · simp only [packet, ih]
    · simp only [packet, eval, List.append_nil]

def render (H : Bytes → State) (reply : EntryContext → Bool) (model : Model) :
    Nat → List Tick → ShaHistory → Tape × Nat
  | 0, _, _ => ([],0)
  | k+1, xs, full =>
    let a := packet pad xs
    let log := full ++ a.1 ++ (eval H (model a.2.1)).1
    let tail := render H reply model k a.2.2 log
    (⟨a.2.1, reply a.2.1, log⟩ :: tail.1, a.1.length + tail.2)

theorem play_timeline (H : Bytes → State) (reply : EntryContext → Bool) (model : Model)
    (k n : Nat) (s : S) (full : ShaHistory) :
    play (strategy flow pad) H reply model k (n,s) full =
      render pad H reply model k (timeline flow H reply n s) full := by
  induction k generalizing n s full with
  | zero => rfl
  | succ k ih =>
    rw [play, render, packet_exact]
    dsimp only [strategy]
    rw [← ih]

#print axioms packet_exact
#print axioms play_timeline
end AspisE2E.Interactive
