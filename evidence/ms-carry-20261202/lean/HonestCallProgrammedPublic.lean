import HonestCallProgrammedComposition

/-! Public-point refinement. Execution, draws, campaigns and observations are
the revision-2 ones, byte for byte. Only charge predicates change here.
Public points are specified from request data, never from the oracle or coins.
The concrete provider must establish that no patch targets any such point.
Nonpublic reads conservatively cover fresh/private derived reads; no claim
that every nonpublic read has entropy is built into the event definition. -/
set_option autoImplicit false
namespace HonestCall.RevPublic
open HonestCall HonestCall.Rev2
variable {Public Request Publication Q A Ctx : Type}

def PublicAt (points : Request → Q → Prop)
    (log : Log (Public := Public) (Request := Request) (Publication := Publication)
      (Q := Q) (A := A) (Ctx := Ctx)) (k : Nat) (q : Q) : Prop :=
  ∃ r x, Entry.event (.request k r x) ∈ log ∧ points r q

/-- Repeated public reads are ordinary environment work. A coincidence is
charged if at least one participating call uses the point nonpublicly.
Patch/read and patch/patch interference remains in ProgrammingBad. -/
def CrossCallOracleReuse (points : Request → Q → Prop) (k : Nat)
    (log : Log (Public := Public) (Request := Request) (Publication := Publication)
      (Q := Q) (A := A) (Ctx := Ctx)) : Prop :=
  ∃ (p t : Nat) (origin other : Origin) (q : Q) (a b : A) (j : Nat),
    log[p]? = some (Entry.read origin q a) ∧ phaseOrdinal origin = some k ∧
    log[t]? = some (Entry.read other q b) ∧ phaseOrdinal other = some j ∧ j ≠ k ∧
    ¬ (PublicAt points log k q ∧ PublicAt points log j q)

/-- Also exclude never-patched public points from caller reuse. In particular
asking a public statement before requesting its proof is not a rare event. -/
def PrivateReuse (points : Request → Q → Prop) (exposed : Publication → List Q) (k : Nat)
    (log : Log (Public := Public) (Request := Request) (Publication := Publication)
      (Q := Q) (A := A) (Ctx := Ctx)) : Prop :=
  ∃ (p t : Nat) (origin other : Origin) (q : Q) (a b : A),
    log[p]? = some (Entry.read origin q a) ∧ phaseOrdinal origin = some k ∧
    log[t]? = some (Entry.read other q b) ∧ callerOrigin other = true ∧
    ¬ ExposedBefore exposed k log t q ∧ ¬ PublicAt points log k q

theorem cross_old (points : Request → Q → Prop) (k : Nat)
    (log : Log (Public := Public) (Request := Request) (Publication := Publication)
      (Q := Q) (A := A) (Ctx := Ctx)) :
    CrossCallOracleReuse points k log → HonestCall.CrossCallOracleReuse k log := by
  rintro ⟨p,t,o,u,q,a,b,j,hp,ho,ht,hu,hj,_⟩
  exact ⟨p,t,o,u,q,a,b,j,hp,ho,ht,hu,hj⟩

/-- Pure regression core: a journal with only public internal reads has zero
refined cross reuse, regardless of how often requests/addresses repeat. -/
theorem cross_false_of_public_reads (points : Request → Q → Prop)
    (log : Log (Public := Public) (Request := Request) (Publication := Publication)
      (Q := Q) (A := A) (Ctx := Ctx))
    (reads : ∀ (p : Nat) (o : Origin) (q : Q) (a : A) (i : Nat), log[p]? = some (Entry.read o q a) →
      phaseOrdinal o = some i → PublicAt points log i q) (k : Nat) :
    ¬ CrossCallOracleReuse points k log := by
  rintro ⟨p,t,o,u,q,a,b,j,hp,ho,ht,hu,_,hn⟩
  exact hn ⟨reads p o q a k hp ho, reads t u q b j ht hu⟩

theorem private_false_of_public_reads (points : Request → Q → Prop)
    (exposed : Publication → List Q)
    (log : Log (Public := Public) (Request := Request) (Publication := Publication)
      (Q := Q) (A := A) (Ctx := Ctx))
    (reads : ∀ (p : Nat) (o : Origin) (q : Q) (a : A) (i : Nat), log[p]? = some (Entry.read o q a) →
      phaseOrdinal o = some i → PublicAt points log i q) (k : Nat) :
    ¬ PrivateReuse points exposed k log := by
  rintro ⟨p,t,o,u,q,a,b,hp,ho,_,_,_,hn⟩
  exact hn (reads p o q a k hp ho)

end HonestCall.RevPublic
#print axioms HonestCall.RevPublic.cross_old
#print axioms HonestCall.RevPublic.cross_false_of_public_reads
#print axioms HonestCall.RevPublic.private_false_of_public_reads
