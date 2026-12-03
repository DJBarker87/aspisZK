import AspisRRRealKSBridge

/-! Structural interface: the actual all-simulated schedule has genuine verifier
blocks. The predicate contains no cost or soundness assertion. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzLevel
open HonestCall HonestCall.Rev2 AspisRR.RealCoupling

variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample R : Type}

/-- A schedule grammar whose only verifier-origin reads are whole executions of
`verify pub`, immediately followed by their own submission mark. Other reads
may have any non-verifier origin. -/
inductive PassShape
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (verify : Publication → Program Q A Bool) : PTrace Public Request Publication Q A Ctx R → Prop where
  | done (r : R) : PassShape P verify (.done r)
  | read (o : Origin) (q : Q) (next : A → PTrace Public Request Publication Q A Ctx R)
      (ho : isVer o = false) (hn : ∀ a, PassShape P verify (next a)) :
      PassShape P verify (.read o q next)
  | mark (e : Event Public Request Publication Ctx) (next : PTrace Public Request Publication Q A Ctx R)
      (he : isSub e = false) (hn : PassShape P verify next) : PassShape P verify (.mark e next)
  | program (owner : Nat) (patch : Patch Q A) (next : PTrace Public Request Publication Q A Ctx R)
      (hn : PassShape P verify next) : PassShape P verify (.program owner patch next)
  | pass (pub : Publication) (j : Nat) (st : Store) (ss : SimStore)
      (next : Bool × Store × SimStore → PTrace Public Request Publication Q A Ctx R)
      (hn : ∀ v, PassShape P verify (next v)) :
      PassShape P verify ((embed (external P (.verifier j) (verify pub) st ss)).bind
        (fun v => .mark (.submitted j pub v.1) (next v)))

/-- Non-verifier helper programs can precede a shaped continuation. -/
theorem shape_NV_bind
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (verify : Publication → Program Q A Bool) {S : Type}
    (T : PTrace Public Request Publication Q A Ctx S) (hT : NV T)
    (f : S → PTrace Public Request Publication Q A Ctx R)
    (hf : ∀ r, PassShape P verify (f r)) : PassShape P verify (T.bind f) := by
  induction T with
  | done r => exact hf r
  | read o q next ih =>
    exact PassShape.read o q _ hT.1 (fun a => ih a (hT.2 a))
  | mark e next ih => exact PassShape.mark e _ hT.1 (ih hT.2)
  | program owner patch next ih => exact PassShape.program owner patch _ (ih hT)

/-- Actual schedule, not an assumed property of unrestricted `CProg` iv marks.
Requests and submission inputs remain chosen by the adaptive campaign. -/
theorem pscheduled_passShape
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat),
      PassShape RP.base E.verify (pscheduled RP E (fun _ => .simulated) d C c st ss i j o) := by
  classical
  induction C with
  | stop b => intro c st ss i j o; exact PassShape.done _
  | ask q next ih =>
    intro c st ss i j o
    exact PassShape.read .requester q _ rfl (fun a => ih a _ _ _ _ _ _)
  | call r deliver next ih =>
    intro c st ss i j o
    apply shape_NV_bind RP.base E.verify _ (NV_pchecked RP d i c r st ss)
    intro z
    exact PassShape.mark _ _ rfl (ih _ _ _ _ _ _ _)
  | prove x w next ih =>
    intro c st ss i j o
    apply shape_NV_bind RP.base E.verify _ (NV_ext RP.base (.ownProver o) rfl _ st ss)
    intro z
    exact PassShape.mark _ _ rfl (ih _ _ _ _ _ _ _)
  | submit code next ih =>
    intro c st ss i j o
    apply shape_NV_bind RP.base E.verify _ (NV_ext RP.base .requester rfl code st ss)
    intro z
    exact PassShape.pass z.1 j z.2.1 z.2.2 _ (fun v => ih _ _ _ _ _ _ _)
  | advance proposed next ih =>
    intro c st ss i j o
    exact PassShape.mark _ _ rfl (ih _ _ _ _ _ _)

end AspisRR.BlitzLevel
#check @AspisRR.BlitzLevel.pscheduled_passShape
#print axioms AspisRR.BlitzLevel.pscheduled_passShape
end
