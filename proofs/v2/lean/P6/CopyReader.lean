import P6.Copy
import P6.Lift

noncomputable section
namespace V2.Sound.RO.Exchange
open IOP
open scoped Classical V2.Sound.Concrete

variable {X : Type} (D : Geometry M F G) (C : Codes D)
  (s : Payment.Statement) (layout : Layout M F G Bytes)
  (pick : Sampler (Game D Record.excluded) X) (rest : Auxiliary D X)
local notation "m" => Record.excluded

/-- Register both copies of the trial before sampling the first challenge.
Only the C1 root and the table preceding its absorption are available. -/
def copyAux : Auxiliary D X := fun pre path key i =>
  match i with
  | .copy =>
    let root := match key with
      | .ask .copy 0 _ _ d => d
      | _ => 0
    let t := fun x : Circle => (layout.c1 (read pre root (layout.path x.1) layout.zero) x.2).1
    (show (Game D m .copy).message from Payment.copies s D C t)
  | j => rest pre path key j

attribute [local irreducible] Payment.links Payment.copies Payment.air
theorem readCopy (b : PathData X) (w : Coins D m) :
    (msg D m w (combine D (readPrefix D layout pick Payload.decode
      (copyAux D C s layout rest)) b) .copy : Copies F) =
    Payment.copies s D C (fun x : Circle => (layout.c1 (read (b .copy 0).pre
      (b .copy 0).root (layout.path x.1) layout.zero) x.2).1) := rfl

#print axioms readCopy
theorem atCopy (u : Submission D Bytes X) (b : PathData X)
    (pre : (b .copy 0).pre = u.roots.first.pre)
    (root : (b .copy 0).root = u.roots.first.digest) (opening : Air F G) :
    CopyTests D (Payment.air s opening) m (completed D layout u) u.w
      (combine D (readPrefix D layout pick Payload.decode (copyAux D C s layout rest)) b)
      (Payment.links s) := by
  refine Payment.copyTests s D opening u.w C (completed D layout u)
    (combine D (readPrefix D layout pick Payload.decode (copyAux D C s layout rest)) b) ?_
  rw [readCopy,pre,root]
  rfl

#print axioms atCopy
end V2.Sound.RO.Exchange
